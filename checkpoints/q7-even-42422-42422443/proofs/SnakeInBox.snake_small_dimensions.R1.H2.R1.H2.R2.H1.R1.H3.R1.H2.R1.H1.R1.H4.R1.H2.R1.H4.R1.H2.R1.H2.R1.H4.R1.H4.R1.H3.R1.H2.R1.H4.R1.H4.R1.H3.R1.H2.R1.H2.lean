import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s24054 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087703056) (lf 57349) (lf 57349)) (node (lf 1342130966160039946) (lf 109963645501456) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 12470404365078690807826) (lf 981884780365217846) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980599027) (lf 846753701263015948) (lf 16980599027) (lf 16980599027))) (node (node (lf 13490135177) (lf 89620667564060) (lf 13490135177) (lf 13490135177)) (node (lf 9076653868811560468630) (lf 7527091320773662916632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 1135019269706186828) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 6936804531906789441586) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 109964250529850) (lf 12013756563) (lf 12013756563)) (node (lf 11806492703664705601592) (lf 8264961085922410414108) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642341) (lf 122604942295052) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424567) (lf 127550328815684) (lf 3424567) (lf 3424567))) (node (node (lf 270363) (lf 119857707090010) (lf 270363) (lf 270363)) (node (lf 44535388921925) (lf 1135024762163740718) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577380161132323242088) (lf 1044943972181205062) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3514795))) (node (node (node (lf 1204363) (lf 123158389325840) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 136352864600080) (lf 61026049777679) (lf 61026049777679)) (node (lf 1843401) (lf 9150593966940080570422) (lf 1843401) (lf 1843401)) (node (lf 14020102025499227619436) (lf 1062926485658894348) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 13624500363) (lf 123156241842222) (lf 13624500363) (lf 13624500363)) (node (lf 12416622745) (lf 83570400428056) (lf 12416622745) (lf 12416622745)) (node (lf 942183) (lf 8265069198701746569292) (lf 942183) (lf 942183)) (node (lf 3440913) (lf 936846586813218866) (lf 3440913) (lf 3440913))) (node (node (lf 10268893319) (lf 112163272884288) (lf 10268893319) (lf 10268893319)) (node (lf 1630279) (lf 1117002669220626460) (lf 1630279) (lf 1630279)) (node (lf 7449960491) (lf 7785406484) (lf 7449960491) (lf 7449960491)) (lf 3473729)) (node (node (lf 1269911) (lf 819738698689216528) (lf 1269911) (lf 1269911)) (node (lf 15906513101) (lf 918836590645182522) (lf 15906513101) (lf 15906513101)) (node (lf 16846315699) (lf 630578719186059272) (lf 16846315699) (lf 16846315699)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 109964250251288) (lf 9463472261) (lf 9463472261)) (node (lf 133602810945683) (lf 138546787516432) (lf 133602810945683) (lf 133602810945683)) (node (lf 16846119115) (lf 9298077849736501100602) (lf 16846119115) (lf 16846119115)) (node (lf 115457138689183988937637950) (lf 6936777503711955402790) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 918820095354028164) (lf 117659825102934) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7010609527555859234970) (lf 9150503878454858579992) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876069) (lf 8265123247394833252438) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 8560199078488010473528) (lf 3522845) (lf 3522845))) (node (node (lf 828750302635278472) (lf 117661167542358) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8486466154191170060422) (lf 123157382692910) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792478797) (lf 101159633674296) (lf 68726792478797) (lf 68726792478797)) (lf 3162443)) (node (node (lf 10805813401) (lf 918820090991050768) (lf 10805813401) (lf 10805813401)) (node (lf 113813078204559) (lf 119860190675034) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130803) (lf 801715508247674888) (lf 16712130803) (lf 16712130803)) (lf 3539321))) (node (node (node (lf 13355835527) (lf 98966516031516) (lf 13355835527) (lf 13355835527)) (node (lf 31339772796951) (lf 918817891967942680) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843357) (lf 1135019264605519936) (lf 1843357) (lf 1843357)) (node (lf 8658034785) (lf 7674755353052736733222) (lf 8658034785) (lf 8658034785))) (node (node (lf 44531361882121) (lf 109964250497078) (lf 44531361882121) (lf 44531361882121)) (node (lf 139100906021045) (lf 981870486713909276) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047274535) (lf 74773166587912) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 8707800054874742849596) (lf 3326247) (lf 3326247))) (node (node (lf 12550627467) (lf 112161125695564) (lf 12550627467) (lf 12550627467)) (node (lf 58829979607051) (lf 112155286831150) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584211047) (lf 12818464836) (lf 7584211047) (lf 7584211047)) (lf 3277139)) (node (node (lf 1324114368627269638) (lf 12080119824) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 62128917192721) (lf 1117012566435889242) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872528070710259515448) (lf 1062926485121302540) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 89620667195420)))) (node (node (node (node (lf 155659) (lf 107214866432016) (lf 155659) (lf 155659)) (node (lf 1053944578863022218) (lf 13422297104) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422856248672278) (lf 1135007169977516086) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 909804095509397516) (lf 16846315739) (lf 16846315739))) (node (node (lf 2885787659) (lf 13087703086) (lf 2885787659) (lf 2885787659)) (node (lf 66524279136281) (lf 819738702581776408) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585320401457250336) (lf 1008923977697722454) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408135) (lf 8560136024794692288562) (lf 3408135) (lf 3408135))) (node (node (lf 1243006692703223812) (lf 981886984287633466) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1597507) (lf 8264979100320919928860) (lf 1597507) (lf 1597507)) (node (lf 1621361844068098150) (lf 122606686879764) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3277113) (lf 127551134302276) (lf 3277113) (lf 3277113))) (node (node (lf 221207) (lf 123158389456992) (lf 221207) (lf 221207)) (node (lf 42336231399437) (lf 1117015860944044078) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132188991568) (lf 1044957722653294666) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3228003))) (node (node (node (lf 1597587) (lf 138549404860432) (lf 1597587) (lf 1597587)) (node (lf 91277957943849737030778894) (lf 1008918473160097808) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1646745) (lf 918836583665762362) (lf 1646745) (lf 1646745)) (node (lf 17249050861) (lf 97864319909908) (lf 17249050861) (lf 17249050861))) (node (node (lf 42332338626571) (lf 7516741678) (lf 42332338626571) (lf 42332338626571)) (node (lf 1531963) (lf 927851484602286104) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 8265123241897275113548) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 7453331383668640809016) (lf 3178773) (lf 3178773))) (node (node (lf 14429905047) (lf 119857706909760) (lf 14429905047) (lf 14429905047)) (node (lf 12027664488512300269574) (lf 9150503880653881835548) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 105014501081126) (lf 16040960235) (lf 16040960235)) (lf 3178821)) (node (node (lf 8191210140627507527822) (lf 918817891967762448) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1062963875027697804) (lf 1135009372759359546) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1675407239156768882) (lf 747672307484491784) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3482023))) (node (node (node (lf 1543577607) (lf 963859940656201752) (lf 1543577607) (lf 1543577607)) (node (lf 8929061901273753084066) (lf 6862891440528599253016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1843419) (lf 9298276008120105762874) (lf 1843419) (lf 1843419)) (node (lf 2105535) (lf 828753595465138214) (lf 2105535) (lf 2105535))) (node (node (lf 3154255887) (lf 123157382692931) (lf 3154255887) (lf 3154255887)) (node (lf 9224227823600260169882) (lf 8265105198911463276568) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 860261) (lf 1008926170815397978) (lf 860261) (lf 860261)) (node (lf 3490079) (lf 891816085010546748) (lf 3490079) (lf 3490079))) (node (node (lf 3959660571) (lf 13423108208) (lf 3959660571) (lf 3959660571)) (node (lf 15638012103) (lf 100059853537326) (lf 15638012103) (lf 15638012103)) (node (lf 13429734148749317144652) (lf 105015977476156) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3391821)) (node (node (lf 1400995) (lf 12079972368) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125265038) (lf 138551888347260) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880247) (lf 891787497708224520) (lf 16577880247) (lf 16577880247)) (lf 3391869))) (node (node (node (lf 1122313) (lf 837759151358033948) (lf 1122313) (lf 1122313)) (node (lf 65424767508503) (lf 1134990677302951960) (lf 65424767508503) (lf 65424767508503)) (node (lf 2072781) (lf 1135024762163740736) (lf 2072781) (lf 2072781)) (node (lf 8657838145) (lf 828755794488393770) (lf 8657838145) (lf 8657838145))) (node (node (lf 10035389081661512728584) (lf 963870386754863158) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16980091061) (lf 1134992876326207516) (lf 16980091061) (lf 16980091061)) (node (lf 6912794663) (lf 1004413776705437704) (lf 6912794663) (lf 6912794663)) (node (lf 3260715) (lf 108857154650180) (lf 3260715) (lf 3260715))) (node (node (lf 15944730714125) (lf 1008919577168183374) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233317385788735498) (lf 138546787123246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960495) (lf 127556167467076) (lf 7449960495) (lf 7449960495)) (lf 3473751)) (node (node (lf 1035927981061849222) (lf 117659824472080) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123709085573321) (lf 1135030263480287328) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130793) (lf 8707610877302113878028) (lf 16712130793) (lf 16712130793)) (lf 113260637044803)))) (node (node (node (node (lf 1138821) (lf 112161125400592) (lf 1138821) (lf 1138821)) (node (lf 15906349227) (lf 123151745286160) (lf 15906349227) (lf 15906349227)) (node (lf 1108007568553853078) (lf 1117002670965456950) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846119099) (lf 76973599129612) (lf 16846119099) (lf 16846119099))) (node (node (lf 9597722763) (lf 107214866432046) (lf 9597722763) (lf 9597722763)) (node (lf 1405189058262908952) (lf 7527109335172172431384) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1843409) (lf 1117012567778066522) (lf 1843409) (lf 1843409)) (node (lf 3293449) (lf 909824986230325298) (lf 3293449) (lf 3293449))) (node (node (lf 1677910023) (lf 102265521045562) (lf 1677910023) (lf 1677910023)) (node (lf 680003) (lf 918820090991345692) (lf 680003) (lf 680003)) (node (lf 16712016101) (lf 6375899156) (lf 16712016101) (lf 16712016101)) (node (lf 3506491) (lf 8707800062571324244042) (lf 3506491) (lf 3506491))) (node (node (lf 188431) (lf 1135030264486920288) (lf 188431) (lf 188431)) (node (lf 59928820162573) (lf 1135043453861691438) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679251) (lf 129749620613202) (lf 7852679251) (lf 7852679251)) (lf 3211625))) (node (node (node (lf 73733) (lf 107212584632344) (lf 73733) (lf 73733)) (node (lf 63225878437907) (lf 113257214492688) (lf 63225878437907) (lf 63225878437907)) (node (lf 1117015867253129368) (lf 918844287629230138) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1056879) (lf 111055641018388) (lf 1056879) (lf 1056879))) (node (node (lf 9887580933094851559428) (lf 102266662314042) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 32439015923739) (lf 109961364242456) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 1117004865827897420) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 891813885987291192) (lf 3326229) (lf 3326229))) (node (node (lf 31337759301653) (lf 10939662400) (lf 31337759301653) (lf 31337759301653)) (node (lf 118211393167559) (lf 1008892085954936860) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943787) (lf 105014769516586) (lf 16040943787) (lf 16040943787)) (lf 3293509)) (node (node (lf 4362346525) (lf 83570400100368) (lf 4362346525) (lf 4362346525)) (node (lf 44535523106831) (lf 117659824472128) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023543) (lf 74771354255368) (lf 2023543) (lf 2023543)) (lf 3277173))) (node (node (node (lf 4764852231) (lf 89620399128600) (lf 4764852231) (lf 4764852231)) (node (lf 103916265447603) (lf 8264843990133075312664) (lf 103916265447603) (lf 103916265447603)) (node (lf 1794253) (lf 13422690368) (lf 1794253) (lf 1794253)) (node (lf 1958079) (lf 8707709970787567370278) (lf 1958079) (lf 1958079))) (node (node (lf 3154239495) (lf 136351522422851) (lf 3154239495) (lf 3154239495)) (node (lf 68723570860061) (lf 1116976278525575192) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 14965792788) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 1044938474622844988) (lf 3227941) (lf 3227941))) (node (node (lf 3959644171) (lf 138551887888451) (lf 3959644171) (lf 3959644171)) (node (lf 15638012041) (lf 1116992771199516718) (lf 15638012041) (lf 15638012041)) (node (lf 16980484331) (lf 122608834625604) (lf 16980484331) (lf 16980484331)) (lf 3490127)) (node (node (lf 19596607492) (lf 13422149648) (lf 19596607492) (lf 19596607492)) (node (lf 62127843434573) (lf 112162266546252) (lf 62127843434573) (lf 62127843434573)) (node (lf 2039929) (lf 1062924286098440200) (lf 2039929) (lf 2039929)) (lf 3359103))) (node (node (node (lf 1188959098322862084) (lf 109964250284060) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 65424633159703) (lf 918833290231250968) (lf 65424633159703) (lf 65424633159703)) (node (lf 1135030266031079580) (lf 1135030259721961536) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 3162371) (lf 846770192997908522) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 1008913531129298998) (lf 1812111379) (lf 1812111379)) (node (lf 532543) (lf 918833290499686428) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 1044909887320743944) (lf 16040911047) (lf 16040911047)) (node (lf 3408175) (lf 111056177938500) (lf 3408175) (lf 3408175))) (node (node (lf 85835946946058649289785356) (lf 981902379597906006) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 129207314784459) (lf 138551887888430) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911055) (lf 129755190755396) (lf 16040911055) (lf 16040911055)) (lf 3391835)) (node (node (lf 1515657) (lf 136351522422800) (lf 1515657) (lf 1515657)) (node (lf 114912791199944) (lf 837769590544482358) (lf 114912791199944) (lf 114912791199944)) (node (lf 2056315) (lf 801717707270930444) (lf 2056315) (lf 2056315)) (lf 138549404860483)))) (node (node (node (node (lf 1138823) (lf 117660831105040) (lf 1138823) (lf 1138823)) (node (lf 129754989936780) (lf 112163608428560) (lf 129754989936780) (lf 129754989936780)) (node (lf 1761433) (lf 9150503894947532996662) (lf 1761433) (lf 1761433)) (node (lf 70926889558125) (lf 8560226075896518934540) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11476787339) (lf 13423370286) (lf 11476787339) (lf 11476787339)) (node (lf 136901614297269) (lf 918817891968090136) (lf 136901614297269) (lf 136901614297269)) (node (lf 843877) (lf 1135030264822464608) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 1062947375842623538) (lf 3244301) (lf 3244301))) (node (node (lf 3691175943) (lf 13423108160) (lf 3691175943) (lf 3691175943)) (node (lf 1459208065340948484) (lf 1134992876326354972) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7449976939) (lf 122609505796116) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 1062977063193772136) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 1135043458626453624) (lf 1319063) (lf 1319063)) (node (lf 12249124497688531337228) (lf 100067638640694) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8255332435) (lf 127556167565416) (lf 8255332435) (lf 8255332435)) (lf 3195245))) (node (node (node (lf 4630618117) (lf 837759151089598488) (lf 4630618117) (lf 4630618117)) (node (lf 100617462112403) (lf 123152819290128) (lf 100617462112403) (lf 100617462112403)) (node (lf 67626072629275) (lf 1135017069743407162) (lf 67626072629275) (lf 67626072629275)) (node (lf 974959) (lf 7785185300) (lf 974959) (lf 974959))) (node (node (lf 10537246859) (lf 13423370420) (lf 10537246859) (lf 10537246859)) (node (lf 94905178124558541550665754) (lf 7896125281440327368728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 9150593980134220103758) (lf 1925283) (lf 1925283)) (node (lf 3244315) (lf 1044936275599589432) (lf 3244315) (lf 3244315))) (node (node (lf 10330428900450345598996) (lf 138549404860480) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 127008023109831) (lf 102266661453870) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 122607492431922) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227975)) (node (node (lf 6509830169) (lf 98966515712016) (lf 6509830169) (lf 6509830169)) (node (lf 114912858300615) (lf 136351522422848) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147447) (lf 765686708007419912) (lf 8121147447) (lf 8121147447)) (lf 3375481))) (node (node (node (lf 79187223900077411688054791) (lf 1135014318682636312) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 12617949362) (lf 819738698689396760) (lf 12617949362) (lf 12617949362)) (node (lf 14698520733) (lf 981896874993221696) (lf 14698520733) (lf 14698520733)) (node (lf 8658067569) (lf 1044926379994939430) (lf 8658067569) (lf 8658067569))) (node (node (lf 13892706439) (lf 837769597188259894) (lf 13892706439) (lf 13892706439)) (node (lf 1423205656064114716) (lf 85766202310684) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15839592677) (lf 1004393985495842824) (lf 15839592677) (lf 15839592677)) (node (lf 3162407) (lf 7674755365147364638780) (lf 3162407) (lf 3162407))) (node (node (lf 10537361555) (lf 963882481382768716) (lf 10537361555) (lf 10537361555)) (node (lf 58829174317131) (lf 102262098051118) (lf 58829174317131) (lf 58829174317131)) (node (lf 16980484301) (lf 122609103093828) (lf 16980484301) (lf 16980484301)) (lf 3293521)) (node (node (lf 30239724199943) (lf 7516569616) (lf 30239724199943) (lf 30239724199943)) (node (lf 62127843434513) (lf 113261778174030) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926621122665) (lf 1062924286635638792) (lf 70926621122665) (lf 70926621122665)) (lf 3473791))) (node (node (node (lf 13490004103) (lf 981874339434151964) (lf 13490004103) (lf 13490004103)) (node (lf 7010591510958326464662) (lf 1116991673835913240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 927853686846767180) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 936842186350690346) (lf 3227907) (lf 3227907))) (node (node (lf 3422773267) (lf 1135007172595253302) (lf 3422773267) (lf 3422773267)) (node (lf 1564859) (lf 1135006072613863452) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 76972189450252) (lf 15503777959) (lf 15503777959)) (node (lf 3522863) (lf 114354712870980) (lf 3522863) (lf 3522863))) (node (node (lf 10537361549) (lf 1117010366271782998) (lf 10537361549) (lf 10537361549)) (node (lf 8634004080183119200394) (lf 112157702848558) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856913489) (lf 7785406532) (lf 62129856913489) (lf 62129856913489)) (lf 3408225)) (node (node (lf 1400875) (lf 918834384642424848) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 109963377115190) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389615675) (lf 8707691942095406694412) (lf 8389615675) (lf 8389615675)) (lf 107212852920336))))) (node (node (node (node (node (lf 90117) (lf 100066497314832) (lf 90117) (lf 90117)) (node (lf 1342130966965346314) (lf 918836583665713168) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 12470512451469747699730) (lf 1008906378532094006) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980599019) (lf 8707709956493916209164) (lf 16980599019) (lf 16980599019))) (node (node (lf 900803497552822404) (lf 1116999920441557020) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1515577) (lf 7600878297068635340824) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 1008919579651211342) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 828760195756130354) (lf 3350935) (lf 3350935))) (node (node (lf 15944596496403) (lf 918836589504331834) (lf 15944596496403) (lf 15944596496403)) (node (lf 96718788228421268288241696) (lf 9150404801462079504412) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044900) (lf 76972189958156) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506487) (lf 129749620506692) (lf 3506487) (lf 3506487))) (node (node (lf 270351) (lf 1117012567442522202) (lf 270351) (lf 270351)) (node (lf 59928820162635) (lf 1008926169741606958) (lf 59928820162635) (lf 59928820162635)) (node (lf 13577312605488510992464) (lf 1062958370959122502) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539297))) (node (node (node (lf 1335435) (lf 10939662352) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852390) (lf 138551887888400) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 2040033) (lf 1116992771199991862) (lf 2040033) (lf 2040033)) (node (lf 14020102025499227619388) (lf 91264028819476) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 7453250302387237781643) (lf 123151745310766) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16711622837) (lf 1116976278525181976) (lf 16711622837) (lf 16711622837)) (node (lf 942187) (lf 927853680941187148) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 1044932977870307378) (lf 3457297) (lf 3457297))) (node (node (lf 12282175639) (lf 113260637044800) (lf 12282175639) (lf 12282175639)) (node (lf 47834057990151) (lf 1135017067730141212) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255266891) (lf 14966226964) (lf 8255266891) (lf 8255266891)) (lf 3506497)) (node (node (lf 1269903) (lf 837753097467133968) (lf 1269903) (lf 1269903)) (node (lf 14027432077) (lf 1008908583192756282) (lf 14027432077) (lf 14027432077)) (node (lf 68727597867123) (lf 7453115184498247565320) (lf 68727597867123) (lf 68727597867123)) (lf 3375473))) (node (node (node (lf 9396355205) (lf 918823944382414872) (lf 9396355205) (lf 9396355205)) (node (lf 102816619585683) (lf 702645107840745496) (lf 102816619585683) (lf 102816619585683)) (node (lf 14698504347) (lf 1008908578629353530) (lf 14698504347) (lf 14698504347)) (node (lf 2105595) (lf 801731997700866086) (lf 2105595) (lf 2105595))) (node (node (lf 1171471) (lf 117660831875158) (lf 1171471) (lf 1171471)) (node (lf 9224227824150620029098) (lf 9298077831044803428376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315726437) (lf 981902374027870294) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 8707773031077955321912) (lf 3359007) (lf 3359007))) (node (node (lf 1269787) (lf 119860190797914) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 12080513070) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 105015709040696) (lf 68727060930661) (lf 68727060930661)) (lf 3244363)) (node (node (lf 15100813465) (lf 1008892084880637968) (lf 15100813465) (lf 15100813465)) (node (lf 8781650092566125297862) (lf 123158725558368) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130791) (lf 828737102790721544) (lf 16712130791) (lf 16712130791)) (lf 3187075))) (node (node (node (lf 13355901063) (lf 107214464581660) (lf 13355901063) (lf 13355901063)) (node (lf 65424767508531) (lf 1008889885857529880) (lf 65424767508531) (lf 65424767508531)) (node (lf 16980385997) (lf 1008919572671742016) (lf 16980385997) (lf 16980385997)) (node (lf 8658034753) (lf 8707800042780114944038) (lf 8658034753) (lf 8658034753))) (node (node (lf 10035172900632860393480) (lf 918834390481076278) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12685107357) (lf 1008892084880785436) (lf 12685107357) (lf 12685107357)) (node (lf 7449927719) (lf 122604673859592) (lf 7449927719) (lf 7449927719)) (node (lf 3162411) (lf 936852084371357756) (lf 3162411) (lf 3162411))) (node (node (lf 14698111115) (lf 112157702848579) (lf 14698111115) (lf 14698111115)) (node (lf 99739700883462732043010058) (lf 123151745286190) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 6376013892) (lf 7584211023) (lf 7584211023)) (lf 3342675)) (node (node (lf 1324114369164140550) (lf 13423247376) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12396716473473078771788) (lf 1135026964945403994) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 13872496543863466164280) (lf 6936723446222775697420) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 10939293742)))) (node (node (node (node (lf 548883) (lf 10939269136) (lf 548883) (lf 548883)) (node (lf 1548459) (lf 112155286831120) (lf 1548459) (lf 1548459)) (node (lf 12618104422856248573974) (lf 918844287360794678) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315707) (lf 936825693676273676) (lf 16846315707) (lf 16846315707))) (node (node (lf 5033271307) (lf 100066497314862) (lf 5033271307) (lf 5033271307)) (node (lf 66524816023577) (lf 9297978751853001097240) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585337444088922144) (lf 1135024767264325718) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3178761) (lf 8707709977384637136946) (lf 3178761) (lf 3178761))) (node (node (lf 1243008891726479364) (lf 981891933633462330) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 565315) (lf 837755300114546716) (lf 565315) (lf 565315)) (node (lf 1621361844068098148) (lf 122606955347988) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359035) (lf 129750157590596) (lf 3359035) (lf 3359035))) (node (node (lf 221199) (lf 1117015863829921888) (lf 221199) (lf 221199)) (node (lf 59928551710733) (lf 1135030259721961518) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990771) (lf 1062972121162809418) (lf 1990771) (lf 1990771)) (lf 3260771))) (node (node (node (lf 7158066364012550996100) (lf 138551552344080) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 112157702848528) (lf 1466419) (lf 1466419)) (node (lf 2039961) (lf 1008908577555349562) (lf 2039961) (lf 2039961)) (node (lf 16980484285) (lf 101159633616916) (lf 16980484285) (lf 16980484285))) (node (node (lf 15944059559941) (lf 136352529055790) (lf 15944059559941) (lf 15944059559941)) (node (lf 33539064487979) (lf 963880281621315608) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 1008918474234003532) (lf 1876163) (lf 1876163)) (node (lf 3195157) (lf 7674692312553558081592) (lf 3195157) (lf 3195157))) (node (node (lf 7896026202252887867526) (lf 119859854393408) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12027736546106338197510) (lf 9298077833243826683932) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 122606687125542) (lf 16846266603) (lf 16846266603)) (lf 3195205)) (node (node (lf 1318945) (lf 927825091356721168) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 13423247424) (lf 1695823) (lf 1695823)) (node (lf 1675405039932162148) (lf 765686706262409224) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3506545))) (node (node (node (lf 2617319431) (lf 963877532842246168) (lf 2617319431) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 702645109048705048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101288653) (lf 112163608428608) (lf 15101288653) (lf 15101288653)) (node (lf 2056439) (lf 846767993974652966) (lf 2056439) (lf 2056439))) (node (node (lf 5301739535) (lf 123158390014048) (lf 5301739535) (lf 5301739535)) (node (lf 1548349) (lf 8265123213309972791320) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 1117015860944175200) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 909830483788464188) (lf 3522847) (lf 3522847))) (node (node (lf 6107144219) (lf 13423370352) (lf 6107144219) (lf 6107144219)) (node (lf 13490512009) (lf 109963377033262) (lf 13490512009) (lf 13490512009)) (node (lf 13429788193594314408012) (lf 103360468910140) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3490125)) (node (node (lf 1466531) (lf 100059182383120) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 963882482523619404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 909801896486141960) (lf 16577781943) (lf 16577781943)) (lf 3416479))) (node (node (node (lf 13745036271623) (lf 878304192388087836) (lf 13745036271623) (lf 13745036271623)) (node (lf 30239992635415) (lf 819754098428919832) (lf 30239992635415) (lf 30239992635415)) (node (lf 1679517) (lf 1008926169741606976) (lf 1679517) (lf 1679517)) (node (lf 17249050873) (lf 7453313361573549899818) (lf 17249050873) (lf 17249050873))) (node (node (lf 10035389081661512712200) (lf 963877534855512118) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 16980091037) (lf 837768497206870044) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 1004417075240370184) (lf 16040927463) (lf 16040927463)) (node (lf 3309867) (lf 1044943972181000260) (lf 3309867) (lf 3309867))) (node (node (lf 33537051025429) (lf 1008919579315667022) (lf 33537051025429) (lf 33537051025429)) (node (lf 120410416455883) (lf 112163608428590) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449927727) (lf 127550328922180) (lf 7449927727) (lf 7449927727)) (lf 3490135)) (node (node (lf 1515687) (lf 119858847760400) (lf 1515687) (lf 1515687)) (node (lf 123709085556937) (lf 136351522422896) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018089) (lf 765688907030675468) (lf 17249018089) (lf 17249018089)) (lf 119857706909763)))) (node (node (node (node (lf 1204357) (lf 113260637044752) (lf 1204357) (lf 1204357)) (node (lf 1548429) (lf 7516717072) (lf 1548429) (lf 1548429)) (node (lf 1843415) (lf 1135017069474971702) (lf 1843415) (lf 1843415)) (node (lf 9298289549712696230074) (lf 8707754992490189996044) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403029131) (lf 10939269166) (lf 10403029131) (lf 10403029131)) (node (lf 1405189058732695576) (lf 9150422813661565763608) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 2105569) (lf 1135026966287581274) (lf 2105569) (lf 2105569)) (node (lf 3326217) (lf 936846584397201458) (lf 3326217) (lf 3326217))) (node (node (lf 3691192343) (lf 1116994973108994106) (lf 3691192343) (lf 3691192343)) (node (lf 1630403) (lf 1008892084880932892) (lf 1630403) (lf 1630403)) (node (lf 16712016073) (lf 14965833748) (lf 16712016073) (lf 16712016073)) (node (lf 3522875) (lf 1062963868517154896) (lf 3522875) (lf 3522875))) (node (node (lf 516119) (lf 136352529055856) (lf 516119) (lf 516119)) (node (lf 59928551661581) (lf 837769598329110582) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 7785406546) (lf 7852679219) (lf 7852679219)) (lf 3309929))) (node (node (node (lf 4630585349) (lf 107214464548888) (lf 4630585349) (lf 4630585349)) (node (lf 1378164161762451474) (lf 1117005965339246608) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1794139) (lf 1008916280176803898) (lf 1794139) (lf 1794139)) (node (lf 1056863) (lf 114354578554900) (lf 1056863) (lf 1056863))) (node (node (lf 81000833945388945089052676) (lf 102266661527610) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 67623924949035) (lf 1117002668952191000) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 1135019264605814860) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 909828284765208632) (lf 3375385) (lf 3375385))) (node (node (lf 31337759301641) (lf 13087146048) (lf 31337759301641) (lf 31337759301641)) (node (lf 127007486189767) (lf 9298167905236374257692) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250187) (lf 122606955561002) (lf 16846250187) (lf 16846250187)) (lf 3342661)) (node (node (lf 6509830173) (lf 1116976278524854288) (lf 6509830173) (lf 6509830173)) (node (lf 43435743043599) (lf 119858847760448) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147507) (lf 747672309497905160) (lf 8121147507) (lf 8121147507)) (lf 3309941))) (node (node (node (lf 2617434119) (lf 107212585173016) (lf 2617434119) (lf 2617434119)) (node (lf 103366442524850) (lf 9150287705672744402968) (lf 103366442524850) (lf 103366442524850)) (node (lf 2072795) (lf 136352864600128) (lf 2072795) (lf 2072795)) (node (lf 9445859000902036996286) (lf 891803990382641190) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5301723143) (lf 138550546030716) (lf 5301723143) (lf 5301723143)) (node (lf 68723839311901) (lf 9298275989428408090648) (lf 68723839311901) (lf 68723839311901)) (node (lf 958565) (lf 12818571332) (lf 958565) (lf 958565)) (node (lf 3260709) (lf 1062952873400762428) (lf 3260709) (lf 3260709))) (node (node (lf 6107127819) (lf 138551888470140) (lf 6107127819) (lf 6107127819)) (node (lf 1044949476249747592) (lf 102258876825646) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726093) (lf 111055641018431) (lf 15906726093) (lf 15906726093)) (lf 3539279)) (node (node (lf 19596607492) (lf 112155286683664) (lf 19596607492) (lf 19596607492)) (node (lf 44535523155985) (lf 1117004869854494796) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528440393833) (lf 74774575874056) (lf 66528440393833) (lf 66528440393833)) (lf 3383707))) (node (node (node (lf 1188963496369373188) (lf 918823944650850332) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 93696104730989123407855638) (lf 927840489486008344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 136347495825472) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 7674692304856976687146) (lf 3187075) (lf 3187075))) (node (node (lf 3422724115) (lf 100066497790006) (lf 3422724115) (lf 3422724115)) (node (lf 516155) (lf 1008905283047260188) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 1062924286098661384) (lf 16040911015) (lf 16040911015)) (node (lf 3440943) (lf 1044946171204288580) (lf 3440943) (lf 3440943))) (node (node (lf 10477894764999764770828) (lf 1008923977362178134) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 129207314800843) (lf 963882476215304238) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407344877774) (lf 129749620613188) (lf 131407344877774) (lf 131407344877774)) (lf 3490139)) (node (node (lf 1908921) (lf 138550545711120) (lf 1908921) (lf 1908921)) (node (lf 123159329751244) (lf 900822192269770806) (lf 123159329751244) (lf 123159329751244)) (node (lf 8389615731) (lf 828739301813977100) (lf 8389615731) (lf 8389615731)) (lf 89620398407696)))) (node (node (node (node (lf 1204359) (lf 119857706909712) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 113263120072720) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101255881) (lf 9150512902146787754038) (lf 15101255881) (lf 15101255881)) (node (lf 70926889558077) (lf 8707800028486463782924) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 13624270987) (lf 113262784528430) (lf 13624270987) (lf 13624270987)) (node (lf 12416639129) (lf 927825091357048856) (lf 12416639129) (lf 12416639129)) (node (lf 876645) (lf 136352864600176) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 97864320057394) (lf 3293453) (lf 3293453))) (node (node (lf 5838659591) (lf 13422321728) (lf 5838659591) (lf 5838659591)) (node (lf 11953940561512599404548) (lf 918844285615964188) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8255283307) (lf 14965948436) (lf 8255283307) (lf 8255283307)) (lf 3375425)) (node (node (lf 1319055) (lf 702645106632753168) (lf 1319055) (lf 1319055)) (node (lf 14027432139) (lf 1116992775226589238) (lf 14027432139) (lf 14027432139)) (node (lf 8255332403) (lf 127558315049064) (lf 8255332403) (lf 8255332403)) (lf 3244397))) (node (node (node (lf 172037) (lf 89620398735384) (lf 172037) (lf 172037)) (node (lf 133602945179827) (lf 1117015860944044048) (lf 133602945179827) (lf 133602945179827)) (node (lf 12765696389844703002698) (lf 8265060181606887161914) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 974943) (lf 1062960569982205972) (lf 974943) (lf 974943))) (node (node (lf 13758472331) (lf 112162266964044) (lf 13758472331) (lf 13758472331)) (node (lf 94905178124558541550600218) (lf 8043699234030272217112) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 9298167932724164952142) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 1062950674377506872) (lf 3375389) (lf 3375389))) (node (node (lf 10330428900450345598984) (lf 138551552344128) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8486466157489772093634) (lf 12080119854) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941613) (lf 97864320016434) (lf 1941613) (lf 1941613)) (lf 3260743)) (node (node (lf 4362346513) (lf 837755296490422288) (lf 4362346513) (lf 4362346513)) (node (lf 131405666967755) (lf 138550545711168) (lf 131405666967755) (lf 131405666967755)) (node (lf 7986896951) (lf 6936777487219280986120) (lf 7986896951) (lf 7986896951)) (lf 3424633))) (node (node (node (lf 9597689991) (lf 89620667023388) (lf 9597689991) (lf 9597689991)) (node (lf 12617973941) (lf 837753097467314200) (lf 12617973941) (lf 12617973941)) (node (lf 16980336797) (lf 1008918473160097856) (lf 16980336797) (lf 16980336797)) (node (lf 8658067553) (lf 1062940778772856870) (lf 8658067553) (lf 8658067553))) (node (node (lf 9346855575561) (lf 100066497396790) (lf 9346855575561) (lf 9346855575561)) (node (lf 1423205656265465884) (lf 109961632137244) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1892455) (lf 1004406080123928584) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 8707773033276978577468) (lf 3211559) (lf 3211559))) (node (node (lf 10537361547) (lf 963882483530252364) (lf 10537361547) (lf 10537361547)) (node (lf 58829979623499) (lf 1116994970222805038) (lf 58829979623499) (lf 58829979623499)) (node (lf 1135037413930598604) (lf 114354578554943) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3162451)) (node (node (lf 56628540203047) (lf 136347495284752) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192781) (lf 117659824685142) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926621122617) (lf 76970377510924) (lf 70926621122617) (lf 70926621122617)) (lf 3506559))) (node (node (node (lf 10268778629) (lf 981891931620196380) (lf 10268778629) (lf 10268778629)) (node (lf 9076653869361651925158) (lf 6863008534118911098904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778319) (lf 1008918480139583564) (lf 778319) (lf 778319)) (node (lf 3260675) (lf 1044928579018194986) (lf 3260675) (lf 3260675))) (node (node (lf 5570256915) (lf 102265520652346) (lf 5570256915) (lf 5570256915)) (node (lf 1564855) (lf 819740898383806492) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 122604941901836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 1044949469739221060) (lf 3162419) (lf 3162419))) (node (node (lf 10805813389) (lf 1117010368419266646) (lf 10805813389) (lf 10805813389)) (node (lf 8634058123378647646346) (lf 1117004865827602478) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 70926084186217) (lf 14966227012) (lf 70926084186217) (lf 70926084186217)) (lf 3440993)) (node (node (lf 32438747488267) (lf 1008906378532012048) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618214931) (lf 918834384642506806) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332443) (lf 846753700323491852) (lf 8255332443) (lf 8255332443)) (lf 10939121680))))) (node (node (node (node (node (lf 90119) (lf 107214597963792) (lf 90119) (lf 90119)) (node (lf 12550758539) (lf 1008908577555300368) (lf 12550758539) (lf 12550758539)) (node (lf 12470512453668770955282) (lf 100063074844726) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599003) (lf 846753703544717324) (lf 16980599003) (lf 16980599003))) (node (node (lf 1138699) (lf 1134996726765027356) (lf 1138699) (lf 1138699)) (node (lf 35737953558553) (lf 8043600154838469885976) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 113263120351310) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 7305757427780161077298) (lf 3482023) (lf 3482023))) (node (node (lf 15944596496389) (lf 927843788759089210) (lf 15944596496389) (lf 15944596496389)) (node (lf 11806492703664705601568) (lf 900822190524940316) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1621357445551800420) (lf 1044957718492545036) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178809) (lf 7785300036) (lf 3178809) (lf 3178809))) (node (node (lf 516129) (lf 1135026963804553306) (lf 516129) (lf 516129)) (node (lf 44535388921869) (lf 119854284357678) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577380161132323242064) (lf 1004417079669555274) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3162467))) (node (node (node (lf 1597579) (lf 136350381572112) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594852366) (lf 927853678659469328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1843353) (lf 9298276005921082507318) (lf 1843353) (lf 1843353)) (node (lf 14020102025499227553852) (lf 93463052107796) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1155085) (lf 123158389325870) (lf 1155085) (lf 1155085)) (node (lf 16711622809) (lf 1134990677303099416) (lf 16711622809) (lf 16711622809)) (node (lf 13060808272824844976194) (lf 8265105227498765598796) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3490065) (lf 1062947376379822130) (lf 3490065) (lf 3490065))) (node (node (lf 12282159251) (lf 117658683621440) (lf 12282159251) (lf 12282159251)) (node (lf 56630687883271) (lf 8265060165114212745244) (lf 56630687883271) (lf 56630687883271)) (node (lf 8255266859) (lf 1004403883113906214) (lf 8255266859) (lf 8255266859)) (lf 3522881)) (node (node (lf 1826971) (lf 83567178874896) (lf 1826971) (lf 1826971)) (node (lf 130306155323533) (lf 102266661896250) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727597867109) (lf 7674476113383164837896) (lf 68727597867109) (lf 68727597867109)) (lf 3441009))) (node (node (node (lf 1105927) (lf 918817891968114712) (lf 1105927) (lf 1105927)) (node (lf 133603213631667) (lf 810733705034432536) (lf 133603213631667) (lf 133603213631667)) (node (lf 16846119067) (lf 9298167921729048674362) (lf 16846119067) (lf 16846119067)) (node (lf 2105591) (lf 801732000922091558) (lf 2105591) (lf 2105591))) (node (node (lf 1140973579) (lf 119858848358490) (lf 1140973579) (lf 1140973579)) (node (lf 9224227824150620029082) (lf 927825093638864920) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 9150593984532266614870) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 8707800052675719594040) (lf 3440927) (lf 3440927))) (node (node (lf 1946378259) (lf 123158725419104) (lf 1946378259) (lf 1946378259)) (node (lf 14027399367) (lf 136351522422830) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930637) (lf 122607895085112) (lf 68727060930637) (lf 68727060930637)) (lf 3293515)) (node (node (lf 123156108116120) (lf 85769423388688) (lf 123156108116120) (lf 123156108116120)) (node (lf 8191291231262545068174) (lf 13423247472) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712130743) (lf 846751501300236296) (lf 16712130743) (lf 16712130743)) (lf 3219847))) (node (node (node (lf 13356032135) (lf 819744752848519196) (lf 13356032135) (lf 13356032135)) (node (lf 31339772698647) (lf 83570400280600) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101173917) (lf 1117005965339246656) (lf 15101173917) (lf 15101173917)) (node (lf 8657969249) (lf 801734196724121642) (lf 8657969249) (lf 8657969249))) (node (node (lf 10035389073414974177288) (lf 918841538581725238) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16980091067) (lf 85769423536156) (lf 16980091067) (lf 16980091067)) (node (lf 7986798663) (lf 891787499385962504) (lf 7986798663) (lf 7986798663)) (node (lf 3195179) (lf 8707908141265799938108) (lf 3195179) (lf 3195179))) (node (node (lf 14698373275) (lf 1135019267223158860) (lf 14698373275) (lf 14698373275)) (node (lf 99740291179273090748661770) (lf 7516717102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 14965948484) (lf 7584210991) (lf 7584210991)) (lf 3359063)) (node (node (lf 12282290311) (lf 112162266251280) (lf 12282290311) (lf 12282290311)) (node (lf 12396644407632502292496) (lf 123157382824032) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13872528070710259417144) (lf 747674508521160716) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 10939293760)))) (node (node (node (node (lf 9518817189505810874372) (lf 13086752784) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1400973) (lf 117653516058640) (lf 1400973) (lf 1400973)) (node (lf 16577650887) (lf 1008916279908368438) (lf 16577650887) (lf 16577650887)) (node (lf 16846250203) (lf 1044912086343778316) (lf 16846250203) (lf 16846250203))) (node (node (lf 2885902347) (lf 107214597963822) (lf 2885902347) (lf 2885902347)) (node (lf 1405158271937331224) (lf 837753097870065688) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12987084341976450596896) (lf 1008926176720978010) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3211529) (lf 846774594265645106) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 1008908582051905594) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 9150422815860589019164) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 122608163454996) (lf 16712016103) (lf 16712016103)) (node (lf 3391803) (lf 8707800060372300988486) (lf 3391803) (lf 3391803))) (node (node (lf 516123) (lf 1117015865977405536) (lf 516123) (lf 516123)) (node (lf 59928820162629) (lf 136347495825454) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986913395) (lf 1044957723055947856) (lf 7986913395) (lf 7986913395)) (lf 3309923))) (node (node (node (lf 872488965) (lf 878287699444989976) (lf 872488965) (lf 872488965)) (node (lf 32439284424723) (lf 1117004865827602448) (lf 32439284424723) (lf 32439284424723)) (node (lf 16711950537) (lf 102262098100282) (lf 16711950537) (lf 16711950537)) (node (lf 1153060609606910140) (lf 103358656905236) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 42332338626565) (lf 138549404860462) (lf 42332338626565) (lf 42332338626565)) (node (lf 33539064422427) (lf 981894680130830360) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876131) (lf 9150593979034708475980) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 8560136028093227171896) (lf 3277077) (lf 3277077))) (node (node (lf 1253401) (lf 123156241842240) (lf 1253401) (lf 1253401)) (node (lf 12027736550504384708614) (lf 8265069172313467502620) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 1004411579695415334) (lf 15906726091) (lf 15906726091)) (lf 3227973)) (node (node (lf 2214830105) (lf 981868287690473488) (lf 2214830105) (lf 2214830105)) (node (lf 44535523139655) (lf 112162266251328) (lf 44535523139655) (lf 44535523139655)) (node (lf 1675407238955417700) (lf 801715503818244104) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3539313))) (node (node (node (lf 4764803079) (lf 981891931351760920) (lf 4764803079) (lf 4764803079)) (node (lf 8929061900174174208146) (lf 900805697581842456) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16980386011) (lf 119860189937728) (lf 16980386011) (lf 16980386011)) (node (lf 2056431) (lf 7305757421183091310630) (lf 2056431) (lf 2056431))) (node (node (lf 3154239499) (lf 12080930928) (lf 3154239499) (lf 3154239499)) (node (lf 35738222026781) (lf 1008889886931681304) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 1135030259722092640) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 936852081955340348) (lf 3178789) (lf 3178789))) (node (node (lf 3959644179) (lf 136352865214584) (lf 3959644179) (lf 3959644179)) (node (lf 15638077641) (lf 1008906378532012078) (lf 15638077641) (lf 15638077641)) (node (lf 13429788191944845590604) (lf 108864469516356) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3359055)) (node (node (lf 2392068) (lf 102258474074128) (lf 2392068) (lf 2392068)) (node (lf 1712209) (lf 981896881033134156) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 936823494653018120) (lf 16577650871) (lf 16577650871)) (lf 3506557))) (node (node (node (lf 13745036271621) (lf 89620667170844) (lf 13745036271621) (lf 13745036271621)) (node (lf 65424633258023) (lf 98966247571480) (lf 65424633258023) (lf 65424633258023)) (node (lf 2072733) (lf 123152819290176) (lf 2072733) (lf 2072733)) (node (lf 17249050849) (lf 8560118005998136262698) (lf 17249050849) (lf 17249050849))) (node (node (lf 1204243) (lf 981891933365026870) (lf 1204243) (lf 1204243)) (node (lf 1135011022429913244) (lf 98966516006940) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577798375) (lf 74773166702600) (lf 16577798375) (lf 16577798375)) (node (lf 3326251) (lf 1062958370958917700) (lf 3326251) (lf 3326251))) (node (node (lf 18143888187405) (lf 113260637323342) (lf 18143888187405) (lf 18143888187405)) (node (lf 129206509478091) (lf 123158724870190) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449731119) (lf 127558314950724) (lf 7449731119) (lf 7449731119)) (lf 3539287)) (node (node (lf 1368201) (lf 123157382692880) (lf 1368201) (lf 1368201)) (node (lf 1008921229322191048) (lf 138550545711216) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17249018041) (lf 6936777489418304241676) (lf 17249018041) (lf 17249018041)) (lf 123156241842243)))) (node (node (node (node (lf 1335429) (lf 113262784528400) (lf 1335429) (lf 1335429)) (node (lf 1941693) (lf 136347495432208) (lf 1941693) (lf 1941693)) (node (lf 1761481) (lf 8265060179407863906358) (lf 1761481) (lf 1761481)) (node (lf 2072701) (lf 7674755338759085572108) (lf 2072701) (lf 2072701))) (node (node (lf 11476770955) (lf 4496818222) (lf 11476770955) (lf 11476770955)) (node (lf 12416639157) (lf 9297996766251510611992) (lf 12416639157) (lf 12416639157)) (node (lf 1843361) (lf 123158725001312) (lf 1843361) (lf 1843361)) (node (lf 3178765) (lf 97862038356018) (lf 3178765) (lf 3178765))) (node (node (lf 5838675991) (lf 1116999922454822970) (lf 5838675991) (lf 5838675991)) (node (lf 1663171) (lf 85769423683612) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425608) (lf 122608834625556) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277117) (lf 8707908152260916215888) (lf 3277117) (lf 3277117))) (node (node (lf 86441664369572614215221262) (lf 138549404860528) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12249124497688531386436) (lf 100067638247478) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7986896979) (lf 1062977062656868447) (lf 7986896979) (lf 7986896979)) (lf 3342697))) (node (node (node (lf 1409392645) (lf 819744752580083736) (lf 1409392645) (lf 1409392645)) (node (lf 1378164162030886930) (lf 1135020364117164048) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 50033349713947) (lf 109963645943866) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007735) (lf 127550328700948) (lf 1007735) (lf 1007735))) (node (node (lf 9887797105876965343236) (lf 12080930880) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 67623924949019) (lf 1135017067461705752) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990891) (lf 8265105228598277226574) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 936849882932084792) (lf 3424537) (lf 3424537))) (node (node (lf 31337759285257) (lf 136350381572160) (lf 31337759285257) (lf 31337759285257)) (node (lf 113812943986823) (lf 1134992876326748188) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250155) (lf 846774592856358962) (lf 16846250155) (lf 16846250155)) (lf 3162439)) (node (node (lf 2214797329) (lf 1134990677302771728) (lf 2214797329) (lf 2214797329)) (node (lf 100949364644900102929465358) (lf 123157382692928) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147495) (lf 7305658325498614562824) (lf 8121147495) (lf 8121147495)) (lf 3342709))) (node (node (node (lf 4764917767) (lf 1116999920173121560) (lf 4764917767) (lf 4764917767)) (node (lf 103366442524850) (lf 9297861658262689251352) (lf 103366442524850) (lf 103366442524850)) (node (lf 1794205) (lf 138551887888448) (lf 1794205) (lf 1794205)) (node (lf 2105473) (lf 909818389160558630) (lf 2105473) (lf 2105473))) (node (node (lf 5301985295) (lf 138550545711171) (lf 5301985295) (lf 5301985295)) (node (lf 1423172670715281436) (lf 98966515859484) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 827461) (lf 1004379691844468744) (lf 827461) (lf 827461)) (node (lf 3309861) (lf 103361878196284) (lf 3309861) (lf 3309861))) (node (node (lf 6107389979) (lf 927853684363739212) (lf 6107389979) (lf 6107389979)) (node (lf 1663051) (lf 918836583665713198) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 111063492804676) (lf 16980484325) (lf 16980484325)) (lf 3211601)) (node (node (lf 19596607492) (lf 119852807602192) (lf 19596607492) (lf 19596607492)) (node (lf 62128917192783) (lf 1135019268364009548) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528440393785) (lf 8707773004689676255240) (lf 66528440393785) (lf 66528440393785)) (lf 3408255))) (node (node (node (lf 10268778631) (lf 927831143905607708) (lf 10268778631) (lf 10268778631)) (node (lf 93696104730989123407757334) (lf 1008905282778824728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 138546787516480) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 891806189405896746) (lf 3195139) (lf 3195139))) (node (node (lf 5570207763) (lf 1116992774085738550) (lf 5570207763) (lf 5570207763)) (node (lf 516151) (lf 98966516400156) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 1062972116733624328) (lf 16577781959) (lf 16577781959)) (node (lf 3457327) (lf 1062960569982206020) (lf 3457327) (lf 3457327))) (node (node (lf 10478020867438799962132) (lf 117658683834454) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8634058124478226456770) (lf 981896874993221678) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129856946281) (lf 129757338239044) (lf 62129856946281) (lf 62129856946281)) (lf 3318163)) (node (node (lf 1908873) (lf 100059853537296) (lf 1908873) (lf 1908873)) (node (lf 123159329751240) (lf 7527109351664846848054) (lf 123159329751240) (lf 123159329751240)) (node (lf 8389615723) (lf 7674674273965792755724) (lf 8389615723) (lf 8389615723)) (lf 107212584452112)))) (node (node (node (node (lf 1335431) (lf 119859854393360) (lf 1335431) (lf 1335431)) (node (lf 61026049810471) (lf 123158724870160) (lf 61026049810471) (lf 61026049810471)) (node (lf 16711950551) (lf 8265123229802647207990) (lf 16711950551) (lf 16711950551)) (node (lf 70926889492541) (lf 936825696092291084) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11476885643) (lf 117660831105070) (lf 11476885643) (lf 11476885643)) (node (lf 16711622839) (lf 981868287690801176) (lf 16711622839) (lf 16711622839)) (node (lf 942181) (lf 138551887888496) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 891810590539431986) (lf 3326221) (lf 3326221))) (node (node (lf 5838921751) (lf 112161125400640) (lf 5838921751) (lf 5838921751)) (node (lf 1459221259480481796) (lf 1008916278163537948) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 127550328922132) (lf 7315742795) (lf 7315742795)) (lf 3408193)) (node (node (lf 1564833) (lf 83565970915344) (lf 1564833) (lf 1564833)) (node (lf 15906480331) (lf 102266661503034) (lf 15906480331) (lf 15906480331)) (node (lf 7718199347) (lf 630578715964833800) (lf 7718199347) (lf 7718199347)) (lf 3309933))) (node (node (node (lf 4630683653) (lf 83567380529176) (lf 4630683653) (lf 4630683653)) (node (lf 102816485367955) (lf 1135030259721961488) (lf 102816485367955) (lf 102816485367955)) (node (lf 12765696389844703002650) (lf 918836586081779770) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 974911) (lf 1062963868517138452) (lf 974911) (lf 974911))) (node (node (lf 10537246853) (lf 113261778591822) (lf 10537246853) (lf 10537246853)) (node (lf 94905178124557991190806554) (lf 8265060162915189489688) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990819) (lf 1117005965339525198) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 101162854940728) (lf 3391773) (lf 3391773))) (node (node (lf 10268893321) (lf 112163609403468) (lf 10268893321) (lf 10268893321)) (node (lf 7896134315035445444742) (lf 13423247406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930667) (lf 97864320278578) (lf 68727060930667) (lf 68727060930667)) (lf 3293511)) (node (node (lf 6509830161) (lf 85766202163216) (lf 6509830161) (lf 6509830161)) (node (lf 114912858300559) (lf 112163609280588) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986798647) (lf 801715505026449416) (lf 7986798647) (lf 7986798647)) (lf 3449251))) (node (node (node (lf 10134560903) (lf 107212853067804) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 83567179055128) (lf 1499191) (lf 1499191)) (node (lf 1843405) (lf 112157702848576) (lf 1843405) (lf 1843405)) (node (lf 8658067521) (lf 91267250290726) (lf 8658067521) (lf 8658067521))) (node (node (lf 44531361898509) (lf 107214598045750) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685107381) (lf 918820090991198236) (lf 12685107381) (lf 12685107381)) (node (lf 7449944167) (lf 74771354607624) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 909830486607085628) (lf 3227943) (lf 3227943))) (node (node (lf 12550643867) (lf 1008918477656555596) (lf 12550643867) (lf 12550643867)) (node (lf 58829979639883) (lf 1135009369000722478) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 114362027737156) (lf 1957999) (lf 1957999)) (lf 3195219)) (node (node (lf 56628003266567) (lf 138546786975760) (lf 56628003266567) (lf 56628003266567)) (node (lf 53331750395921) (lf 1008926175378800730) (lf 53331750395921) (lf 53331750395921)) (node (lf 66528306077753) (lf 909804095509004300) (lf 66528306077753) (lf 66528306077753)) (lf 3539327))) (node (node (node (lf 110511187370117) (lf 1008895937198424092) (lf 110511187370117) (lf 110511187370117)) (node (lf 9076653869361651925142) (lf 819738699360550936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843423) (lf 112163608723532) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 1062942977796112426) (lf 3285391) (lf 3285391))) (node (node (lf 5570453523) (lf 107214866481210) (lf 5570453523) (lf 5570453523)) (node (lf 70922862567481) (lf 900819991501651996) (lf 70922862567481) (lf 70922862567481)) (node (lf 1908841) (lf 105012756250636) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 1062963868517138500) (lf 3277107) (lf 3277107))) (node (node (lf 12684861581) (lf 1135024764781297750) (lf 12684861581) (lf 12684861581)) (node (lf 8634058124478159274122) (lf 1135019264605519918) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722695761) (lf 108858027163718) (lf 62129722695761) (lf 62129722695761)) (lf 3473761)) (node (node (lf 58827831894059) (lf 1116992771199516688) (lf 58827831894059) (lf 58827831894059)) (node (lf 63227757748243) (lf 927841584031465526) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255332411) (lf 7453331359479384997900) (lf 8255332411) (lf 8255332411)) (lf 13086605328))))) (node (node (node (node (node (lf 155655) (lf 102265520603152) (lf 155655) (lf 155655)) (node (lf 15772115115) (lf 1135009369000722448) (lf 15772115115) (lf 15772115115)) (node (lf 65426781003799) (lf 1116992771199598646) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980598971) (lf 891789696731480076) (lf 16980598971) (lf 16980598971))) (node (node (lf 1812045835) (lf 12080930862) (lf 1812045835) (lf 1812045835)) (node (lf 66524816023607) (lf 8264961083723387158552) (lf 66524816023607) (lf 66524816023607)) (node (lf 1585337444088922192) (lf 981902379933450326) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3383707) (lf 7674692309255023198258) (lf 3383707) (lf 3383707))) (node (node (lf 10182728842672787832836) (lf 963872585778118714) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11806492703664705568800) (lf 7527109337371195686940) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1621361843598311524) (lf 1062926485121916940) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3211577) (lf 1062977062656868420) (lf 3211577) (lf 3211577))) (node (node (lf 778273) (lf 123156241973344) (lf 778273) (lf 778273)) (node (lf 59928551710789) (lf 123152819290158) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132323209296) (lf 1044946171204460618) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3195235))) (node (node (node (lf 1335443) (lf 136352529055760) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594819598) (lf 963882476215304208) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2040009) (lf 109963645550650) (lf 2040009) (lf 2040009)) (node (lf 16980599021) (lf 97861098684436) (lf 16980599021) (lf 16980599021))) (node (node (lf 15944059559947) (lf 10939662382) (lf 15944059559947) (lf 15944059559947)) (node (lf 1116994424628740248) (lf 918844285347528728) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1892581) (lf 963882477960216652) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 846777889579302968) (lf 3522833) (lf 3522833))) (node (node (lf 12282159239) (lf 117660831105088) (lf 12282159239) (lf 12282159239)) (node (lf 12027736550504854511682) (lf 918820093407363100) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 846767995786592294) (lf 7181262891) (lf 7181262891)) (lf 3547567)) (node (node (lf 1237135) (lf 109961363521552) (lf 1237135) (lf 1237135)) (node (lf 15906480269) (lf 1116994974249844794) (lf 15906480269) (lf 15906480269)) (node (lf 13724936103172250681444) (lf 8707493781512778776584) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3457393))) (node (node (node (lf 1006706695) (lf 918841536568459288) (lf 1006706695) (lf 1006706695)) (node (lf 133602945163411) (lf 6715317487938654404632) (lf 133602945163411) (lf 133602945163411)) (node (lf 1126021967331803290) (lf 1135009369001164858) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105583) (lf 6936804525309719674918) (lf 2105583) (lf 2105583))) (node (node (lf 1140973575) (lf 119859855130714) (lf 1140973575) (lf 1140973575)) (node (lf 9224227824150619963546) (lf 9150512885654113337368) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 9298167937122211463254) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 8707908139066776682552) (lf 3473695) (lf 3473695))) (node (node (lf 1946378251) (lf 123158725681248) (lf 1946378251) (lf 1946378251)) (node (lf 114912455614601) (lf 138550545711150) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429788193594314408036) (lf 1004411580903374904) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342667)) (node (node (lf 1368227) (lf 1134992876326060048) (lf 1368227) (lf 1368227)) (node (lf 8781650092566125297806) (lf 136352865091704) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880279) (lf 8707709954294892953608) (lf 16577880279) (lf 16577880279)) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 878301993364799516) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424767508519) (lf 1116976278525034520) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980385949) (lf 1008923970718318656) (lf 16980385949) (lf 16980385949)) (node (lf 8657969217) (lf 801734199945347114) (lf 8657969217) (lf 8657969217))) (node (node (lf 10035389081661512728588) (lf 927841589735833654) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12685058205) (lf 1116978477548290076) (lf 12685058205) (lf 12685058205)) (node (lf 7986798631) (lf 1004411577682149384) (lf 7986798631) (lf 7986798631)) (node (lf 3244331) (lf 909835981346619460) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 981897979403911246) (lf 1286173) (lf 1286173)) (node (lf 99740291233316286277107722) (lf 136347495432238) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960527) (lf 127550328700991) (lf 7449960527) (lf 7449960527)) (lf 3424599)) (node (node (lf 15503646887) (lf 113261777895440) (lf 15503646887) (lf 15503646887)) (node (lf 114912858317001) (lf 1117015864970772576) (lf 114912858317001) (lf 114912858317001)) (node (lf 13872528070710125199416) (lf 7674593209172499939340) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 112161125400643)))) (node (node (node (node (lf 1106053) (lf 13423370256) (lf 1106053) (lf 1106053)) (node (lf 1941675) (lf 119852807749648) (lf 1941675) (lf 1941675)) (node (lf 14430036119) (lf 109963377508406) (lf 14430036119) (lf 14430036119)) (node (lf 16846250171) (lf 1062926485121695756) (lf 16846250171) (lf 16846250171))) (node (node (lf 5033517067) (lf 102265520603182) (lf 5033517067) (lf 5033517067)) (node (lf 1405189058732695606) (lf 900822190256504856) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 12987084341976450596896) (lf 119860190117978) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3227913) (lf 891810587452407858) (lf 3227913) (lf 3227913))) (node (node (lf 1677910035) (lf 1008913531397734458) (lf 1677910035) (lf 1677910035)) (node (lf 614467) (lf 109961632284700) (lf 614467) (lf 614467)) (node (lf 15638257865) (lf 12818350100) (lf 15638257865) (lf 15638257865)) (node (lf 3473723) (lf 8560226109981379395658) (lf 3473723) (lf 3473723))) (node (node (lf 778267) (lf 1135030262339436640) (lf 778267) (lf 778267)) (node (lf 44535388872717) (lf 138546787516462) (lf 44535388872717) (lf 44535388872717)) (node (lf 8255348851) (lf 127550328922194) (lf 8255348851) (lf 8255348851)) (lf 3342691))) (node (node (node (lf 1409359877) (lf 89620398587928) (lf 1409359877) (lf 1409359877)) (node (lf 63225878470707) (lf 1008919572671741968) (lf 63225878470707) (lf 63225878470707)) (node (lf 16711950489) (lf 1116994970222854202) (lf 16711950489) (lf 16711950489)) (node (lf 1056887) (lf 108856349327380) (lf 1056887) (lf 1056887))) (node (node (lf 42333143965709) (lf 100067639058486) (lf 42333143965709) (lf 42333143965709)) (node (lf 67624059232299) (lf 1008916277895102488) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925351) (lf 9298167931624653324364) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 8707709980683172020280) (lf 3293461) (lf 3293461))) (node (node (lf 13745439023113) (lf 123158389325888) (lf 13745439023113) (lf 13745439023113)) (node (lf 98531217821735768159698950) (lf 927827292662120476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 122606687240230) (lf 16040943819) (lf 16040943819)) (lf 3260741)) (node (node (lf 2214830097) (lf 1008889885857349648) (lf 2214830097) (lf 2214830097)) (node (lf 61028331806795) (lf 113261777895488) (lf 61028331806795) (lf 61028331806795)) (node (lf 1675407239156768868) (lf 828737101985120264) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3178869))) (node (node (node (lf 2617368583) (lf 1008913529116033048) (lf 2617368583) (lf 2617368583)) (node (lf 8929061901273685835922) (lf 7526974227183351070744) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101288605) (lf 123158724870208) (lf 15101288605) (lf 15101288605)) (node (lf 2023663) (lf 7674692302657953431590) (lf 2023663) (lf 2023663))) (node (node (lf 5301723147) (lf 13087703152) (lf 5301723147) (lf 5301723147)) (node (lf 68723839311931) (lf 9150593950447406153752) (lf 68723839311931) (lf 68723839311931)) (node (lf 893029) (lf 1135043453861691504) (lf 893029) (lf 893029)) (node (lf 3195173) (lf 103359596494908) (lf 3195173) (lf 3195173))) (node (node (lf 6107127827) (lf 138551888207996) (lf 6107127827) (lf 6107127827)) (node (lf 14027399305) (lf 100063074762798) (lf 14027399305) (lf 14027399305)) (node (lf 13429788193594314358860) (lf 108858027065412) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3457359)) (node (node (lf 2392164) (lf 4295344144) (lf 2392164) (lf 2392164)) (node (lf 53331750412365) (lf 1008918478797406284) (lf 53331750412365) (lf 53331750412365)) (node (lf 9150697582724241866934) (lf 1044909887320522760) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3539325))) (node (node (node (lf 9739988966106397196292) (lf 107212853215260) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 65424633258007) (lf 109963243618328) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980222109) (lf 1117015860944044096) (lf 16980222109) (lf 16980222109)) (node (lf 141304157634784) (lf 8707691958588081111082) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1543675923) (lf 1008906383028650038) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 109963243651100) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 122604673974280) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 936859778536783940) (lf 3359023) (lf 3359023))) (node (node (lf 33537050976269) (lf 1135020366734786638) (lf 33537050976269) (lf 33537050976269)) (node (lf 113813212455051) (lf 136352864600110) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943823) (lf 129749620391999) (lf 16040943823) (lf 16040943823)) (lf 3359067)) (node (node (lf 1908903) (lf 12080513040) (lf 1908903) (lf 1908903)) (node (lf 1008921229322191048) (lf 1135043457619820664) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058410315186360) (lf 801717704049704972) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 10939662403)))) (node (node (node (node (lf 1597573) (lf 117658683621392) (lf 1597573) (lf 1597573)) (node (lf 1941645) (lf 138546787123216) (lf 1941645) (lf 1941645)) (node (lf 2040023) (lf 918834387058524214) (lf 2040023) (lf 2040023)) (node (lf 68727732084845) (lf 8707773006888699510796) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13624254603) (lf 13086752814) (lf 13624254603) (lf 13624254603)) (node (lf 101717107974297) (lf 109961363849240) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101206689) (lf 1117015866312949856) (lf 15101206689) (lf 15101206689)) (node (lf 3195149) (lf 1044932977064706098) (lf 3195149) (lf 3195149))) (node (node (lf 3691175955) (lf 1135009371618508858) (lf 3691175955) (lf 3691175955)) (node (lf 1459221259950268482) (lf 1116978477548437532) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1925227) (lf 122609103093780) (lf 1925227) (lf 1925227)) (node (lf 3309885) (lf 1062963869054238800) (lf 3309885) (lf 3309885))) (node (node (lf 1319067) (lf 1135043456478969976) (lf 1319067) (lf 1319067)) (node (lf 12249124497688531386380) (lf 109963378065462) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7986896947) (lf 1062977070374420584) (lf 7986896947) (lf 7986896947)) (lf 3178861))) (node (node (node (lf 106501) (lf 878301993096364056) (lf 106501) (lf 106501)) (node (lf 102816619602099) (lf 1008926169741606928) (lf 102816619602099) (lf 102816619602099)) (node (lf 67626072694811) (lf 1117002671233892410) (lf 67626072694811) (lf 67626072694811)) (node (lf 1007727) (lf 129749620391956) (lf 1007727) (lf 1007727))) (node (node (lf 9887797112474035109892) (lf 12080144448) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 67623924883483) (lf 7600977376260437671960) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925315) (lf 1008919573745631310) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 101160573239352) (lf 3490073) (lf 3490073))) (node (node (lf 31338296188937) (lf 136352529055808) (lf 31338296188937) (lf 31338296188937)) (node (lf 127007083520135) (lf 9298275991627431346204) (lf 127007083520135) (lf 127007083520135)) (node (lf 15772246187) (lf 105015306387506) (lf 15772246187) (lf 15772246187)) (lf 3211591)) (node (node (lf 4362346521) (lf 85764994203664) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644900102929432590) (lf 12080513088) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147479) (lf 6936741458422261956616) (lf 8121147479) (lf 8121147479)) (lf 3252619))) (node (node (node (lf 4765048839) (lf 1134996726496591896) (lf 4765048839) (lf 4765048839)) (node (lf 12349513906) (lf 98966247424024) (lf 12349513906) (lf 12349513906)) (node (lf 16980336845) (lf 963882476215304256) (lf 16980336845) (lf 16980336845)) (node (lf 8658067577) (lf 936839987327434790) (lf 8658067577) (lf 8658067577))) (node (node (lf 13892706443) (lf 138551552802940) (lf 13892706443) (lf 13892706443)) (node (lf 1423205656265465914) (lf 837755296490569756) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15906709733) (lf 122604673466376) (lf 15906709733) (lf 15906709733)) (node (lf 3326245) (lf 7453376421863937851452) (lf 3326245) (lf 3326245))) (node (node (lf 85232590957988797898440714) (lf 927853686511222860) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 50033081294923) (lf 1008908577555300398) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676941) (lf 111057050353732) (lf 15906676941) (lf 15906676941)) (lf 3244369)) (node (node (lf 1368103) (lf 123151745138704) (lf 1368103) (lf 1368103)) (node (lf 53331750412305) (lf 1008919578309034062) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528440295481) (lf 8707800026287440527368) (lf 66528440295481) (lf 66528440295481)) (lf 3441023))) (node (node (node (lf 110511187370119) (lf 963877533110681628) (lf 110511187370119) (lf 110511187370119)) (node (lf 101717107957911) (lf 98966247964696) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 1135043453861691456) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 909820588183814186) (lf 3219847) (lf 3219847))) (node (node (lf 3422740499) (lf 1116999922186387510) (lf 3422740499) (lf 3422740499)) (node (lf 516143) (lf 1116991674104348700) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 122604674252808) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 111058459639876) (lf 3506479) (lf 3506479))) (node (node (lf 10478020867438799962124) (lf 117660831318102) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8043708269824413548682) (lf 1008918473160097838) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856946257) (lf 12818743364) (lf 62129856946257) (lf 62129856946257)) (lf 3375457)) (node (node (lf 127555698213000) (lf 109963377033232) (lf 127555698213000) (lf 127555698213000)) (node (lf 123159329734856) (lf 9150422830154240180278) (lf 123159329734856) (lf 123159329734856)) (node (lf 8389615707) (lf 8560117989505461846028) (lf 8389615707) (lf 8389615707)) (lf 89620666875920)))) (node (node (node (node (lf 1597575) (lf 123156241842192) (lf 1597575) (lf 1597575)) (node (lf 61026049810447) (lf 13422690320) (lf 61026049810447) (lf 61026049810447)) (node (lf 16711868617) (lf 1008906379606097974) (lf 16711868617) (lf 16711868617)) (node (lf 68727329366077) (lf 8707908114877520871436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13624369291) (lf 119859854393390) (lf 13624369291) (lf 13624369291)) (node (lf 136901614297241) (lf 1008889885857677336) (lf 136901614297241) (lf 136901614297241)) (node (lf 876647) (lf 1135043458961997944) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 909824989048946738) (lf 3375377) (lf 3375377))) (node (node (lf 10268893331) (lf 112155286855744) (lf 10268893331) (lf 10268893331)) (node (lf 11953940561512599404548) (lf 109961632677916) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315742763) (lf 129757338238996) (lf 7315742763) (lf 7315742763)) (lf 3440961)) (node (node (lf 1826977) (lf 98966247243792) (lf 1826977) (lf 1826977)) (node (lf 13758980237) (lf 109963646500922) (lf 13758980237) (lf 13758980237)) (node (lf 16577880243) (lf 6567671468958578475016) (lf 16577880243) (lf 16577880243)) (lf 3342701))) (node (node (node (lf 565253) (lf 107212584779800) (lf 565253) (lf 565253)) (node (lf 133603213615283) (lf 136347495825424) (lf 133603213615283) (lf 133603213615283)) (node (lf 12765696389844702937114) (lf 9150503897146556252218) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 909407) (lf 765703200681836582) (lf 909407) (lf 909407))) (node (node (lf 13758603405) (lf 113262785364046) (lf 13758603405) (lf 13758603405)) (node (lf 102816351084699) (lf 918817894384107544) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 1135020364117442638) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 7674755362948341383224) (lf 3490077) (lf 3490077))) (node (node (lf 10805780617) (lf 113263121031246) (lf 10805780617) (lf 10805780617)) (node (lf 8486430125394151096454) (lf 112162266251310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722712141) (lf 846777891391242296) (lf 62129722712141) (lf 62129722712141)) (lf 3342663)) (node (node (lf 6510092321) (lf 109961631989776) (lf 6510092321) (lf 6510092321)) (node (lf 131405532717255) (lf 117661167419478) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 8707664918298619166728) (lf 7986667575) (lf 7986667575)) (lf 3506553))) (node (node (node (lf 13355786375) (lf 98966986522652) (lf 13355786375) (lf 13355786375)) (node (lf 31339772796967) (lf 109961363701784) (lf 31339772796967) (lf 31339772796967)) (node (lf 2072801) (lf 1117004865827602496) (lf 2072801) (lf 2072801)) (node (lf 8658034801) (lf 7674737338654227218470) (lf 8658034801) (lf 8658034801))) (node (node (lf 18143082815497) (lf 109963377926198) (lf 18143082815497) (lf 18143082815497)) (node (lf 103916399665309) (lf 963856087935991836) (lf 103916399665309) (lf 103916399665309)) (node (lf 7047274567) (lf 105012487815176) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 8560226102284798001212) (lf 3309863) (lf 3309863))) (node (node (lf 12550627475) (lf 1008918479804039244) (lf 12550627475) (lf 12550627475)) (node (lf 50033081278475) (lf 13422297134) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211051) (lf 122609505796164) (lf 7584211051) (lf 7584211051)) (lf 3227987)) (node (node (lf 56628540137479) (lf 102266661453840) (lf 56628540137479) (lf 56628540137479)) (node (lf 62127843418129) (lf 119858847940698) (lf 62127843418129) (lf 62127843418129)) (node (lf 13872528070710259515496) (lf 1044912086343385100) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 10939293712))) (node (node (node (lf 13490004101) (lf 1008913529384468508) (lf 13490004101) (lf 13490004101)) (node (lf 9076653869361651826838) (lf 900819991233216536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827035) (lf 1117004871196672076) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 93466273546282) (lf 3293443) (lf 3293443))) (node (node (lf 12013723795) (lf 109963646361658) (lf 12013723795) (lf 12013723795)) (node (lf 11806208975238779568160) (lf 7527091322972686172188) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642343) (lf 76972189843468) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359031) (lf 114356994572356) (lf 3359031) (lf 3359031))) (node (node (lf 846764701413228684) (lf 1008926176385433690) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1679437) (lf 1008923970718318638) (lf 1679437) (lf 1679437)) (node (lf 70926084186193) (lf 122608834723910) (lf 70926084186193) (lf 70926084186193)) (lf 3490145)) (node (node (lf 1342104577880973322) (lf 102258876825616) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 12470512453668972421186) (lf 963870381587300406) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255135803) (lf 7674692288364302270476) (lf 8255135803) (lf 8255135803)) (lf 12080930832))))))
set_option maxRecDepth 524288 in
private def p24054 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19fe3e9867e8edf1f4c3b747658fa61d923a6c7d30e991c2e3e9870a8dff1f4c37f47a18f421ec238ac7a10e291c263d0870882af1edc0ab47578f6e1d5a3a1c7b70e851a663db86988eab1f143aa47078f8a1c1a364c7c30d9119c63e186708eb71f0c3ad46418fb219023c7c7dd0c811e363ea86408f171f6c32047898fae19023c3c7d10c8112963c584a48f0b1e2425246cb8f0e1292364c78509491b1e3c784a48d8b1e3425241958d920652361c6c703291ae636581948d131b140ca467f8d8606520abc6b902ad01663448058801b19fc006467b8cf6003233cc679001919d633a800c8ce319c40064fdf8996075215ec2f305790ae617982b885770bcc15d443d88ee10f2204c4790811102e23c840a876f11ec1db4363861e0d8a1b3c30f06cd10161888404891711d4245448788ea121a244c47509113f2e0df8fca9f870be47e14f4185f23d02246c1bd09193df63348f7c9f53149c7d44f8d862a3e326ebc3151bad3d461858f509fbb133c7ab4f7b85e63dea1bcc31506f13dde1868f768797120c1e5437d862a0df21bbc31506ed0dd618a8374878b120c1e243c389060f0a1e4c483079109ee17d827a84ff0bec13f428185f60a02164c2f905910b0e17c82c285830be416041e9838e07a2125c1cb04950d06189834088231204208427985f609e213ec2fb04f9093e0e5824e8493072c124424d83960932104c1c904110d0e1898342867f0c4c19f433b86260cea19ec31306790dee18a837a888f11fc2234fcd86263f327a9c2fb1ea53f6e09c8fd98ef61ad63de86b49faf00f418e476b8f021daa380c7bd0e013f560ae817e9fa716ac7e8c31d0e621eca7e7c6af0f653f3603284f906850c76185831c9f9711d4334848a944b0f6c5124fc983620b347e3c14902e93f160d9878302ea1b0639386c09f7706fc7dd4fc38c0e0b0a247c475091d3f0617d812304f13efe3bd87bb8f7a1eea7dccfb911053ef60ad80b902fd3eee23a866909163dfc1824fb9926e0b3448a42c585f20b127dbc19703420502376c51f01121294100878f09ef1c6437644f389ee13cc3294fb5838205027a0c607058930fe62f8b29059a30fa348c7750d211bbe7a086ee8d070324113459789ce165c13684a503c61a0c3c742c785f20b1a7d9c2f90c0e0b1a0ffc08903fd3ec604482029f5f131c18e4a7981120e2c79a4a6b94d629e45ca828b173529e61428289177129ae53c8a6b050e29b27d6c6590c453cd618785271e6a3ea27d5c03906353ea604782028e631dd43984fa781ea00ec7a685eb02111abe3ba86ae8ec31d843d081d38da6074a358c7190d611b9e25784b10c251a8e1f081bd0cca11d42b282f701920aa43bb877d0fa61ea436186ef0fa21a8c3d38fa5044e039c07485850b0e07e4270804b011200b428f84c304061bac37387750f6e19fc3c486dd001a12940f181170b76065432081430be20b1a7d2c56505ee03241124fa38cba0c0a246c4750cca0f842464fa186160e3418dc4cd06353e7e01881d49f3b02247b44f6789963d9a7cdc4cf0a3e02247ab82010dc61b327ccc08f04013e5e1ec80b48df71f0c37d4f9589a6133c7854f939f263bf42688f169f27132c2668efe84e70bd41394f918d1a1caa7bec2f11ef93e3e019831a848f00ac794824704f93e3604b8376944b0f841ea8a249f171c6c7c4c7d30ddd05ce23a848d02e63e0e3bc86bd8f961af2788cf410e99386e3018601097d0de604b83789c2b385477e8f831ddd385670a8389070e386a70acf11072638527c3c18b01cd3e160a5843e9f070e2c1c38e0a9baf025c1bd4da59b9a375c1c98da49f0311d40df8f7d091a3dfe391877f8f021dfa7bec1bf060d3dee2ff815505713d962528f650a993de626481d29eef13a402b832c9eeb07447b9c0711ee31b3c346c7c50d193dbe02080c09edb1e6c3684f6b8eca1f4c3594f69805a0e4407080b4862f0c2c18b4f678c3e15327b2c7970f861e127abc03703a93d5628e85488d033d5436a86810e623d5a7aac03f1ea90c7e185831e9ec7147c2a44f61863615347afc72d0f371edc3cd4f5d8c3e16b27adc7310d023d6636a81d09eaf00fc18584c1063919f633e87b10b593d5626081d49ea71734094827c8e831d043e187289ea3134401e831e9e9f03d40854f4d89a607527a5c1b3032a122c36187d30eed3d26188859101ea10127a3c1d50d5b042c2f5c6d30bd31e84356454f8bd217ac329454b862a3d1a24dc54f0936152a7a3c53701420de2370c49f0a090f1e24183c68d071a0c3704f458dbe1cf63ba873c9e8719042c387d11e831f4c3d147358f861d02339c6730e691b8e3e186e29e6f147c79b4f3f8a3e147473b4f3d8cfa1d8279dc4df06551e4628386778cee1e4279cc59304691bf633e86fc8e6f19dc39b4f378f2e153279ac3650e8a1baa799c7410f861e5a36dc7c50db51d1634087448db31f0c36c47058db21f0c3824f318f6e1b9a797c0eb1e5b1df4795c7a90d453ca6093812500553c9e090811f00553c9606480e88d0f1c2c3e987c6860b0bc418246858aca0f6c3328477019206f424687770efa1a1c342876f0d461e9c21f80e707161612791c34107ce0d0a790c3931d951926324864302ba0b1278fcc7b07c2286278ecc9507ba287a18cc30b06313676018803b006e367278dc1bf0605) (q (ReplayFast.packedGroup 6 0x5da57bc6bf0e211bc638686f093e31ad434446978e6e1a5a468c14d05711eb6101804b07d7003437540a987d61eb45e980a917d60f6c2308be68f5b11ac1f546858d6a1c7c18343eb8d0a27c405483eb17a60f7481243eb8152118c1f58be68d0b2fbc4f8868517ce2bdc5dc81b120121c8c35f82d308ba2f4c0578177029611245f0468581520fae1f08bea81532fac1f589f1015211bc5e9846717ce3fc422d848d17c21ddc7c48685174e057481e8fb28d0b17fc0aa8685168902b63b8877881532fbc5f583eb20922f9c2328bd3089e2f842fb84770a8a2ee432e89f103760bc44688b450192159437e8585015a02a43d587a30f5a1a947c487870e4a1dd411385b109ce0c1c02581d70506099c5cd81e304fe1b7c086800d029e19fa822c30502ee3fbe35f87229bff032c07343eb87d62fbc6ff8bd31fde409622f8be69fdf27c48238af69bff0fac5f78af717d62d142318be7177227c40d78ff111a23fbc1669041174d0fae5dc8af71bfe02941f54dff93e206bc80487230d4a41121f5c9f1035e4024391877f207e2f9c16983eb1fe237fc0579024a05f40bc18e46fd8a8a413233dc111021e08cc37e867aa077052481d506582b2056c015503b85a240ea82fcf2b0d850fae82f846107d541863d18584a0bf417c5f78be717d627c41f58b4520c241945e9506981ce419e795877d091941967f888d108b612345f086a3174e418e0aa85ff0d0941862378beea0bf2f9c824cbeb13e22d145dc81bd1fe223442468fef0d46412282ec3570e9a0ed282dc35720b315b41da459f8b3e194a82bc56d0449415628390538cee1b3a827c77f091d14d629a8208a0930b3c5d343eba0920fac827845f17dd414633886cd03a9413e5f589f115ee2f4c05781af0cb215145a2904d8192159479d504b82920b340bb500985a64022824c9f115ee0fac5e98be7208f2fac05781af091a1df4795904581ce03245a2501b85a2406a821c0c901cd0fae1f58af6a07f196c24743eb87d627c45f38bb91fe223445f5903f059a410c5d3502185a64082821cb4520831a8c246503f93e22fac8108be6a07b07e47d28b44a07717e415d50398cba40de182862520031ec438e4ff197d640045e98ff107be27c281ac7510f153fc64f88ff105d62ee40dd82cb17d63fdc8008bd317de151439087a70cb216142b28b44a00340042328ff0a06706fc7f75023837e0b2c7f74fd39fa61612800cbeb17ce0b2c4f881bd20322ee27ecc48f1fb204ea7f8cbeb13e2408c7f88be720020f7c2318bd2a0032bdc0d782cb17723fe439186a50d7e40045e980af1f0d40067f88be708c6408a7f8cbeb20023fc457b50118cce4042818c18b202940be36b8732a05b069c0a0502b8bfe0d5c21f50299e5209fa813c0d5076d408e5f78af705962ee417689f1168a2fac154902117ce408c1ef902588ba2f4a811c2cb0aca03247fc871b1f1208940d8865d2022405c29e85431f621b8c36681cea04306c480c501f8c22111a80ec11d0815406e2fc814905e6196c0d984750eee1de438586bd0f620aec15c817502ee189431187dd0112147c2c980f3015e15243cb86e30df61b2410082330b7a15ac3c3501987c23fba7f5c12304f92f1e2b18fea87d70fac5e35017819240561828ff501cd404e2b290119ff23f8c2c250038a8a19640a585f706ae1894801843e8d831b043e7500f82aa10fa806c12304fd3e067c0848e9f0f3e1c0bb500b822a04ea804c65d0609401e27c8340a00b17dc21f50038e321f32800c3e113e13ffe2678fdd1ffb3db42a6458986de028a2c1c5890c62160a7fdc1b3091d3fe60d88ff69fe30b2c0d98ff09fef199c1824ff58d4a1c8a7f9c66906093fc65dc8fef8cd20c147f6cf7f091d3fae06583b49fd33cac0744fe78f4e161a7f2c1771f06123a7f1c7250f593f8635b87229fa7123c7d7c77f0f553eae35886c69f473cf43974f998bee10f27c7c10b001202da7c2c48b1f0318943d887789eeb123479680e889ef13dc363405d8cfe1dda02dc05b00ba06a27b0c00d0d893cbe1f08f2f09193d2e0ca878a9e77039c2c286a70f593cd62688fd28f6f17dc3db4f25819603a2791c65b09153c6e38987828fbb188c26586248d470be4351424785f6091a3edc4751e951f661858f6082e706cc0b947d780623dd23eac4d31eb91f4e1788f808fa30e4c7d547cb80663eba3e4c08f1e691a0e17b86828f8b0bc47d1431b86160c6a3e1c30b1f1d1ef62938f988f6f11dc7c247a9861a3cea3c0c03b1e990c1e1788306844b0bdc1124369861e0da23bac1bb1e490c9e1868326865b0c34196427585ea09d2113c2f7044d0d96187836484530bdc114422385ee088a3b9c2f11e350c0e178830286030bc418042ff85e20bfa393c3131e45100e188840286530c34194432b861a0caa197c30d065d0ffe18883fe88030c44200443f88ee10fa1dac47b076910ee23b843a8d731c9c35c47258e4e1c92389c7270e251be639386f88d4f1c9c35341958f02065235fc7810d7d1d2e3c0874a8ea31e043a847198f021dca352c7810d491ade3c086b68daf1c6436b469d8e321a72349c7190d2500363ba800c8eb31dd43ac469b8eea1a6a3d3c7a90f4d1d3e3d4874e8deb1ea437a47678f7a1d9a3d8c7cb0f911dc63e587708e931f2c3a4470d8f961c323c3c7d30f0d) (ReplayFast.packedGroup 6 0x3f346a8517988fa120c1fa51779f5e16126cdc4c91ead363639986d7225d362602080829adb177c3dd8788863300fc18c4d0580ae13a419547439ada1d0c1bf8d051b120e048b48d8c8e871d0c6b6475f9f7e17923a1cd9b09a23d6a18dc1150372196c7ed848a80070e1c28e875f1e7a1d0c397836700060c6a8bac387062d45ce0258670a2e30e2418f516f88fe120c7c6c39f1f1945b623f8483014214dc1be5159873a456283dc72f20f5033e06780d30ce13f3e7e785aca2d709f413f823b03ce12fa8b4c47d09060fca82bc0d520ad0cf61a5833ca2cf06cc8aed15d091d365e2c88f609a0b11fc2418f8d22b234141c98d96a2cb1a6434751638cce158c0dd83d922c33f9c183515f8cca0f84246915d9f5e161a8adc0b50d3219e27f3cfe70e4140068008622a2b311fc24190458a5a0dd219ec05f067940c61ef80af035e196416990312089455e3088165058d455616982d115193d7e28e84cd1ebd401e0329006864b0b847a041dd853609fa08dc05703c1016636480890dc63ec410083110eb619c42028403023603440ee83251ef61c3402c51538b32167415c5151899e07427acc69b1eb1453e277833e8d5b1ab47ee514d9e9e10143ad86a8a29705bc7a7514982de3d1a8a3c53706f515261c8857d0a914516045838b0169450e18880fb010e19c28a0c49f0a9144de045851d226d44fe26f804d065544f628e8364a27713845f5513989be141a89bc38b06c944d632586450c5944ce04f80a1058d41de2e69076a25b08140b082c081fb03f411a912d03a90fb61dc83eca2631b6c367512f89aa00fc0ea512d8df61b32895d0090cfe1c6a894c1b12089449e07e859d08091f0639287c0a24b198c2f087c10e4a0c1a891c663060d2fd657f8bfb059a2fd2890c6710d51447e394911d8db2078279dcf3b09aa134c6bb4f3ba13a3cea88dc6d70f014466173825a9ebf0c7c7af8548a22f135c28a4f3b99fa343c10b8d711e76084c6a44f3b807635840ea86d30f423cec6bb4f5d8a3e15341688fa89e7716447ae4a59850e0a2c52c401b8a8a3cea009c0130036020a88ac491069e0fda889c01300420302888c4e10a09443e2c887d4a1af435c399510d839e3db67b68548a2171524884d0950f3d441e2be8504a20b137c28251038dd61a6c8564f719ee242226ccc2ab1a6134a669481ef1b3144065fc828918a543fe25a8208a1d302240458d3121d235527c8c033063a3e4403850fd8e7a1b1287dc67d0e7513de29384f71f5136666cc90cd8992433287cc7010d1143de257855a8e9f1d3c3b44d999b3234a2377d0930dde1a0a87ac3ab07e543ce0268072a1e300ec09a8764a193174453582a71a85429609690a49b333664864909d1a9a35a426f81ed19be00c40ea86cf0cee141c2ee81eb1a8515062a086c8a14f14fc3644d999b32429c6bb50ef809a04d403950ed811202d2875c49107ed43a617c90e78a6e02841045053a0a61412872c51f0d91438e26f85070f2a438636b90d0a1bf149c1b250dd9582436686c8c18a1b71a3436781cca1b30a141448c5ea1af1b5c7bc50d59e7a1cea869c4df20ab132482a8f78a1a300c47bc47d38cd21f4a867c47b01aa06524d0c9a1050e2692866c4d31b31432e00686d4945b28b464183d31439432617d90c789f201940f445eb807604d42f550c5803203027f7cfef02e9430e264909ca183137c19350bf811e149c1b350bd811602da85dcb490512297285cc52d0ab542de109825aa16b1e6c2a350b3839a42a405a50b198e60a2460250af82123f3c2d54ba9859a2ea2856c089016d42ae28f8fb0a1531a6436850a7807e40bc7bc4aeb95da2bac1678af88bd704242f58f78a14b174415350a389be4286026832c9a53427c69441d38076074a84fc4d5213b00fc81781d4a1372e5c5378285175542663d086d283a704242f481d2a12f16ac3dac7b5212b1b5c0ea50938aca1612848c2f30bf21e1a847c667202b06ec80a4a1ba11e286c64183d91439286e1f083d51435423e50f8c8507ae32527adc03f0b433d6c18b459f8b42167a846c5f90c49422e24883eea11300ec0e6505981aa4162252cf3d09492f860de80cb17c2123a843c03109a61d9603986b79ee20752359c5b7022a19840dc81390d661ad435b87650ef61efc205848f0bca0c841e684fd06a53fd67fa8306a10b05242fc82b8a1070b947d95081822a16dc204507f8dae1b1a83ec22b04b141ee26a831ca0f30a2408985b904e941de0948410a0eb06e409d50738b6e1782838c15902fd3f6633081b91fb141be0ae82df02fd40de32e85f7206d32f617c815d035132e60ae82c6946728cc6658a3f07ae32f2519ca3307c20f6465c4a3394760f54519458981ae1622836c3e1192d41ae15d90618e1a1c727f9c1bf1fe532c62ff900e945b0f3c1ee8a1a8de31bc451d8a3f07b628b2378c6f107ba0f8465846f199960f7c65642bd9f4a1bc415e504983763e943338f890e360c1a823c1af0cb202bc37e503d8f0e41827c3c1af0d4a1afc7c35025815e06bc7c0c3dd1f013fc606581af07ae3e0681f8f2d9e5a039a381c11d0b7e0654381827297df417c073405d88ea045402e848e97d7012c0f14be78bee189257bcaf702e92f861da8bd38e9e1df25dcc65b1f012e9e3bb848e973704742df8f4a968b01a407446c18d82))) (q (ReplayFast.packedGroup 6 0x441e323864f054617ba317c287220d179e11d8fea8bc7179c31785e2a34b06cc4de4fdb8372044c7ed4aa9954e0f3c55451a38cc2123a7edcfdb0911468611b8f52825304a41404fc59f8a123a8cfc24f04ad467611b825898470a2c1428c229ed73dac09d477385a61dca8cdc237064946660d08280a32f044c139519580e2464e3468674881716dc20551918cca123a8c7c665090d46362dc82890bc927c64f88138a31703d42015189806243440268f72a30f04a413f518586fe0fc288ed11d0d9942d685a86d0823713a408d4f5983621f1616987c48ee31dc438e4be7806e3d6487646c182961b045f351838e0209ca5eccbd913de0f5c5f2517f954e312c1458c7ea2fb10442184a3982ca0b22518ca3114720f3c51547c18f8217920abc1570cf145ee2dc81131e9545d633081b9091d1f0e1c387c2a2e317dc3c351698dbe1cf47bb514b87160ed2886c1bf2219439600890e48f5f033c3d751499fb6123a3b9cfcb1efe1dca886c6691fda1dca3afc75f091d441e2dc85e49f7f3efc24750ef873e0de26fecdfd070e37ea701c3891c05439600c8082a19f017c19f50c38b2603cc11a509d81e633ea3dcc7b90bc101be018806e8b3b133c88640fd8b3a03f2356c0370d5913de18784f68e0711e4381405d83720172123c4bb048d421626191068a93130c2a44be187ae2f82377c5650ddd411e1ef9046a027199c80950178376405a6bfc4eb1afd41ce0d9848a9a4706f46915069807245c282fc4c71fad416e01a914aa0a70bdc867504b81aa416a815c155205540660dd904283cb06f480c4127824e07920eec12303b940d61689084a01306c48044fd1836640fa3e8c30b0fa11f2e18587ca8ee719a43b94e5f89be138472f4f97898e1f0a7adc4d51eb53e460448f8d8a3e08027afc4d106393d1e1b780d707893cbe27584ed0ca509ce2dc827297a7123c5e983b69aff14a426b84be80c301840d441e583ca09fa6a3c3dd07c231f235bc4e103c101be35b806e9a5f167c126484b836e04e2424c849109612fa696c1b1037606dc4cd4d2b859a2bca692c56f097d348e06483e120d1347e06583d90ac60eda68dc39b1a33027c221837a9a2f158c8af4d15829634360d981769a1706c48254acf850e0a145674d098cc241ca1acc30d0ce61b241ac913e99f7164c1194ce780763d1a1d9c3b30b591a761bf83f28bd71cf436a457b805e43ba293c4fd0a4e01522bac481090645ea293c69d0af615d42f58ce703d6149a673c57b0aea00c426481d50daa1cc418e8d2a99a313242f5800721e115ee668857a99b300ec8a4469d81ea1a72668c48309023f348618d2a8fb300ec0ea47c7a2fa126484e469d8902120c6978fcd1afd17661bf83ee8af707b469645758902120c6738fcd19b1149e24084831a8e3f3469243a580620e92291c5ad007e3f421d2c04b0ec90c8e1d2916880ab015467d8323042e347a191c05519f611fc24183231f1a345a191c3231a46148c3a1918309920c3c362873122ea344a191c51d0a3e0c8c68b45238b22346a1d7c1bd1e5d0d8e26190e4842316442d540558422347c1b180550e860ebc68c839b22d110d602587d6875f147c01b84c9075d0ece0b3861508e10ebe884854886c70154191d16d1a1508468ac8054834b414c0e8419f89c2012c0f040d3894216aa059c1bf0cd20c1c7bf8fca80ab1d0c68b808b0166344c263803907120c7c394873500aa34641d6913706ca0ebc68f40559a2645a41d08d1b00721d0c2638389063e1ca439a808b1a3e14741b3843523061ccc34e9137061e334405a832300721d0c2638389063e1ca439a913707660f34399869d0ce6022c239832d009a015405b81af20be03a2059cd130e863454263848309023f3468480b308d20cf466b804b1f2245a40708d188167345c1c480390e86131c18f87290e6a1cc468a8363090612047e68d09061e460c66880a508fa067c0d2847308fe02cc686817f08e2084468f83a90a3a44dc1e686c50fb23d7c2fd861d0aea034a108c47f08fa067c0d280a502fe11c439586770e661a7439487350116460c1d0850504220d941d7c527041e342a108cf971a3102ce68b838900721d0c263831f0e5619dc399869d0e521cd43988d1506c6120c2408fcd1a12022c187918319a211f4239847f04221b141b285fb0a460ebc23885070a0a059c32f856301660f6406945239a2e0d8c3a19183071200e4263831f0e620c3c36285fb0e521cd404583650e661a74052847d08fe14ec2918d19075215f4238917f1955148e8c183890072131c18f8731061e1b14394873501160d947af83cd0906120468a8fcd1a12460c66884730aea15ec069c72b0cee1ca436c85070b661e2c3a883b701a603540f043af8bf60b2c39586770e661a741c48039098e022c8c18cd108fa12042398d1f074234641d785070a0a197c2d983d90f161e1c05987190f8e052c21e862507f20f5466342118a3a149c68f82111a150d8e3a18483090234547e68d0923063344239833d19ae344c1c48d23098a012c016808b063e1ca4399872b0db21cd4349867703c607841b3836300e2141c28285b901aa159429180e10bb240d41db51838902120c27084df1a123f3468a51818ea20ed2191c3fb064619c219ec48109060cf28bfc16707ae02ca8bec4810906138426f917b9a56) (q (ReplayFast.packedGroup 6 0x14bc32984930eaa0cc41b98c8c8eab0dfc20a8a2c8687103c669847308ea43bc6eb83c10662110c0d484951929003e6ab847908ea003c6eb84530892331c30f8d4a801f11ec23c8475095e1d541b98343196a113c007475588ee11e466143e388021d8c2be84c508f611d41f187550eb21e643c9914121091cee2008763062e353c3b18401062e43043ab873a862f131418b47579e7a364a39cc7570e711d8e3b1922f080213149198d90a45f1004917838f042e13146819233807e1cb2917c03f08021314396831f0e661b5c10b8d9b1a05446e01b8f4c8ec7358c20087631a2141ee39d8f3d07fd1d8e262803b0ec20ffa340c4010d02358c1ff87630dae1e046884d4b8426352a7d1c6d71fb9364e1ff8d62862f0e3418b847b08ea0e342be83e2998311dc23c8475190e1084660472d863a3e8c1ff43178e5a0c5a6bcc041245d0ffe2c8847708f20ffa690d11b0ec5025e04b802a8803348423b84791af200f46c980f508023cf483d407181c201c2860c47b08f24302918c4c90fb148be04b80c0a42b012c03951e78dc60234101814d0ce10d9e28e836680e300b403850e1a1c21cfa63cc0d524292f5e1f083d917ad1a2607880ef01e61a22516d1e7145a31ec1eb8c78a45b0bec2e28652a28f02848a3433f80ca13e419f509789a6425a396c7570e5948ae14580b28b83170c2e084bea453159434151ef8aa247ba913c56307b216127fac1bb1fe948962db85e4853f0a7c8065223834e0f227facff501d1102e08a840a9fc33f848c04f7d85163df26e3cdc70a8d13d627a8652a4433cbc28a521f837647fa90ec1bb060948562b69059242a089a90dcff501cd48660918140a42f0f6484747c18f820c1a90ac7510ded484e0259211a19607328b3c66522cd476607a80f31d292cd61678b3496072c0c8ec52058cca196c63a51f79932313c1698b1ca3bf08149024dc78a76371a8cbc66123bd461e0da91f6a163197c85850278512465a70bc56d204d179e2e485e69c2b17348c3435989be0d6237ec3df0df919ee089867a9c1318ac12d4df99c2a385c1c68391070638226facdf91bea0e341c88df29beb37d41c98eb49bf33b1475d838f1bf1483e330848aa41b0e0c7594c3d98ba30f41668b269c2f385c1c2838f1de9385e70783811c2d482e0e790990b5d482609d8fe105fd481e1ed9176a40b05848f9520383623f8a8bbc66522ee463a900c2cd187516062c09180a3fb0ba412d4fe3a3fa46022c0cfe30b0147fe7fb91fd9fc645aa86fc08f21bd47ee26484cf23f3135478351dd89c241528e7c5930b5946be2c885ac97ef0b345fb515d8cca4572541c2871505467e02584cf0fad42ce04490b2a1af00ec6d84ee59dda341472d4dc7899a3e52584cdc71dca3b4c01990d71f2d2b3e5848ace9fcf314462583db189d303e3338fe71ff12ff664d8287181d2fde0a4912894a70a245fe4a47948e294a59bc1b705164602567d1af239d291e1458a46950f2b3c5fb828b150d20de41b8b36a303199c183483f850e0a2c5404837906e0a2c41f516b8cce16127d7d18f0b073ebc2c14f1b8cca3f4a2c0c6670b0131167f18ff696670a547b9916a961346bc0db81b114a12c0e58182cf05a62c22581cc45059a2cca529cb03050a294a624c7490ef130867e88f1b20752fde5678c2095272a4c1428bf6966f477442a4b0d966e0b3c1698b0c966f2cdc1668c48984b467c12d4ad395a60a146124fbf8cc23efc6844a179376285a757c1bd1d5d40ae3b8902a9fcb46043914eaf815e3f9202ec14b00b927fe02b81e2937726ec4de82d113fd1a1e343903a9d533a9c75783871d51477e33191de93770b3c16989ba996f0f4c65b51f7836e06b44de51f58a52156a8f9c2dd058d47c60df848e845307e411451ef8aaa12fa8f6c7b10c4147ae8f58a128ebf19842db875ea3d70f6c50551e981522784145899ea3cf28b450c519f85ba467a8dfc7870c2e177a737c64d0c9e0b74735c237237e0b124fece6b1cd20e1c73749b387c20f7462e49a193662684145828913e926ce50a89b3050a27f28f2c9f305a626e28f1c01500460302862c33500cd003e00790c4a3c30f8451151c585ce05fa554c2f523892a365548aae948f292c1438a4694f72a341438a7a906f20fc1438836a3bf195c63851dd926e0a1447b51db847609526fbcec71bee0e4c75c51d9962630ac1688c70a3af475c5958b07859e2c1a8ebc773059a31028eac2cf1609474e1c48e36a3a315145dc51c7a38e2eda858c6610cc631b2544ca89050e2a82611cc23216146be0df81b30372292a616c479235d14c62988208848f31d458a82d11859049e0938246a39f2a7c0d68b12a39b0a2c53751cb8cc6199c64d51c989ae13aa8e3caf5059a2e928e2c1490e05470e04980910351047608e87daa38308dc19291bf834209f251cc1c9039624a451c88faa37b3dcc46d46878d0e42328ddc10d050146e60a581948fb7052c3ed51b78ed61c8a41fc83f051223722f3c2970bcd46d60de83d7091d46ce25884b50ae5460e1e7904a8d13460c34451ad8c9a193c12291ad050146c638882b8a35f16dc84851ad83420b228d5c15d05be46a611b82c49ee7071c0e5827a95ef40d4168814915ed13ae27585149a4b00c47b990d08ae315c4692443988720ed28d3c23f0589380e76d8e031da5) (ReplayFast.packedGroup 6 0x33ea459c3931eb5211e2cf824e8037196400d48438952156a3e7c3d923fd1f062c880f5215d060e6118ad081d703d466c849d22990396072818301d51ed617a81130d711e4e2d285430c411d8e0d082c48ec319740a591288ebb032c90b443f891e02b421f4759859a3fe40a4906a8eaf0d141e5411d8cc204723aac60b234d1cee1ee8eae8b070f842c1848c8e731994827472d8aca457a304c6091c4238441c68e1c8d0b248448e802a8d03211c421802a8ca302a41458a708c7706dc342427d86fe09f402c46338992073a304c609071e0e4c78b46099e160e4477f45eb8bd60e3c1c98f148bd73c1c1c88efa8b8f17ac68245478a5a0dea177c50d0a2212fa146c4d509923ae2058c03703aa42a4058427d896e12ac2ad42398b8a09f2119c23904f1041e832817e80b312446fc400b85f60bbc6948cd3020e18246a4820b0426085417382e91a6233f46b890e9006e147c7ee8f9b0d9a1b5436886fb0f3635dc02c800b1a86343c0798cfb03b20034186830f1a9a35540f98d690a92357407bc3b9068a0e6c845400b8a3e3f7436686e304061b443cd86d30e121b5434d86fb1f36086c10e84cf006e002a02ccd770c1235241098cfd042a35c47ee86cd099e082c698851f006e43a469485c71ac20c442c8921300b1002e28f82b10566164c12f82330016001c07b85970a8e18cc0d881ad051918ce05881bb15f5151e0ca87230f1618cc6048ff70a8d18ce32e8657051d182679d8d61006e073468786d50d5e416a083cd2919a60be417782fb0c12041c59c8b93173a22cc12f826d04d607646a181f303e2433466f89df174a073c01881bb019246042b290490cce1b34391871b032a1e1c29291e689df42ac37186cd1fb9041e30484ef19fa00dc08344ef841a084c27741079aee182468780f31e76334c69482f905de134c2c987810d9a1b5436986d10dc61bec35787a10f3608cc12f826d04d6350c319810702ce05bc0b681691a92082c10a82ed1a6235c430a82b30a3e3e446e385a7043a086c32f8f4a8c6734a417d812d054e07cc2e891dd1ad1182617c82fb1a6e35dc79d82491ac200dc687858b1f4e04b486490968b8f358407a8d0e89df36646a444eb899e3db47ee447385a230a220ec1b7037626ba207d1ef0c590ffe28f854c87cb022433843c3944a32821cfc4d30f6a46ba1bec3db23210de62c8840486eb13248714371a23a07421a1c48d1efe460219dc4ef0675025e020809686730ce4145828715090ce654e828918010ca63e7872506090c9e50e83df19290c5e35e871d2011061e1e183c50c9e069c208400f8346111a001c165203d000619c847b08ea000c18b800108a632ea000c339001e11e423a8001030e0dc2000c417079a1a040008339082a0c5c0018475064e0f0c189832908a6263a193c3170672000c000800f0d0211cc23a86470c9a1944910845108a60d0c6574003867211dc23a8327082a323419c8327082a11ec23a8c83079a1a040008339064e105423a800307860c4c4a2832880071a040008327082a1854007840108ee11cc323864d0ca2105c9108d871b1e11441ff8d6b23ea000c6ca432788f211d419c832706e311e423a8c890673108419c43439b0e0e046b54339882611241b8432987860f1c19c81a3088e182430684be864f003c0c3c429084e2b24662847908ea319c31d81870c660c9a18bc31719810c9e14587c080030d0c200800f06fa0d441bc847b08f200046b18ced1afa00cc02683290e7e1b5c7a640018802003c1a1837906fa0d44193907b00010c9e6a7837519c9000623d8479064e0ca424c8001009a1cb4670437d86f211ec23c8d811b1e35ac268872d07fe000486a832886f30d2c1a48cf11ad6363c1bac03309a21cb21a1c34308f211d41ba844919110dd61a1837188ee11e46434343801e1a0423b847308ea0f341a1837106f20df41cf837506f6026c20a8d6b19a60f941e4840f092a32321f2c47708e611d4323864d24421074646439f86f2003c23d847908ea0dfc1cf8d6b19fe13ac1a483511a9e3384070804d07ca1ce419444eb86e211dc23a841319190df61bc83710686003c34081a3013e0dec1be839f1ad6171c1e6873b083a13ac28a84ef07911cee23b84751919171e67f847708ea106c1a88ce101c228da207c40f078206a21bcc40106e20d0c1bc840d86fe3d6a1bcc47708ea375c1bc8d03071e104c654437989a20ffc79e872f06f20f8e1c78039063d0de62688cf9007a1cb21b8c41306f210041a1840d08a20c5420c8417082a114c1f183ff1e7a1cbc0078681080211d41e6855b128a0dc46ca8d1d071a3d421b8c51509d6171c1b843e3882a105c20c837906860c540078681079a363c1f1851509d60dc6277837087c711d44a285c686f31a041a1840d08a20de41f1838d071e341c229855a881b11042098453082a105c20645c789da171c25f440d99a6003c6b5868108e619bc9104371a44645f21a1c4af0a5a0c5c1b883730686104c20083e3071a132c23d84750832115420a8d631a222a3459683ff020a1d821f1c47b08ea104c6504343801e100423d84791b2a36446b984d107fe1d7439b872d000200cc1948cf31b060d44867431788ee11d420984151919003e200847708e611d43b1857d062e1cec66983e306fe0e0c1c88d5719fe003c20683430a66)))) (q (q (ReplayFast.packedGroup 6 0x1dec3bb87670f761d3420590810b2a17842f284df009a03d42d28f4f09fa1aa41a986730eb61b2433883cd0f520de41b080cf0ace0ed2023c8370372196c23a83090626122c3bd87770f76011c3b7874f0276219c086818903260454087846b08aa23ac47288ed082217dc8028f990b621e1c1ad85950bc2179426e84030b4a1292023c1b90cb611d41848701008e16540f081130b72409c8c690790272178407984c509c2012c0178f4f0d521b6437d86c909161adc6aa87770ad242420f0c65b008e16543b381b90612219c235848b11ca1de43a481e101ea00bc08586a90bd21abc339875b0e5e1ecc201840b1a12489426f905f0b4a44fc2a08359079e0e522cac5950b4617820f0c31b1ab9011e380876703724204023813902263572023c1b90cb611d4017848b0eee1e0c02380f102161aa437d81e1133205546aa8d5d91d610544704d558b72409c79c85e083c30c2418a800308aa21ac433815122e641e2023c76f005e0c547cc8999000611544358cbd10ce42442f290270f6a41e411084dd01e6011c0f0810b0d5e1b7a4ccc971082a250a42cc859133206e4330848b0f061c946aa4d578516101a65ec3130b6e16e465e4d559efa101a6a7d1ed0ef11f3e2b187ce9a9b0b4c3b04d4ba012101a6a4c2f71149350e33385869a7315944524d3788ba24f2340c4690d0134c623088709a3b0e2476e4d1b8cba1882687d09f1c5d2a761ef8a9c9a0f15941f84d039fde487267fc0af1a4533f6391900899f706c40a5817499f317dc32e862299e70bdc4444cf1a0c240d2676c5c504f51d063a0913682bb05741604ce589aa41a2600c037011641425d4c4cf0a3a41fc0ea49ff88c2232a497c92f111124ee6008ba89267196c3ed492f81922002490c3ab07e9225e01887c3899e442a3b1c23704f609e43258762899b13343e1486f8aca22aa406c4e913fd101e2038ce5125d101e499880d112e348c4068407127611a42368921015e21ba672c40708be24ea49bc0c911bb06f4073440791ba101c437846b1242151449948dd91ba24ca493c1bd1e5a123a46ec8dd124e24ba495c5651e35249e44b8565101a23f60de83e11e352376203846110dd101e672840708ba24ba203c927080e24dc32b88dd112e0bdc18a84750366122c3bb877f0f16424447e492799f2225a203ccf319da24bc32d8cf1125617dc0a58417124e06cc23a889705ee122c3ed87770ede10f4203878719f315944994cf3912e03244064cf188a23392676c45d19cb24844998897208e2032670cf2b0efa123a66fc1bd1e35334e18a89010006250a663c31302260454662c8f1198741dc4b94cbd90ce41dc43b4cb58ac63c6a657d01b1fa132a60578a3691bb0c4c2dc85b711ba41dc4934c89846e0952643c2d1211923f647e85f7000624aa641c64d079508e611b823898f30f6c2a28f1a988f070465e4c0185a62baa5d4cba915d52ee65d28bb717da0b3c8864b998c52189c3294b9385c63f5259ac1b31f892c2e167908c95a306cc5dc452b8cd617ba294c5290a56194a3a7c113051241d239ec5570aa612fa123c2470e7a2c2c1698c468e7b0b3459a467585ce09622f5c5bf022a3dac80e45d9870e3afa2e6cb9914ee0a145db453797ca0f744f744f98cee444224bc3911bc9110e2f58e1f0bd638642f5838d1c190c7e01e831e888305ac078810a87fb0e7485c40ad829602b21f8c3db1e350fbe0de91a287db16dc08a83d90ac6032c1da874f08110dde1ef909282531734094432fa20642aa008cfa307260cbc6de801107223a4c1bf873f069a0d142488e971d1e43d489f432f80220e4c1c8834f1d250b1602683110ce619c41fe90a283d313e40f58f5303d102867d1879480230e4c1c58e9107223a4c1f8832f058a026c04f80190022002c69c837701420fb21bbc39306ee3a3c1c58e91058a026c04f80190022002c69c804d07db36f41f681a9027a020a1f6c13f21c90cbe27084df1c86110c74740a1805a0e4c1c58e91058a0284732851f010a0fc4261832e86ef0e4c1c88e9309220e2c748837f07d90cbe7138e951d3647641888d96858b0e4c1c88e9307163a441bf82c506ee11241f742c58726125c72183911d260e2c74883b91d1e015c18683ab07e20b14732808909c23a5401b8fdd0d9a19cc338836307fa0cba162c37f088214dc68d82c4892f0e4c1c58e9107223a4c2218e8f03ae0fc40f68dbd1fba1b5439e84df061a130c1c9838b1d220e441bf802d009a44fc85183ab18f2152c73280890dda3a541fe800c87e30e4c74b83f103de390a220c53308820dea221c3b9067d0fc61c983911d260e2c748837f08860ef41f8444387260e44749838b1d220dfc2218e650a6e451c68d8441058b439c10582c488870e4c713803508863a3c24b83ab0112476402b84e9061a19d439b832a892f0e4c1c891851d25110e1c98e9707223a4c0058d3907163a441bf83b9229e00640318377088606a424b8393072217647494541899616442a091ae86cf032c0d882f108f646048b1872323720d9a14fc5c5053d0d9e39087a70e461d4435286670376489c2b180cb09860ed4073851d014e153479983669593044c87c9026953b06bc057904c951b0b347fc4a85850a3f8a51bc14905a205da056c1b3232202b421e4a2d89ae156a4efc6fb0b2603cc364867103be) (q (ReplayFast.packedGroup 6 0xf34192437986f2089a1acc313062a0f2c467855d0c9a199c1ac86f70e46089490e81f905960b1a1acc8cf0cce0c5418983c5079a1dfc192d1f111960fa445c431785e2052c8954193880e0a141418193062e030c18983150192032c444835911350c5e0c980c305060c4c18a83170ffa200419283599cde0f2a192c02501aa108c4b5431783260a0c01285c501860c4c18a87fd10023eec06a82cb102a320c7354193911a032440240cf905624cc06741878b8a09fa067c315103a000c40440c18bea17cc365405d8b720a1c2f040598aca40f2028d19300e5011e0db9180804b101c0128403131a209c4558047091a264a023c025104e100c4c6804700b20b2c18486a31325011e012804700a2117c4c64051804a0c5c413805107c2264a028c2f1004a014442a804708a6260c1898669221a20dc83b846d12f601744414059804a011c2368fb880a30094214894c804b01442148051083200944a040518626016483b840300a2011c22983150326033c0c3866108ea286c192880f0eee06f4420894b12860304470893f0e9a044c2dc8563019619fc21c8786864b45d41f787f484fb06e48a440cf8326100c06780468327105402cc40300a20094023897708d2256c2368877113a33fc40c4051804a25cc20a8946804b011c012845f00a20162067c46907ed0146012804700a2033c234893d101e0fbc3be8f2b1132101c80c80af08da21c2067c429004901462148029901e0f844a54025808e0f3c0288403109e20b4014801f004a005c3fa8193019e0f7434041938052007c0128017015e1a02067c7f5105a033c3be8f2b0366410c41840cf8cc241ca028c3cf008e114c028887b035a033c3bb845308be483c4bf40cf808e114c1e7805110f606b4208811508f21bfc067889f05ee19fc0a181491216466c19288ed04560a2413940cf808e114c0288193113d01460288047022a0f3c23c840706b20bc4145845f10fe20840a580cf032a1c8c8c0898880a310441e78051008d04e617982f7112101460dc8661022a11e4234920f0ef61d9c205827d00a204e41e68313062a030c1d883c512ae0f7440a427d8ef61c043bb87f904fa0fe433f80c910b90fe60a1815510d60c948cd822b204e219a13ec2f710b901460dc920f0ef61d9c84083fb07f2198408a8051027309f43ed40518372483c3bd8767081618546ab80510372045418481391f7e1d7c08284c5094a1ebc2d644a5898a43ec3d44411822a0f3c023845319e6218c46384031196198449787da8807117c02343cf88da011a09cc1b902721ad43bd920e86b306b40da87f8808f011c1ac842911710de62b288ce86b3011c4198407008e02a414583590166232a1acc047084222e218dc46110c5011e0238425008e0c6c1ac8407054210a44a680b31f760a1c16788e112020d6e16e8c8886b3011c21489528637011c02cc429128d011e0238059063621fc1ac845512fd0d66023831b1312011c18d898d06b6016443f89910cae11ac1ac895e86b70c4c2db85b919890d662fb84770a8a34e46a487870f4622941bb88208637108402c8d30862f209c06488aa84fb0bc420341e188f211dc4b840c185ee226202cc04700b22644210895280b3011c02c80c1109e26344af8821019e078469c898883c30784228897e83c3195c0d68cc71a920c4c23b85f7029606548bd878b11e216dc66140cf81922292060c059084234da02cc047019e101c16981b1062a1084060827d03c214ec02c80a502ee052c66941e199a60b4c32e81b1062a0784360427d862e101a060c047019e101c32e837f02ce009400b831504fa1afc3e68c870a76030402c427d808e033c20383151a160786052827c819f101c169865d0362059c427898d05160c0c39186bf019e243c6548820819f0dfc18a800308e1011e42c80cf008d064e064881c831b0b447e340cf8cb606cc24587830e4a352a023c8590cb6011c4168455109a17dc42a8475097612ac25b84b310620bdc420841510921fd42db81bd09161ddc3c3856510a5011e42c8047110611544c180cf12f610544a640cf8372196c2458777022a033c31e85bf11ee06e423a88ab104e032433f8155122a0b7c8ce40cf8cb6122c2fb877708ea22ac17b878710de264a023c1b910b2196c02386b50ef6122a023c1b910b2196c1848313062a011c83b8d57019e11ac22a848b0ef61ddc3dd876f031a16cc2da85b712b625c40f085e30b4a064c83a8139005e0c6c35485e90ce61b24397835b063a4284773431b82163d3c0a78f9883c30c4c83b85b712b618d40dc865b09161de43d885d30c4215144bb418d862641dc32d81b909161dec3dd85e10b4a168c2f287770ede1d9c184818d0c6e13740c99075027200bc0f0908112b625c47cc843b01e20d6c7d5810a83c300bc26e80f51e9e1aa4339875b0d92100c2b3913f0815064e1848189022a043c4ad89711f324014201835b0949063632d81b909161dec3dd85e50bc21ddc3b787670efe11d40c6831b03c204ec0c9811506b10c6e0dc865b09161ddc23a81390636064c1acd17112e1063684089710bee3e640c6878a83c300bc2d1877b0ece1dfc184831501ea3d3c35485e90ce61d6c397837908061f2c2fb840b0f16013489f8d5306be19c2067c1b90cb612141848313197a21dc08a9075027201a401784310916) (ReplayFast.packedGroup 6 0xb0419888f3122216e413682cf1b763a24318c03120a90cc638d8f890316077c11281cb0392050c160856707b20f8419885e3083623fa2f1c2cf056236ec74480e10afa37b410b8e8a8663072c0e381290392050c160894512d224344778331059e0ac42dc8e851b760dd474445678e421e9c39186a503be07248b5859520310c4e0c081cb095a12e40e4880b12620c4c2b38143058223ec0a4815510da24a42f1821908b2156a2b3c181062624c432c81df0aca202c064825f05ee072c0e3856711b604a418a829b124a24d441d84790b6e04547a5456783020c4c498865903be159440580c904be0bdc45a82a1054620ec49a917b08ea11e44968925083624622a0c7a721250c4e40581b510760a8445a41818c62060445a425f8be217dc2fc8a388303097c0c0863103be072c0e381c90cba0fbc3ff88c1119a06ec90e84790aca1c8c38d8f890626050c34082c104f61504458431383be1ffc06482f70396071c31e85670329097e31888d2830318c446981cb0c62071c094863504be0c4c0c0865d07de0c1438d86819f12072c0e481430582077c17b87ff115e23344588fa50aca17e415887870d06099c740425f8396071c46983ef1a6a349c69f825f115d0c4e31888d30c6a072c0e381290c620fbc18981b120121c8c38d8f890c7b077c17b81cb0ffe22bc46680c90aca0654113826b04ca3a02189c6310c6a0fbc32e81cb038e04a40ef87ff115e233442f921d0aca0c4c38d8621212222c231ac8b50c63072c12946258e36077c17b85650cce1e1c31085bf102d188638d8f890e460bdc06481bb0d0617d613881948bd3197490e90090fed17967ad8ea68bc719640ef80a5017e1bf448e4569857215a415d45e18062484a2e9c53d0d910fbe1f7831305a6217a18ac1cb038e0c522e1c3db10e516960e581c703920b0c160864b2331165e29d82188b2b14ec05282188ad307f42cb4567821a09e22a0c5b1212113763d38f2b038e158c792858700d212ee27e81f6896f0bd40e581c703923a1c7398e4f056212ce159826b04da3d2a255c5b1050111360658ff48807100c40f443987c20f644b4441990fa0b3448644119016201c16687f6880f0794819840387aa204a1fcc1bb23010fbe45a88d3059e22c21f4c5f906ae403a1dac1c904320b2c1f4882312da24c444080cb037602bc07390150d3e18c432e874d132a0ed4226835713010fa60e4821905960f3c226801b102620a43fb880b0ac61514808401b803621d4442886d0a8a06ec3e7401b815e06bc1f4856301961d7400d893887d325bc8188922879f0b2c1f782e507f20f3c05781af07d225bc4b3876112450fe640988291036400c3fb43ef87de204c40d87f71016201c09c902b1fed0fbe1e780af035e0fa449189050cce2fda1f4c56301961d74073892920ba1a7a1e7c87510f221b42b180cb06ae06ec7f28ff687630b3c90e437987a20f7c40943598746478a192c2cf0bf240e20efc1df0396221c174825886070de4181431b839607241728fc283bf221c0e58259115a0c6c42d8325114e0b74447835903be0a8441741df83be0a5444541df912606c43e2871b0e1640ec81a85f902921c743d887230d7e1c7c38082d30cce1f8c116822f02260ec408281770c4a1f740448f910dda1bac2de800d03be09d21d8c89303621f141bcc7230d7e3f221acc1cb04ad0c960e5828304ad0c6e45688930626223c16788a70ff611840f288a0862b0a74676431383960724171815c86130f6c819414f82ca053a180c1cb03920b847e142c98e0208e683e902684531384264850683c3170c27d41938cba4004180418785a22eea0a9c1b3036206bc508414f8396072430882c8827306c40d7880a81d705bc07540cf8cce4582014c3df07a226aa012c1b71fc2212a001c029000600942118427128e203c0de8343080d00a6067894a8007000c067884108560092001c025084e000a00bc56506b1000e00183130272054c83b80171202203c44c8941030e06d40648479022a19fc34f814f128e00a407441378e6a437a00fc7070d9d005e44c801703ae04cc09b831302a641dc00181391202203c4a08479003e252a0c3c1550292250c22a8870803f03242b282270dee1dfc0ca848d02aa05244a38943089e21c200bc025003e005c09680830506203c44c81f709fa252c3968423128d054e203828511c1000e203828500062384067c4270049000e00188010006009418a8283062608e40d380cf1cde0f2c40a40cf804a0a0c20381930006108c012823719da075c11c81a1021a17148e082f105521ff4410856d019e3f2c3fc877705be3e2411482c080070c940c9840705060d6c001414f88460092001c8890762009417881b7062a000c189907703c215b44618115030e231c18d814b029e054c431830920ae1bdc3bf837886130aa4184877d06f346d44ff43098ada0c24795846111962f841eb8fa90eea1bac035806d00190c6e2b683150006231c0db82f10cfe1b0c3bb871b0dea46d490e822511960b2c0fc8fb311ae0c5c18d41878286068436181870dea0d660eb8226864b064c2038283062a000c189907703c206dc178835b1112230c45f811507620d640a181a30cfe0f143bb832486b300941ac81a7030e075c1bc43b18cce233a1bcc02506f21bdc3bf88cf091a232c21688b8864b))) (q (q (ReplayFast.packedGroup 6 0x1042037c18101c601bc46d86690286077c0e488f30612238c2ac8219014a200c1f0901680df038c0b88151039607240a18fc300de21a408c88fb039607240a18fc303be045c10d89110cd2072c0e481431f860c244818559043202941988806822f072c0e481431f86077c4888ff30612045c39189030316032406880cd0d7e09d208cc1cb0392050c7e181df0aca2442037c0e302e211d40a881df05ee072c0e3806f1c820ac408c8565043e24c47f98723032a044c1308e47119a0a8442841198396071c0378e4102a20acc15881df03fa038c0b8847505ee063c0ec822702321bdc37a819504de19020ecc0e302e2050c0ef80c903b214ec2ac891d07e2208a0ecc1c70286185472884cf03b215343cf86d7225e392a0ecc1c903b608620c7c1cb038e01bc720822d045e054415982b103be07ec0fe80e308ea0bdc0e486691fe6045c391871b0192034435f87870b7a063c10c8e5103b2076e1bf91e283b3133c071817102a2050c30a8f650fc209d43f3418f838e050c2ac82171bc600dc0c787e722b5063e1848822822f3fcc7c5822680df05440ef81fb03fa038c0b884750286185417b81cb043a086c0ed82ff062a19a47f9871b00de09e40a482b706fe15643f087871d1616ec2678f6480df3fcc39181cb03be07640b8847502860bdc0ca8113022e099474083590a76156410b8ded03e607c401b8e891b761324868806f0d9a063c3f3867086b3072c74584cf03920864052866903e2478c6dd837f00de225c198c3e120290c560e5817108ea07240a18fc310da0aec40589310cca0f8439d84b7123a15641ac821885ff077c10d821d08ea0bdc1588119096505c60df81b310d9046633486651261038e0c088ef02a2077c0e581c902863f0c48681fb10fa0bfc0a487ed03be0bdc496881f02a6261c54680c9211e1c8c00086bf0d4a06540b880e30226046408b802f00a10bfe0a181c9014a08642ac895d015e207a0c0c181103e0604496887d05fe25740e581c902863f0c486815103be071c05791e31bc608744c38a8d07be159a17fc1cb038e06c40e481431f8624340a485590432029440f83150e46487417f8663050633b44c543158d7e05da0c0c1cb0392050c7e1818104f20c54434815508ae21e218ac1cb0392050c7e181490296115c4844279839607240a18fc304f2240c0a4887284f3072c0e481431f860aec13c831387ba40ca15dc8fb029221b20c7c3dd0cd24054057818e84f309e40a487f684f3072c0e481431f86201a0c0c1df030203247dd880a84eb071c0e58e41028618540e4837f0ab2086472880a50a3e133c0b887df0a9a03cc01d879b0cf106060a181810ab23eec4368931123a199439d880a831f06fc0ef8881031e21ca0c0c1c9043202940c0827510da22040f287f684eb11d40e581c70252077c17b81b302ee19fc35e810d0e3a09e47f9829b124a045441d41818d761c6c6868180831f15941ed91fe83033fcc436415182a20604496887d03be207c4c38fa51f162a320c0c15103be07240c0880b10da24c406481af0cca3e941f086f71f121a943d180e70b2a424a0c0c1df039206fc0c087f7110203242b28fa507c21bdc7c486a50f46039c2ca916a8303050c0ef82cd02923fcc38d8f890e160aec31b85ff044a0324411881b0612115c4084151839607240a18fc303be243440389111f4a1bdc3bf848c829b432c868414383be072c0e481810506053449c89951052159433381bb060e159c00083e1129e263c20d8151122e0b0c16085a50be2050c31288f882a305340c08995105224e40ef85650cce0a0c0dd83070ace0f844c7894f083625f41ef89650896261400080c905ee05542ff8b9b04ea0a6c47c414d83020c4c0a681bb036e1fcc15087fe829b0c4c32e81810506072c0e48307029a17c431b85f70bf20b0c4848911100e159c1ef83e11206112c486414d862619740c08283060e07cc0f8814d05360a8415288af031e05443ff418f83be15944664151919a1c6c32e81df05ee159c00087870c4216e42df833112f10536189865d03020a0c183871b03be05340a8818f062a159413ac1df01920a0c183872305ee159c13a8001053a065441a88df022a107c474431587de23ca13ac1df01921c6c39182f70396071c2b3800107c21e1c0ca85b1021a0a0447a88df11de16dc20d88e8831f077c0e581c71046200c2b281290b4a0c5440b8807185a20920a8c3130cba06041418307029a1c7c3918151031e1fcc3ff82a3059220920c7c3070e36077c17b818f0ace00043108786831f077c06483070e460bdc4288113032a11d423c898712ea106c4a4415183be0bdc31f85651046214406481130329053638f8701062606040f8828303be072c0e4818902860b040c786390aca24443f782cf029a05441f788f304ea08742f08db687df0a54466418f839607240a182c1031e062c38d8f89062619740c081f303e2077c17b8227044a1e1c27386350bc616fc2db83ef0d020ac46dd8beb226218f2340c8d9062a244a1f7c2cf07de0a5446c463d806207322f1c71b1f12062c0ef8225039607240a182c1102e241c4ba85e30acd18d638d8f890316077c112808d044e072c0e48143058218d43ef8807059e053415885e11b7518d60e581c702521c6c7c4818b03be089c17b865d031e1e1c27381c90286) (ReplayFast.packedGroup 6 0x3d943cb85fb23ce0b1421e425f837a19947d2904f0ded060606a83e90272248c5e3801b03be19942b2825f0dee1eac7d290930b0e130c0c0838b1a45097e0de873881ab03544054181a17e1cd479b413987d2006c03782cb0272101c405413987d2006c0ef8565037a035478d892303be032409c85bd0aca3f443bb8f89044e012c38581bd0cca1dfc0b3854308ea01bc16582f717a60c3412f878b095a05242b441399246077c0648565037a31e409c86f7044e3e9429e85430cca11d415d87530d4e03a4073804b0fca060215dc1df019215940de8c7902721bdc1138fa50a7a150c3328475178e347c18780570576060469142bb83be09c606485bc83031c4403782cb03be0bdc016832f215a17e434a878b23ce15a209cc1bd0efe40fa071c1bd0cca3fb206ac3e9003601bc16584068037077c1f4856500de0b2c17b80d502720324071801b12d21fb4496898f08f6199c90f908f037648742a2853d0e461c6c35287511f121dd45e38d1f1f4a089c284802d0096022c20180b70302065200dc0e303be04e406483e901aa159403782cb05ee118443a886d003611ec333921f211e06ec90e88730e461c6c35287511f121dd45e38d1f1f4a089c284802d0806112c197819502aa21e2117c1df0aca01bc16588d3116a22ec2a2921e8303479c34a40e381aa01bc0c080e305d621d20c0c33100dd038e0ef813901920fa406a856500de0b2c21c886d0cce487c847921d0e461d445e3838b01c504e606a87f700de0b9c3ff40d583be0fa42b2831b0302204c40f880708be20a432c814903be035423d806f0596072c0e3813910160c14391871b20a63e24848810d044e16c41388281100506060ef80c907d2159403782cb038e060430a82e9045e303c333921f211e487427e84c3015e02ac391871b0d4a3e243ba8fa5044e01a402583ff09c207dc3cb879d0f3209be36c86910cee078c12e8507214a01ca117c06f042608540c08167004e00740118015125a118c1da868483030fa418d816700de0bb411788fb1272248c15d847b0cb217e40d781df0192159417b83cf10760a8426e81810e1e1b0c320826f20690f3e23d81df0192159417b83cf11b6076408989350d860a8c26e43cf88f6077c06482f70396071c0948295124a137408a86c2845f01bc0b382ed07d20b2c0ef801b019215940e38c0f0cce487c847921d09fa130c05380ab0e461c6c3528f890e161dd47d2822700d2012c28f84e103ee0a8c14a82a1079e113c3f4890511ce40d4116822f1ec1113e0ef80c90aca199c03782cb243a1c6c7c482270e461a943ba804b1f4a1d4484780ab014e487c0d7847b178e347c187844f029205141f590aa889f077c064806f0596487438d8f89044e1c8c17b8195080620e422788348807044c08a84f4879f06bc0ef80c9122e25bc3f88f65132e23e442b814908f617f40ec431b82ce0fa4037814f08060c6c1e7898f08ba2592201c06f08060b743ff44038c2a059c03782dd080622f2256c06f124623ec18d82dd0805113e310909088730bac03743e987d2261c03782cb206624c21f4c3e912da117c4ca888103be15b423d88cd087226040a789110bf205244988823110206bc0ef856d08f601bc16582f70396071c32e85e90e461c6c8298787021a16c4310828111e510e64118881035e077c064806f05960bdc25684b9029617dc498865d0bd20c5c38d810d0f0e16c4310841d11e5100e0ef856d08f6217c0d788d300de0b2c17b82ed116a0aa40a7865d20122314391871b0e3a17dc81b87190ea23e243c387b10c46132c3db8e1720ae13942c684f687d301bc175845d05c6208c4b689611222265449882790e461c6422783e91301018e21c840280c3018c030416582ca184416e91a88c0b07047db817e8bc71e0c3928f7c81b3036401545c3832204ea170c2e109ce44d22e0c14b1f321dc47ac443f829606cc21f45bd87c206f47ba45a5a1fa0caa2cac6050c5915c62fb87870eee3c8a285c64f0c8e17ba284c0e901ce0134016808b00e6459405b44f5a2d2203224cc50b09321422278c4f109e9159e7a2811a8007000c39e44e7800647ba177c00305dd025e0018096881f000c20741078006041a25fc00320c912de00185c0883f000c814441d80062cca20cc0030ae110460018d7e87e3000c70d43ef80063ca21d8c0031e4d00ae001802a86b3000c25f4343873a41120c0c1cb038e060446d433185d621f214bc1cb038e0a5c7e04315836e482217fc6590df90ace0dd830684f319741d842758cba2c2a0f4c5651a85019603281e8846706fc1a14127897a049a10fc1bf08390496092823283b719a490241d985ea45ea0e4c0372165049e2e48126831f0bd4381415982b247120b8c0d921890546331862e82873a640088dee80df050c236806e823345d408bc2c90ef5038e231887280df050c22f8117126224b403781cb0392050c7e18151022e01bc0e581c902863f0c49681711262077c08c80e3043104660ef85650a763c6a08bc06f039607240a18fc3083205c43348117043214ec2ac818f023222020c7c1df059a24446838902822f072c0e481431f8601bc20c81df014a063c1668116831f01bc0e581c902863f0c0ef88810832038e05280e283033f0441d415187c2104208cc1df0aca14ec2ac85c31fa5045e48880e39a46)) (q (ReplayFast.packedGroup 6 0x6c41668302816303c40b4810a807b15f47b14033a13e00f4019834f22f101560b780b0807b00f408683a71a0204a43a18d5f06fe00cc19e8d5100aa35641d6820f1b3634cc09b86cc825307d4019410d807a00cc19e8d511abe01546ac83ad021a085c680410d890611f41c283c3194500f6019833d1aa2357c02a8d59075a0c7c6bd810d1aea132c09481f5090600f43a14129870614741d6803306a21d0c3e386c50b4a1d14002836480ab357c019833d063e35ec086916d22b245bc6998d751a02147c02a83510e861f1c1b187970a91015612f8d5e807b15f464240338066427c67140338066427c6898d7b026a427c2699087074a01342ba401b8b22006a019d09f1a2600f4018803308fe120c02a83431a023564187808b1af6359426980f502fa1d0c094814c82fb120c23f83431ab20c3c1258d51009a300202ac0551a0235d47ee86d50d361abc26780311aca0c4407a817d1ab230048a2806b021105f68b6839b1a663e746af405588fa11fc6808d751af63e546b28fdd021a03d436986ad0f420eca01ecce3006633546c68ce50fa233a48ac8cf4806700f40198ceb19de33dc2c88ce300360e8c23e847f0c2a11c40be8cdb0c3e0c8c67a403d806600f484f8d5e807b00cc1bc833b0e8604a43e3803d00aa1324868835f0d9a1b5436b875b061e35ec6b2810d01ea1014363836100190cee84f833b1abd0de68b78d5906be361219dc34d22f100ce19d916f19d23564019838d042e362a019d16f1ab2135401985a086770cec3a1837907023d6a1bcc4c90f8e11f42418ce306f243443678677210a14146ba83e107b20f7c1d38ca0867707cc19d437999c604a43eb435f88fa120c34e8f5a86bb1b3c33b91048677427c6a243318b220d8a18fc30b061a354218dc57d03490bb60189214858b00e418e42bb8d621d1a01ec2bb007a00cc66b42bb9a2600bc67142b98096060212fc47d0906286a125c48109060d2419d422f89a6473a116c1cf0da61b443d0879b03fb16b42518f6681c7038c59141fb898e0c7a0efc04900a1071e01d905482eb05544f8414f850a305209cc651175904a6025804d0a4d04362c88d6481c747545874027a2aa29241678a4a803b04d43e0401b89aa148a00ac24f049609448ab400180de000400a882905d21ffa00ac00100de006c17382dd05d2005448b8885132a05240dd81df019201bc16582f70396071c2b286671ff2097c391871b12ca3e2438586831f4a00744c284771ef617fc0ca84b30f0e043425588f8803b01bc165844b03ca263a00dc00103be032403782cb11a60bac17288b510be22c40dd88cd0aca199c7fc825f0e461c6c39288bb1f121a0c00d84571189006e2ff801c802b01bc1748938800301bc16581df039600043ef87ff1046196440582e705ba1fdc2f4880703621c7c391871b0e3a17e40a487010d7e1c2c3d88759057207ec0fe8c870a8a150c7d68bf702ea00d412b90ed05460a8414a8695104a1fcc40189df20f10006000837f00360eac03782cb002a0b9c16e80271262220448881bb01c611444c040e38cba0c1438e87b10e461c642fc8d4d0f6e40e43ee8f551e6604a2013c06f0036000400a82dd05ce0dfc1d582cb03be009c43488fb1ff24084391871b121a1c647c4844b1f4a24243e487b6804f19640ef856500de006c000801505ce0dfc06483ab05960bdc0e581c70bf2009c07181bb1fee1c8c38d87251f121a0c09c887908ee05540ca8787057604342d8828110c904e60ef80c90376159403782cb1fee1c6c7c4868302721fac385903502923e940fe81fb0e3a1ec439186bf0bf219646858d031f5a1f7405589df0d9a073209cc14900de0b2c7fb871d0f621c6c38587230e3217e432c81df0aca0bdc23b83170f6e1e1c3ee8053061e15a2071c65900de0b2c4368929035e11dc07186bf0e3228dc3db80ab02521d1c36b81cc8253437c89b868681c717e432c81df0aca0bdc37b87110f161a0c81a85b104da236c14a91bc804f1144000402387c2038a00ac37f03be03241d5806f0596233445a85650cb206ec7fb87230e361c9438c8f891f4a1a0c00a82e3116217e400e8459118900760ef82f70396071c23b81550f0e065415d85b1021a0a0445740158c2a01bc176885f0552053c3e487b7118900060ef80c900de0b2c0e58027003a008c0e38015045e22ec3f3896105ce0b742b2865910e61a1448181af1ff217e40a4875903f61c8c38d87250d4a3e243858683206a04e423c800112b21dd42f08129045a238a09cc5f903be0bdc0e581c72122065415d8138845f01bc11783df119a0b9c16e888112622444057865d17ed08be30a831b045e0b1218dc06f0596077c46682e7110224c4057865d202d0b160ef856500de0b2c8238545243e21b2117c06f05ce08ba15dc5f50f1d09be32c854506ed097e333806f0596077c1ef80af202d064e34a90ac8303434401886cd0daa09bc36740d5861a1692031c5f70325006e06a8063003625b41eb83d3130e11744b041398b6246ec47140d59046018e00d806306f2035422e881081ab0f6422e8954803701bc16583e9003603540c08407027106060de86650e9a2e9a09cc3e902720354491801b037a077c2b28bc71a3e06048c18f1b03be097c1ae835f061e032424685bd1a46345c3bb802d009a130c26f876f0a9a) (ReplayFast.packedGroup 6 0x3b2401b90ad0d2e1ea240bcf45101920561b084e68fcb05bc3f247e781ea336237fc6ff13860f64596474f8e9e14de3f385369027316c9008b248c5f11c48ab862e902302a4539828b175d0de61bc8604901f441428284e11b690f3e1e78c9687070e341c18eca90172bf41438b208bbf19842ef480786f2201a0e1c1c324310fc61f8862c9013302c625828718fd201e1738604900b13948064379817a02e41d88fb4813302641bc480381522e5c1438baa803b1774262801c90030a245f843bd877a04a20a7c14f18b517ae6018a1118ce03842f547ff9d9a3b641c38ee08f87147c3e147fd9756473405447c98f9228422b3c5671a091fee8f289e08ff3291c57d8a4b05122c5a3fbca4d161e2c741b98b208bf7026c1bd41a7834e17ea3fac0a9176a0a2c53a47f38c9613ea3f8c1af135d1fbe7ad8eb483431f4c55e4067a3be0b0c11e82c7005606840d180668f5f2a4455c8a811552293a103c20723e517665718b57059a2d8a2d0c5d91d76483475a4027804e168455282cd15290a4e58687ae803f0a4c00f81d48fdb2afc3f5c9a907b22ada3f4cf5b1d7116be2be84988b5313dc127449d8b5e12742d447e787be0f6c4f647e588061c5c16a44a9863e093c25491f48fc7460418390b119951f865d182cf17d11ebe3d78c2f05a231da3efcc8118960b4c58d47db988231841668b2a8fa30b3c62147cf98f602cc62547cd87be32da3e5c2dd23391f2651e82cf14091e663cc8a9e834b132427081a48f8f2c0c12383e11375194632887c7147a0f6465d47c787aa0f8451a47c5975a2bc41698bd48f673d6c3d943859d963b341c28dfa8f6739c40e48dfa8f5f2c3458b479f847609623cec33306da0d623ccc9a507ae2a6a3c9c3db1605093612691b3060519465208ccd07ae32fa27bc0ff0ca113d627a84f707160e4c71843638b260d8a297cbc30fa62eaa26ec37b0a5e1372387c70f144a28ac1eb8ca28ec32f645eb89e707aa27b239ecefb0e7a3c3a3afc28b01511d764d48abf07c22af23acc2fb0b8a0d7a3a7cbd113ca0f845e74747894e43da3a2c55509011cbe01f872e8e8719ac240452785f6149a39ec3891c311a5634a8de70712398239cc65f15390afe15f90ff049d1cbe01b803b1bb51c3e5148ca107b232aa201c16f08051c1e5808a5116621aa4571470385a6309a37fcb2f138a0f5c59846fd8c9a0f22376cb2718ba32ac3b98cb28dd7139420f46e7964e32cc1698c5c8d9712d4421403d898600f218bc1b1062d1aa60db86a8820f01bc08340b1806a02c2305c4cf07fd0176331805c847f182c11f456f83663c8a007c56f001d1b161ec8bc68d8301fc03c86bb800200aa0a6c1d702991ade0d78d0286cf0f641b346b1861e300218bc477062d1ab617a8ac88d531594542468985ea1a2234ec65f0f2503ae01d80ea823b0bd408e46959cae39541c28de4838f13840e3447f86fe11fa2ecc695071a176234acec307023b12343c5930dd91a165f48bb505a62bca340c3951892123a33cd09f1d69107e7b9841e8ce3327c55a828b18a9194e1458287151512b654384ac829f053c55e4651820204a2317c62f160508fe11f82c28c8732b461f910d18bd18be8eb862e8c7f2ed46958ba2858308f4160410d963a325c6278c330cc6043231ecf3b02f9061e0c38b9c8c730b3461c41b983722a6231ac6351b460e1c6d3463587260e246ea462f98522c441688c608c4b2bbc5d582d31791111e22384708c43196c6a7848e8c2306c4183460d9eb63712258d0b503a90536694814c868312bc1a04445861e2ea20b1c4b102c61114015815f0dcd17ee0d080a307dd058e0b181610c25006e6fd8e05003638022fac25920de093a18ac65b1f0900be0898314803b00bc00e45ef809a012c72645e9979e02cc5d645e39bfa0e2c79045a598f640cc62545a1804e29522cfc59f156629fc1438a9682fb05f412c459fa2020a141458c108aeb2a7c637840b18cd0ece86e83b3107e2a621d9c3b321b115b61b685388ad30a1c5a5454f8c16183c177454b9d6a177477f4549827e4392095c5dd1cf5006600c812a8a870dbc1e3453380660d02294c42708520a9a293c4e5026d0a6614c85ee8a47427c705445788ae31da256cc03095a31ba284c1b9134913ce78b85dd1e290ece1d984f289ef474c71d44f59bb637841c38ddc89e70a245fd44f19fb62fe2272c5cb0b920d62263ca25098d13762998136898f0f7451844b98cbe198464a412b804204aa256c289153d12ae5a8828514cd120e7e7810a890312dc2f7447f8a9637e223ec44f0c9614aa23dc30d061e3b5a22bcc0905122a92227c66b0c5910f632586430bdd04fe09e813f025110e65af8a5f05162dba203c4bf0251097e17c823d04be00aa202c9f714420a1c5044403806a1abc34d8f8e87fb03fc095418398462a240c143e998ca0a1460d43cf989e0a1c60643c38b2213da1dcc16102be00aa1dac4d707f90ece142828b18310eb60cd902c86e7178c8ba400f86e6183400783ca874f0ee47e643a589a23f5a1bcc09d0251018626781ce806700cc0304361806613c21afc0330a510cf60198c46867700cc5cc43238066153a18fc033108d0c0e0198d2e84bf00cc8e1424b806648b20d4c0331e5d05f6019859e80b700cc02d414d806613ca09bc0330ca504a601981a8821b))))) (q (q (q (ReplayFast.packedGroup 6 0xaa43f2401b850614dc00d40a3947a0f7c666405987ba0f6c0598a1280370a0c10b8215041e07c4005800f08520a9c17d81eb03e614ec1a9805908aa19bc1f780a90bd242c4051852d003634642a3817f004206ac0c0815d176a2edc59d89e106061a8c24740a38e7a1a5426484e1213e0ae46e6405988e2455c31f400f8742002c33781f303d60f340f8820f042a085c29d82830e8e1b2c1f9814d052a0a8420a83450b9e010c6ce82590456003c0b38455023a33040d581970332066c0ce817106be156c26080a306aa0eec09b85f10342090c0ac805903131f8c411871f0e461c7439087010e321d2c3d887a7087640141ca8d1b0b22062479a827313f6307c1378b4c8487076c84f868083430b143e987e303423054656815585921c7a051c06f01460f2c015855d01da08f440f87cf002a1f2407f8c6f18da42c40aa40ff9fc61f4200ac1db0fa6121c8bb877b180a31cc1648aa0801f08ac1f986cb079a14ec1418471038a455c00a800f01fe040412184f10779090e18f84470c9a0f2c061864309122c0c3e98a16829b0fcc005866f03e607ac1e681f1041e085410b853b050610a41a2852905f60cec22a814d0a5a0eec68c854702fe00840d585e902ba0c0c0c08bb7167622dc4f08bb50d46463a02ccc6f18ce2d8c63690b10b6e0bdc02c415d82ba06045db8b3b13c22e745d9906317690536021806f05060d0c13b8171020e12fc0d5819b01460f2c015814d0aba090c3f0818122ee2eda1a1c28302ba05343f087d3177220c48bb433b8a760a0c2389157073d0c7e56782c50dda0c7c3e9856516ed0c7e56782c5107e1bb20acc81f17161594666411d82b217d206cd1970cb61994667406781ae0362005c00b0846019c0058283054604720bed099093904762ac841880cf109c005401b877e0d0a005c45f0ab20a0c005832700160cec150829503d6006c2ac81f1041e085410b828308da189c3148043021a01bc17c823f102a019a086c7f71056148c0b7810c80170cec150829503e6006c0f8821500de083c10b828306a60474229846d0c4e18a40e28d9d04b205f423d86290c4e1564273838506860efc1e0831f00160e3c79d44e7902630f405983e1141505f66ce861502f904760f9801b03e20d4c20a833b05420a5410a806f041e085c141845308da189c3148d9d023a11ee17c823f1029047656786290c4e0854415855900de14ec23d811d070a139c1998342867707cc0f5801b0aa215642aa81f1041e0854141833b08330c9c297433b8c52189c236806f0a760a0c21483530a520bec2728527067610648d6863f8a6e1836306882a8c7b3c7c63e460d959e18fa2f7c2451f8513de141883a89c706f465a447b858a1f4c409431f89ee0c7a00dc5590aaa083c10a801b08f6455c7e19083034605842a3845f00de0fdc1f98429068a0a9c1e58245083111ee00d81f3079a15640f882150a760a0c22f846d03d60fdc2148345073f2b3c31f814da13e0532162cc5d16c224ac62d417594222d8c6338c2b153e31ac17b80c9022a05d2110c0a903022ed453686b3176106060598be510422d020a6ce4b1da2371441784e10bde060200dc01b03e20854037820f042e0be411f860709ce010c314814d1035006e22f855907ee006c10a879f042e07c46ce862908da114c1e685590c2a14ec1418429082a04740bed09f1daa0e7c767411d84b208ac08e817d08f630f48bb881282fb15740be863d1a52002c02784e30442447c162447b88f61c1c58a9177162511ee23d80c90c1a2d8c9038b648c1b02cc1668b5688f7210c41392071425006e248855907ee085403784e704b208ac10b81f11b3a18a4313814d08da114c0f983cd0ab2155430a820f0a760a0c2148345082a0a541f9824f0756106407680210a8e0f2c061811d003611ec321860d0bde1a5c3d780a724211ebe5158a0b2026274a321d09f09123b446e291891d910476567811d0912190c61e88130f5e08cc08c8bfa89132b3c42387d309121dec3be87011e5623740578b1715f6409c5254847959e211c07380af0e0e2c4a423c6a11e561c0439087e3180631bc8138a9e823b210c3e989f5142a2834507811d1379210e50888271385210632384fa907f34b47f1483b97862f144f1823317550ef668c83bc907328046a38c3283b32f140ec883793c60f845e145378a6e17a231fc63f238e1f4c4188f1a906b34747024833905a32022b9cbc513c60f7c5de433b8c4e0cec1b085728bc302242f044ed89da0cea3f3d09f1bf51f3e84f8ce71c591ece41587b30c1913c684f800a870b185410a806f042e427c41781d500160e1436983610f42139c2c585ad1c723c143f38e10864f1f3c7f380b3064d043608680b3152e3f9c27843ef86160c4477c41d994de2cf45e28bab0d522e5a0aacc6b18562a7c6018c6f16c611dc0aa85ff03b10a061f782809063159459d482f89aa134c2648f0883b303242b281d8905b288c1ef8c9c903b31545b88c9d18261aa455a47b3a13e20743d9482ba13e3b3240fc81f18e23c6c63a481f8fa6207a414cf5b1da91c1e0598706904f02cc1668a04904b46dc20546398c7231523f0c7e11769208e60e8cc915961aa45c148218aca3f8a40fcfe3199920760708dfa90370d8403340e5815e0392162c4d5058920661d083f68d2f3d6c7688dfb1ce2) (q (ReplayFast.packedGroup 6 0x28a215cc38d1b4d0a6631687f307e10a4e39b86aa84ff39f40448e0e84f737446e5838b1b4109ce0de850884bf11a402c42458c560912126cd2d1495090e5418a9a81470854051422d8c8a2102110c2430151081e348800700e5028e21380a283971544314874480ef01dc1f4414d8c3e053204ec09d057d00f61c8803c81b3121406c41a78c1e081a0d0c2f30965065e32b91be82c311dc2b8415d8b8a0a620adc1cb04bd0536265822c824f0c04170411d80de103a017c285005d028e2148002802b0f9c00a819680ef0a2c529402189562d9a00ac33500cd000e005825b0005003e25689a107c2060a001c4210016091402c855906fe000410782170cde005403f8351069607b40018a6b0bca19e40ae8761001e0682001c5570aa60bec37584e5014609fc13d80211e8e000c0d3824d09f619348994015842e010c02c85590cde002c05482450aae154c1bf853b00020054287834903de000c2358acf014629ac08e85e500ee05c43fd80e102de36ba051c2fb0dd6139405180211e8e093413d4015842e083c2ac837f04420d4c0fb8273002a000c093836f0b12056c0b0801b029a009c2ee85e4848b0e8402c4181936647aa0acc1d703ed01de84f8df280b3002c12d800b02b201dc02c407d848a02a202cc15908c202a415c853b00b2135c3a7807d232e19e41a781f703ae047410f8b3b176e1bbc4f0411d83022cec08e8bb480b3056415c8217001e016203ec74f01521fd48f4823f037a160c66f85dd0c6e15943108b4680b31d3c05491f5217214ec14980590cf21fd48f4823f09c6204203bc001042e07041bc8fbd20e201f403b802a858b1fd48f483dd02710ae62368158854f427c77f4293a3ea42e402c83c684df06f48d2415988420a4c29d80a90e9e42c40ac8429159e09bc24787d30efa2cec2a08bb68527002c12d42818a963bea13bc12309ca1072137c13904de47a2139c50f03ce07da137c0a9047e197c1218a9d048b2cec1458a5684872bb41458a44847f2edc1458a7684430d4c86381f683b7285c4dd8a07059a271a0ecd047167506ae0578b18805300a43f541a3906e2f120d0c39d07890676248881883371b8c36c87bd1cea046c71f406780ce0f220a6c14d1051065e01580670a85025e03380970789062657f8b11149e2c9c3548adc830f03845f340a3848a028a0bfc4e5048a46647a041758c6e3c6a0b8caf313720f8457a416b8c7a3c741ef83db1439058e32f858482b302a45a08af317ca2f3c39c89ec829b20d476a411d92562eda05cc0b9017a00aa07fcb9f17560b3457740d78e1e131c0ba40a3a25a0a0202cc75707e5003e0d1819b02fd002e0f9800f08c2003c22e800b0146003c21087df0e8e0854312820f01c608fc8ab82f90552043402c84250826108c10b853b0f96173c0f58493092a0d7c2ad84c1023a035c0a680fe81af0be468c8547208a47cc29980d70df90476419881c81c7038c31c811d0e0505361ef8a0905a626fa08ec2a905a2038a086cc51193a0b4c58f40a380b207c41078215042e07ac41581710f650166248800e804f427c768400f801e109c152829d054614ec0ec401b9276061c5754015882a3f32007c00b03e2085410782170506003c00a8027003611ac1508acf06fe14ec3d991f703b6016405180b309162d7c628891b0d462822051d1f7048e1f1c8f04059959e028a013c02700b2006c00586cb002a003c1078215042e14ec141810d064e04740d580a3829a2d7c62880a3189d05363e98c9510422db2086cacf08e2455c086883910660c947f34059852a006a013c2a10037003c27b401587420fdc007c215003607c400782590456085c021801508d6154c1bf84150852002c037820f0a760a0c3378acf03e60a541a987b3038a0c8402c8027029a0be411f800306660cdc1b0865114660ff40b190b10252030c0ac86ff05a605ac601818f18cd056624580b30ef61e643b382c908162ffa0a6c24716060f840598a16804f2b3c0378027047e000c1998651146642c40a686ff05a6284463683d918c5053624580b30ef61e6416486b317fd009e3e38293004e2c0c35980b318d10166291805902de1c1c56c8b151626028e2b2917680b3427c719401580360a540f5800f03e2002c0f9835306421b2c20a8429041e085410b82831b3a005437890b102b201640518171029a04740d581890e3e0c1c54f8b6318da28442f582fe831306241ef8acd0592307a0c4c9af059227ea0bac7cd145e0f44518414d88e2455c0a641718fce0e3c7168e4b1d9e39c46e280f5062217820acd0b100860d4c38787b3066a18bc08381ab02b2316c55e8c1502aa0c1a0acc0b31366282a00ac25904561d1c36585cf0cde14ec4158171032e059c22a811d198206ac0ce835f0ab6130400a82a9197217c407f835502ea05640c48c030aea31bc5b18c6d05ea16e43b590b1033315943c5417583b61f4c34082d5063a1cc438b40ff8e7a1a54270909f1dfe3bbc73c83c31df1005633787470d96173c1af855b098214ec254861301da04dc2ae881f002a339c07f8174832f11c48ab8293048e009c581920702321f4c2b28b4882e30c7c08e81ab034105363c98246803707c40078429082a002c1078215042e14ec141801b06fe11ac0a687b302bb1fec34283e101662eda0a6cacf1056183429181810442) (ReplayFast.packedGroup 6 0x1de03b8243158d09362708330835b06b48c3824c805701d403d802a88eb199c308443b87163d52047c2ab011e0f221f6ce0b02de3b320fec61f099607f2113c565044d0e1e174821885c31e843ea42d585aa0e1c78482d5070e38d417085911e010b863c086d30f421f541098ed0840f00ec3c081d3040e1b5216ad09f1de50a5e6908f4884ef0a5c13b42c18ab20fb20afc15f058109ce16a848504e504060d982e0813b040404e4377891a1ddc7c48fa51a461df43d3866506ee418c8558f310a7e15941ed858709861a0c27086e50db603242de913b05ee11d43bf878b0b761d348258a790ede10ec188878484df06fc13741a1856206820bfc6150f8d025e25e817e8083010404b41618cb60582249c8171a0912261c58cb0890f0a8c17483f088fb062c39d447385ea195c2dc8640832306447ec44098cbe196464f41ad835a06bc0d889a487db028c5de800b1c1103c6078912101610f8e55789a707c22ac21d8c4b9192e19a462943a7989e0f846284375842a096a1b0c4c90afa0e4437084ea86371324018804b1a4a3de436783df09f10bbe84f8e3885db135c8e4851509da1d1a161ce971e12430c71a42bd8cb2199c16b42318bfa08c446841e783ce201215ac1c100020b8c5c98fbd017a0ec211dceab1dbe1774771418986c238da04cc0190131045e1d38189022e08ec1668a9905420e9c12ac2cb04b508ee618811708522a4208bc11703120b3412a411784760e9c14a811684ab08ec1418c2914060dd44098233187908ee12a823b0146312a12ac2cb056a1f6c0c483a704aa08ac11d8c291416052461e82c316c20bbc17682bc858730a415a87db0bfe0b0a177c0a51a460bba11dc189059a08ea177c45f18b508ee15a87db047630fc614828b140630f41fc87230efe123422f8c3a84770ad43ed82cb07e20c6c0c482cd07da2d520c4c9c1056a1f6c5888c3d05960e9c0c483e308be2c920c4c2a308120fc4151825500de14ec2aa85510e8613f4177823b1f5e06242178b2488130f8458d842d16490fc61f8847c87db06dc15a87db074e0b2c037853b0aaa154461e87430aca13f42c0828517ea476c17743e3987e2c6c1f18429149d0f8e145823313810e9e5d68af1059a2e8208bc2b50fb6117c5fa831b187e2c440d68bad0596204c08b920e86370ad43ed82cb00de0dd4409831b089e30f429d85550aa212dc1d384fd0b06282a1d3c00b0a550dd615a845f0fb50c6e15a87db0c02180c5d682cb00de0a8c177843c86330294176c1f904310b0e2298c58856b0ad45838b10856b0b4c239423f89a63e7a11ac2b50469006e89c9105227e428c1f690f28023004401d8e288023004472282c31d461384264801b1d4208fc18d8ea4847f08fc1618ea30992006c7508f790daa1cc41f142c39c5200ec0088e4503e607d47418dc1026a019686d82ec803701947528e9b007e133c817801a847f085c6f8406581463a6c00d86d50e620c641bf90ea803744bc74d4011802207b46e04011803607bc7518d3d1a7608fc0088e9d00ca401c05183a71d49004686886cd0ce600c4264830d09be01348c48375058644fc85180df01b6197c2b185b7022a10243d5878b244e146c00886c90be63ffa204c76b032a450c204423f83d6006c0f78ea31be2085c752857d1d420834733851f21a21b3433980311a7a34ec741823f1d3a0c340269189058644fc8f381b5019604cc5f7423f80ca0d14803401b803607bc75181eb1d0607b46e090d10daa1b3c3988677091237c424c821304aa08fa1aec4c906ba4342161c4c9009a0ef200dc12d03de3a8c0f581ed1b8200c486886d50d2243cc74e90c700ca401c0918feb0146192c75283a71be2084c1068e8d04aa44d41618fb500350e9e0328fcd0756121c07083a71d41121e0f78ea321a21b543989189090e3a72244c1ef1d46132424391051d39121e0f78ea309920194803834507c63a82241c5c50a5511ee34d8f68874f0e9c74f8e9b0e8213321f1c3e31d350ffe0448f310d321e6c85580b705a20ffa04fc09f0a9111e684a873e888f17e41688ad0886f1ba438a82d8883b438489f43f180de19ac286851107e106060c08c5a843f087c1834419899e12c21f4c56307d105de0c580dd02ed0cc6188833086af0d5c362440f86aa0ea20aec54f02b906463be81911fd1055e2c980f3090504ee0db85b70516449207dc28b0cbe16dc2b280c9036a0bdc08a8479166e412438f87230e361ad43b381950f0e04ec840808d086e03ec15b806b00da055a1fec6590a8a489a1f4c0cb036a0f441458b3707cf3f8c39186a50ea2452c07343cb9cae125c72d43c98a3e080a1e3ccf120110f1662281e8837306e462d81b7157906e60df81b88787134c26a8ebc87833c4482c43bd80621d921ddc2f505e22fe21d0ce4b086a37121cfcb2118a632446a68c9e870b314458f8c8f1a9a32721b7d1271dd10d860b78e0e86bf0c340269194868713840f143379b3e00446df4299866e0a6219dcbc9178a15145de43378c8e193431643358c0e19b4316427b8c6a09ea199c607089d0c9e64f8c55050e304a192c4d51f290c7e2be8ed286072c7c58e83db16350c062f18e0285ff2edc3e98be485f71f4c62a42f983aa45448fc4273843e09ca16ac21f05aa06d450842e1835a1fc216ac21f04e62a7a15fca0b0166))) (q (ReplayFast.packedGroup 6 0x20948914323864640621a3c3e10cce03241918126865b03240d7900905a60ca639183290d4a2d1218ccf890632089216fcc5305a62c8216ac3911c0d08d6319912f211238d207cc0f9046901de4d0818307b201da15dc1490bf213da15cc1f51e320bbc91886d50e62417c785424984b6092214fcc9b0516314211bcda1057236920aec2df046e46ac324815c8537338407242998ffe0e0c76d83811da50a5e80487710f6d079e34187ad044906e632d847d2049066e0cd84610102313a0cdc001031e0a84403418f88c22ed20bbc5650dea1e9c7d2829f22d50506105825a827f2edc1678ba482730a8414b412787c224da090c3d107cd03c609081408183199c287403f807e0d8204ac29b03cd021e04380f080df01bc14c4093835e05da047d1c10b9617240934063814a103c3db40298126023c5618a9900c60b3c5488a61059600a40dc8abd157e21148c886a31351024e014875c80c72a640148abd157e07944d44029954e10b4553841b1572023c5618461008e2a64804871b1f1226a40148283157e19645608139076616dc53085650d0613540eb8a9105ba1d8a014c461008e00a42e889a90892023c5618a9920121c743d887230d7e0b4c55f86591576144403185f71a9a33ec3ee80ab0f8100a65608aa708c2011c014841b157226a40478ac31532402439187190d7e0b4c2038449157614446a6814b200a40dc67d83fb015644dc15d810880530eac54c808f15862afc42289a90052032c2b1865905e240242269163240612f4391871b0a0213fc29e80ab0ea20edc879868b0d1a1b2406085b308ed02462308046811f117c55e8a7105d226a42368a99157e21140f2811720822982042c3e1182d01866bc81f5042e01847b7809503e247ec7608ec71d7239b416a912f008e1b3436886e30f36084c7ae8eac80c33dbc0488093027e07b42088f6f21ca028c20f8347012a02140f88213035a120c75489fd213e3acc75d8e491d62138402b80610d9a1b8c33986d90336023c7d4832d101a086c156818e89073d6c2f28e691d763cfc08b82a904061b8c3668632883f07c42d087ee88233dbc049809503e20f3410982170b423d6c2f28ebb022e15f484186e68803032400bc72d091a13f400b8776865303240dd8667243a0f1438d84fd002f3e2400b81f68647159434f86a51f121eac113858703ae12ea17fcbb70ebe29da14fc1f90b2d09de4d080210766060c3fc8cff0959092e1bf8400825300fc01b8e0a8033346425885fb003204a211dc5c5083d07be84f8dd0838719741948cf88353096c0d1412b86fe42b2091c5dd21a5025e2ee809e80b304ac73f40038352000c315825b2135000e70480590c56025c00187fd0351025e02c846d08d218ac03786290c4e14ec241824b0eb2104417f84d703de157404b91db035a03fc2b98bab23fe2f1202cc059090607bc14f40598aaa01642a8827680b311a42aa820f00b2079c315806f0c52189c2a8811d100a17bc0f682ed02463ed40e1819d02d602a407f823a80b311a4315805905ff144c2414245a0da326a0e5c9fb14220a144d741a98ab2028c17f81a90c5601bc0e5824485ff117c0b5867884bf09bc0a98b12835306a417f862b04bd0bfe28981a988da117c23486290c4e06a426b85150a760c8c215855d23fa2b3c17f45278b6617cc2d1865708ee1ee2031ca991586018c55d451195322b0c2e08aba8a1f198c32e8cce807700ec7b880728607122c18140298fda00a456283d313610bd617a82f105e62fc2285c2d32065129e84f8e2a83cf000425384af03cd11ee07084cf1eae1f5c36a800508f5122e53d828b10010c0e5498c2e8043008452c90ba808f2c44023850f149d011e023848b164d011e285804705062c9c4e083e10fa62c42023cb270a16143c527830315fe2c4414280470e461dfc24689c08607142c588830320660b2c08b8c8915e10c0e594850b090a109c181450f88522c6a286c57908ed142e5928b29085a2c6a245c65f0a1606dc14591810e461dfc2458b248a17108458d424588be091440c4509898a081a08fc11f017113ee39284a089f31b4c251867c86c300c486b429786c23ed20ccc297033111ce14b847283430a5c0d044f7852e3d2a278c2972079065e14b819689db0a5c35644e7852e3d0a272c2970f69138e14b8d6c89bb0a5c34444d5852e4242268c2970f11133614b86c2832b0a5c0ca44c7852e19fa260c2970d7112fe14b864089430a5c3c7447f852e1e3223bc2970f0d0bfe3a782ff1e363f8c5da42ff8e9e0bfa200c3f308fd0d1e1a3805f1b110a5e84f8d11080211dc14b8d62813f13447af8f350e5612843c8409b8136027a25bc44918b10f2e25b83ca897b06ec90d4361800201ec03a836088eb089c7c584748973133c7fe81d085f33de417c408383da077404144b7896e0e3c1c98e62896f37a41c68de6896713c42d4409989e20262176c4f105d9027e278809e896313c426e413f89e204fa019c4f100650c8e2788322835313c40d4405b89e2016a09bc4f1026d04a62788128895706cc7e88f83146d0f9e0dd856301960f9c1fc44a9a13e3b4a203c1af0362282a1b0c4f10382101a050c0a106c1126684f8e2c828301d40a044118822142a19ac2e50669066617b8198877301d403d83b8892f177417744958c76212a121c4d3040d) (q (ReplayFast.packedGroup 6 0x114c22a810c82ef287c64a903308a2351a001c00b000505867ef820f0da6128c1704131815e0f0a08fc1bb01920ca4182411d8dea133206ec10701ba068c3e580dd023e068c0b58107076204740df8161140204c451182cf060a1c8c3bf856f08d626fa0b0c16b07c230d40b08279243a3274166846f163d05861f0816b0e461dfc0988c9d0ade11ac58f413188d205aa08ec5e702d602541d88a1d186632545b6856502621c6c7c4868303ae07742d886450c96135464c82e9023904c650e8a8d04f22c742378c98823f037408f828b0489047e1f180dd85e2117c21280dd0516198c55a89a7023e2a3c2fc82790e36297c7c48107050603245588565044e11dc0eb85b71c2a2aaa08fc42501ba0a2c55884250506041c22f80dd0516269c3fe91a108722aac2db8ab50cc60bc41ef856522fe112c55685f708ee1c6c804846514990376510845f193e1094559811f22fe037423282de81bb1094559811f22fe117c22584651922327c32e81b7060a1c6c1788b21073e052c06e86b70262131a08fc3df053d041e2028161020e047c0bb83cf08c620241ef8bfc82ef0f845fe411f820e058408f846d1015047e083859f080a05840dd88030506066c16083b1079e40cc24782cd0efa09245fe8333023e0d1c05281768583066c0b3810702c2167c20288030506118c404844d17fa472c5fb824906660c8c08f419b820e0ba440141078b3e0c9c0838425079d047e2b48b6e820f0584083880b080a40845fe410782c2167c2028461079e047c08383dd08d6202208fc59f0506070407880011006066c08f8138833711841e780c3033505865af816118a1066e20281bd014a3e0405f880882c3167c2b282c103360bb42368c4d080a06f46298bf90b720eec0b0832685db10140de856508b60c9c63c845910110b062b28c530cbe2fe42dc891b0b3e101440183bb05da2c3c17e8c2705ba0b04193904710120cd4626844b079e0e9c3518fd0866b17dc0a5826485fb0eec2028bf918a616e432f856505da2c3c0a482650bf23154401828323f9099606484a109ee1be413286828583314c000880318a2197c202828306660de45878b5f05fa14ec54e82c085fb2d7c48d833505f90cce00083b908fa3d0217ed041079d041e1418461020e408c1e742ed835e06ec58741cd89be13847294111a25e073431980371c19043e051816a801b043c088800c85cb0a8417381068503313c5fc8c5302322a5a124cc27186e0a1c5f9423f924244da107c61f083108067ad80b682eb05d431041ff85ca0cca075c00b06e902de0ff837f016e39e4106812b1bf23be48a384330416382c76680eb1c6507fe05b8e79041a082c0ff8eef21ce0aa4100820f07da38ca107c12b1dfa02dc73c820d1c163f74369871504160b647664201816e39e41058ecd025612f477e41ff82563bf405b8e79041a382c7ee86d10f36082c766851d1ece3bfa0bec37f03f904ae05b820f1cf102de1e88efd016e085476640b787a23bf40058eff016e18540958efb050205f4319412b816e04ac30a8eff03ea37340be823e82570f4477e80b70ba20bb205bc3d11dfa02dc10b8e0a816f3bfc26983d11dfa002c75a8d5b006e022488d86cd0daa1b4c36786e30d361e84384867702563ec47d481ff093e128c290852504023bec14085a70a06196427885850f561e8c3a58f89072a02dc87682d30d06099c14742019dfe446c36686e302563ea477783d1076a3bf2095ceff22361b5434d803707a23bf40058eb505520aac74980a3040209242e88281048e445c0b3812b0e8d0926154911b0da61c243d086d50d3600dc165800b048e059c856837f0d96092412e828f059e1272100c2ab1d260abc1548eff22361b4c38487a10d9a1b8c04484d307a23bf40058eb50596356c1ce86cb049209741f7852d145a0a0414782fd0aca157c10043ef9dfe446c154839d05960aac74983d11dfa002c365824904ba0abc36987090f421b3437184d31d6a356c77787bd0aca0fbc14782fd87de0bf416784f10b1a169a1cec3d11dfa0abc77f911b0da61e8436a869b0d9a1b8c044803700163ad46ad837f016e0b441ce8eef09621ef225ec61f1dfd0f467198eff07a23be43c086d30f42382c88782131d990f461e88efe897703b467343d187a238ca258c565093a0fbe2ea85db0bba139a1e8c4cf0a3e00dc0448f9b07a205a40b687810da61e84366875b0dae1b546ad83ef1df216447d380f51e920844363800d235e17dc32b85b50ad6044406884f687a31e0401b86d50d5e3d3c77c432f81120f44197448394ee041c57a43eb8dbe2faa1e9c08907d63e421e1c3d31bfd08863fa82ff044201f467f91e8822f126427a811680ab085475382171be6129c2418dc3041e39a404480a307860154070819d1d69120e10a8ea7042e37cc0fa8eb91b361b5435784a720b63ada069c4c901a618c223ec23d0c0e477c01543b393420f7c1d9444d880a02bc4058b0e8647199c0648322886f15942b3441f832a1bdc11344118a8a160a207c0e117ed0c6617382188567032415984bd06321c6a0c4c1891da50196018806487f7159432f858687cf17b43374107838203c4302807b020d0f462a28437079109161228a2085db11a405182ec876f329c51383e119490e0e67e80638d7e1c640318d14870306543884361836e) (ReplayFast.packedGroup 6 0x19c202ec05d1446049c64c810d18aa199c0c8882d08ba320202ecc5516e2288c0358951021a199c1fc871f0ece1eec0958c9f00ba322c09d8219022a03ec84092250b220484252405d8256327c5e4810d16e2159451183f90e363e2434181d70e3e1eec380866701920bdc03681b5024e326422481931926304c02e8113204e054424a84c7098a052c0ab4193852a3852095c12708463262093ca23021a049c141812b00d210045b8412b821a288c2de80c916e1049e0868a2307c20bea024c3e10cca3fec3be87a71e561ddc3858f890f06052c0de82f70aca33fc06482b3044e3e9409382712126457c02484e1011202ac261812b00a106460db83070e3e1ad42e18ff4831f158c21b40fd9d3203f4781418195aa2fdc59c417b89be130c868835d214e1b320bcc0c9036a13b20b6c0df15ed05a65f4854517c902e61238b0307c2076a030c0c9018a3e3202dc29719622c1202ac2cb00061f12029c0a11dd9013e01b81f502a500de75b8153051a059402a8ebb00b6059c0308df3094e05bc0b4816d1d7203d41888ea7041639a428f80371a8207b47ab8e4909de1b3427086c907ca454c0278053070101861d1806080b7054c0b2828d030237cc1d18061094e05ec0bc805b097602e20c0c15302ca00dc75c8d9b0daa1a6c88a837f073642f47594165816e3ae40a98165021a15f402a8eba82cb07b405b8eb901463aec2be828d1c9244443ca86d70fb2129a0a9d09f1b850246065845f019602446258c5d006a31840c08c5f085200a45b0815318ae045420386570b6e282c17b80c90aca0aec61482dd031e13dc268814b059231640b28bfa831f032c2fb84b68303108c06541538196106c62540cb96c2060462e8a0b18b6247c0658029028b159406482f7037a46442de892b0e5a054c3bb878300d601b47c48fa50d06147c044812b0263479c06a819282571394263913b001a1b7a06ac0c901a9032e0968c5d0aca282c0648c5b0cca06040de891f0256123c493915f019623f2095cc5d141609c462d40d5829205140f340cb8eee130c7c4870b1f4a1a0c270804b00a3147c044802d00e60144345868f0dc61b241ff8231079100d65d589e101aa2bb401a83ab176e0f64065818f175a04c4057844902562ed20c7c9e101aa2bb40d78035176e158c1ec80cb08ba11445da8bb30cca123c5e9814b0f060c842148a6d09ca2e5483b8bb1022a0acc59d40d5806a0eac2358455026100d65db89e1006a0f845da83df03b100d601a8427175500d65d58035176e02a432f89e1085229b40da828903222ed420d8bb10b6e2cec17b80c90aca097c84983fb0a0213fc12580e900d609bc0c786f30dea1d9c25f90810816146c2cc80d484df032417b81150b6e06d4249913b08161b743b4876d0ece3cc437a82b309a20894046851b056e080a125c6a104961a7a12fc7a50f46092e3b38f89049506460548035085229b41448a6b050645d43bd87770ece3e240c88bb10497102c249818f976e063c4f04191976e278470a81d7031f48a459d4035975602a41258a6d031e2ed459d91750efa3cac3bb8f890ef61d9c4f081b5032201ac3c18bb70cbe22dc0648565024e1a0c12f84e5022600d413e425f8926102c20a8bb0831f1174224818e83b311745d6418f88be2eb44f08bb71776063c0ec8aec831f2eb45db8bb3177617dc4f0818f06ee2cea098cbad13c22edc5d98baf06ae1d343d1813107fa2eea098c9e117662edc5d68baf06ae1d343bb848d176a1d4c353846702622bb2125c4291755029e24687790f621af43bb870b0f060f8432d82f3190e40d40a48a370bf2308405386230b2619ec15984c7018e0f4a00cc2e90007109c23480030546002c89a846d089e180c303829d0cd61654152845f038a0fdc0b584170032092a001c3f1012e028c2178002849703fc14c85a480cf199c03341a785ba069a098c1af026108661458360842f002c10c40878572376201ac035010d074e2648478824304841b341c3812e092a0d4c3db23a1067609a81d283170134878410f899e3f7427c8ffe81d70bdc1338269083d025e08780eb012d00561df801482a70f84095d06711b904a60a9826f053e097a04bc0a3012e1244094842502561ff2094c129001619e2095c423012d04a60d1842508461ff4086840913c62f242b98bab01520fe4225841305e21c7c38d8bc1177e1eec0e14097842a025c1bf800b033a06a47ad812a821f156404bc0eb021e002c05183f7042e04a4095853b021a278c5e182a70cf2025c2c1417382e6062c49342df874e28220d3c755034e0912160c497094d0ace17b80c9098108de159823707223742159c237071e369214fc1bb1385019e2b282b280030004033402b800200aa0aec00102b902e600080b8802b000400a40418002010213cc0010f390956000880684930004240424580020d62107d1090c15070e2fb85b70a1a4892033d10700cd06c684f8dc4832306448ba417789421be482b410d98a206c40868c7d143e32541898bc502d61f4c1418254821b06c464a8a1f037a083c64e8177191e0dfc2358b1f18a20e140868297014e40dc0e190330a3a132c1eb843b1e660d92107c1b108d20fdc23481b102d6077684f80b6836305dc6478461163e117422f8c7d193a31440cdc1b11a9a0a5c169838b206d05de2248c5102ee)))) (q (q (ReplayFast.packedGroup 6 0x792024c469005900160de848d012607943e987770efa1dfc16682871f121e9c002402d806a0034044802d20422d1c46a8cff17aa01242288be2805b008c05f80a6804700d400681bd0112199402a8ad50046487401683f8817f00340de808900aa10a42358b3d067624aa053c0a7006a022402a87d30019029e04480a70aca01f42138b3c814f00340de8089017e2be45228c79014d02fe05f8035001a079404440bf801a06f404480bf168e31e42358b3e817f00340de808900aa00b203fc07f02062cd2053c08900aa0034430814515a901fe24687790d7a06f40538105031900b68c887771f121dfc3c185651e3645743328d2304e23e94341802d065e0ab415782b3033201fc09985d705221c1489d40058cca15940f4892b0a02175c0cc851b0a9a1e5c37186d9017e080c00280cd0686089a05fc225044603440f1409389fe15848b34089801a024c330808903461d3c4f781bd08a211ac20a8bdf15ea2f6c0a590730f0602fc2148a76817f27bc08a82b31685024e01a80930152000c5f680890e9e033c16980be819f02a4049800317da02243a783cd001a025c7f9872308a211ac57a806317bd02fe2358af48127003401a82cb1f75022601a808914ee003433489ef017e2fb42858af5019e3fcc391877f0125033e0e0813f056a2e4c19e80a50186249a05fc089001a19a44f781bd20660b2c05f877d0f063cac392830705062d0c80c80a5090602bc2348bd0817f19a44f781bd091d024e4f781bd207d022604480a9084e0432044c3730019014600081ed086207c470a400d801a01445e184270fe901462148bc2807317e40a482f3007209a41318195236100e62fc82f30942024c3898261206900365a080bf13da2f9401a83f90e421e9c38d870b1f121c8c35281bb05e200e402a88c90aca03243ba904903d21a0c80c802d03f2022428f84c309c2012c0528217019e014406a84c7022600341f540d58d06012c044802d0261033e4f68169015e0bac57940bf93da2f9401a83f90e421e9c333805521262d0201cc03917ca01545a0856513da00d40dd80cf09fa0fe438d8f8902b21a0a049c1af0575015602a874f08d6015404983e1079a1d3c2288bdd08d22fa401a866702e20a5c0a58355017d015602a8093812602a44f1842d01a9035e22e89f3006a11244dc80d713c903564f180a3079a1d3c4f6846908a227cc4f5803508d605c43fd83828127035422e809301aa117c4f989e5006a11844dc844901af066c4f540d5834610543a78469012603543a7845113d611ac4f985f713da05c40d987fb06290356049874f08a227ac4f985f713d216dc4f680d50c3e3eec01a40d58cbe15f42bb85df09c61efc0c2877f1e45024e02a874f08a200d41f0805517ba1d3c32f83cd08d605c40a58093017f025c1d48469014a1a14894409397ba0d5414b846917d1015622e80350ae60f7c02a80a908be2f5423080470f8a106c5e590090e3e1eec2db871b03760bc4049903701a9024e2be8577032d015623083df08be10bc05f845d00522f540238055083640245e58723022a1afc049831701ab11245e640bf87be02ee22e8bbc81733bb471b818b1ba1021e2918e3d116602da029c16f05b1005e0c185651342032417b80170d3e1a947c487ab044e161c23b82670bae301a00bc9a1036a03240c1828301d201a400b8053095901fe2b280c905ee03ac13240798ff206b40c185651342032417b8283065a2a8c53e883d00f216e4239814709e23cac37a853d01ce03a405580d480f3060c2b289a105ee2a8c53e85b904c901de22b865315a5014e210859e807301a4007d09f009d0006000837f1eb6028c1a891fb010207c41a5834f00d202dc0b2800f03da073c36686cf0ce61b6433b8057084e3bac72c8d0500f2203201bc0b7063e009a007c1f1069e0d440348165016e028c01b91fb000202ec36080bf00fe02041a581ed041a084c01c842d0476000c2e6815f039e02e436780270cee003a01cc2ff024a060a01bc1f1069e0d4403480d702ca00dc051800101020dfc1a591fb00a6044436686cf0ce61b6433b80571dd607b401c8e5880af15f477681ed09be396c772850700ae0d0c1d585d100ed014e04391fb02221b3c33b910500a6381a088c72f03a1021e8fd8f071c1a3bac6b384eb1eae146428f851b0d9a1b4473d86730db21e6c24d81ed0416021c72c40d7881a0002043c0271eee341408d880d0c3a16fc0bb4079875601de12e80768073015c2748d0503c60eac1ea83d904ba01dc21681ca806f00041bf834f0401003e0e68504800307c401c8421012e035c007803908421d3c0408039084201fc1a5834f06a200dc0f68000806f0d440348f5b006d0006048802901ae0a2c14286f10002049403c400f801e0d3c0f683cb069600e41a883ab010e044436686731a0a0b547724087871e0e3489785c71c25021676280871e2613cc1084039801e028c1a780b70a4600e41a583511f2607b47ad844307120e4c04283cb1cbe3c340d28057031e058c0e9837107821ea2042c44323ba0f2a007c34f03ba10840074079829e02144fc40418766060a007d09f069e0d4403481f102ca01e4040834b01ae01040f68427058a049400740fb8bba16ba00dc591003501ae81a822b04ad01760938c9900ba109455a405d80ba04b40938c990846) (q (ReplayFast.packedGroup 6 0x64049846115cd024e039845d08c20a2c035866715b6011c1f4802301ad023e047844908c22b82047c06b00e640c4047407380e611844db819b0125023e22e844916e9020622e8b7a80fb2e2403e808080c702045c540218042020200cc08f090a025c21385d100d627440318adb2042049c00c81ff01fe0792031c427011e11b4031842b14be01ac4e883e10fa60a14002815d169502b62358b76814f1174068409f88ba2daa047c08f084e2db2047c45d011e109c5b5409388ba274a047c08f084e2742047c08f00d640c42118ae3000a0a8c88c408f884e017422f8b6c80ff11745be407388922752035c06b171e117c5c38003800a117c04b82e9090e000c054802080d701cc5728461170e01cc572861500c60b8c035805480e70b4c4ec8073012e2e1c0dc9033015a2de2039c4210219018e0408063059601ae04f800480c7018c5b48b8f03ca2772031c485012e0204039809300d627644548b6515ca32bc1e683dd00c62de2035c073014e0f84047889515b20b4403f8fd114ba00143bb82a50e1601aa053c9cf13763eea049c0730bf2029c4ec89cf01260b3c0d4846b13a5029e03980a716ca0b3c2358b7907ba443414191190009029e0de80730bf20204242846b011e032c0d482cb1676027e151825a811f0b3c0f24081813e0202039c07316b6023c04f80a716ad023e0398b5b08be2d5c01080a9000901ce039808f16b901ce0598b5516b2029c5ab89cd000a0a8c039911915ad02ce0478b5d139a2d640538b5708d62b5c8108b52814f117c5ae80a708c22b5a053c9cd16b22d4c818845d16a9023e5a98b59139a117c0538b56810301545c84003800601f6010807d05960014150825a80fb2d9c04081e517190086002802101022d9417480be804301f45c6846d15ce001405982830042023c5ad82cd061202f2059c0b30fa502f62348b7a80fb11b40598373148602f403e87d2817b0204059837314ca40cc11982cd050629640478a5a816702041ee83e108d22de2054c09f054247f204fc05516d202045c783e106e629a4214805c810300144ed805513ba273c23689b70166272c14a808f139a0b347dd40558102276c049805513a6273c04f800d05161dcc23589b6813f020421489d0812706fc4e74055810227641be87830e4a01544db80812012273a02ac08113b600144ec837d0f061c943bc87b10a8a196c17389cf04ea27340498f7d001a070417282b501e2015405e815a8127273c1418306810302045c68093013e02045338b67171a08cc0f282830ebe0084167835b16b5020604080a914ca48ac5b240a9800a0204062809305ce02a488c40c587c2020404981bd06e611ac014854508221f4c2ee81748103024c040809f818a027c0028139027a0952040cb65010203161508004810307040598b4f2432020408640b3850e02ca04fc0c3075a01a42de409381262b9c56d8ad915ca0f841b984291485024e2428097013e024c5bc8b650a1602b61e68062812740845b383e1112a024c24687770e161de43d880ad000a2d7c5a982dd085202fe054825a815b196c2fc82d10956308422390350c461a74343409f87ba142c5b2807387ba196c05f90250062031c06280af1fe205cc0de903f0ef21d243bd87670a8a104447e817507320e5c31b855f074a1ca4399809f0ce61cd43ad86930b461ea41b480730816462c05640d788362b7a06ac41b16e503465348a43206200a200ccb6f00320172031d00905a61c8c0318451170901e626981d50daa1a6c36686e3041e0724855816d2159005e00b80788183465c06080d918dd033e51f9191147502fe0de829a8177124422140b981b6131c09780ef03bd01fe0a4865907c201fa054c3e116ce297408c8295169102261928f5b01723aea036c2df050101561298004809b14e426c8244803b3c0c6e88f071c6e0074785404984ae001201acfcd082a0cfa016c16b06d6286a012c25b000900364d28035136a00344cd8049020200b401489b1135e0df43c1872507b601343e98a8d004a0a0c1108277011e268a026c9b1005a00a402489af07b600344cd810112562672012c035136a00344cd8049020200b401489b1135e0df43bc86bd0eee1dbc04b8025135a000c0ff82cb1346122468a404988be26d401ac02d005200944d6800d1336066c4d2402d934a00944d6800d133611a44da82d308ba025c4d782971a9a40cc1aa80a5079a0ea2012c9b1004a11244d783db08a200a2012c9b108a626d44ce800d133600944d789a505a6404c2a2844b0051009622989b5001a266c28589a4801b0014235802908c226bc4d883db134a1f4c1419118800b00d400684210009008e0dd83070e3e1eec3b386b5022a402c912821921020094026806d09fe0cac1498f4e801b001422f805d021a0034002846115de40c405d400d800a117c23080d6800b001400681bf006900160448005005a26e44e4856508da27cc011800c805b00d400680050112015401680a906e6267c21489e2805b0014006808900aa142c4f990230005008e63c846b13c90016016846d0112015401a800d017e02a41b98049005a19940f287d305960a0c01180051a4606041d78a570c0e01a47db82c708520fdc1068522800b02fc0548049005a185401a808900aa00340578005167d02fe016803501120034053c0030596) (ReplayFast.packedGroup 6 0x388c6ed8e371c6a36c40d2919f03fa187c03381aa8043427c01081c307560cac7728e070c3e014a010c403029a383a00dd09f000200fc1778f091ba6397401d844120aa006c692401da13e00040d88499004e37ec1d08ed51c96034c1de80b1003705e489d401580120a840e28295000e085c0018283054606b40fc800d082a026484f800b000200fc0f982f90daa1abc19282f7049e14c4259820921ce14d407680c30a2e12bc2e7813707ce1854234811719ce04240c4841909721594180827b044a1104097811c801b01b408683b12092087c510800d02aa27da004c025000f084c00382510009001e84f800901460c94000803f03aa1b543488005001200541a68349016e006c0158df5028200d423d80e100e209fc776800706bd006e0048015069a02dc1a48325000200fc0ea86d50d22022400d847b006a37ca00dc009002a0d24000834d011202dc002803f059608ac0a08db900461f0a00ac325000200fc0ea86cf0cee00240168015003a0d14010832503aa1b3c33b86d50d221b343398ebb1d7a37cc7588df707160c340bd801b2311007605b86091bea110c07d801c802b00040fb803f001200b419281d1002a00042108427085210540148039068a0fcc01083ab1d6210743f4403986a602dc19086f1076e08640484015802a002201acddb0af6381a00ac005000200fc01684d9064a074436786770da61e843668043002a0d140108ebb1d7a37cc75887e9021e034c186910509be168c2e940218da61e8436a8691004238d42bd8eea802b0d4c1d48035002a090413c402d8002054c6d08dd11ba6373c0508123016e0d146e4402b846e369200fc20b1b71002684f8215000200fc19281d50d9a1cd40048db11bb638dc23d80b721d612441cd801e801308541928005000200fc165822b001243ac05b820b05ba0b9c0158df50c1208dc09a8206805704340b5845f00ba196450c802318620244207804680130dfc000803f042a0c940ea86cd0e6a0434004837f000200fc1928005059608ac05b8141004600ac23d8e111be604d4121402b9c1e061c73e4023864a075436987090daa1a6c36686e30002054c66e8da11ba2374c6dc857f0aee083c0e490ab215a018430b81af206a0f1c01c870d051e175423f4017800200fc0114009873612441fa83ab064a00040158017001237cc11f8eb2805700047858ebb1c6e374409a8fa71e05008e1778ddb00f23892010ccd105de0b0406940098042067400480f5227a3bc200bcda1047e372a009ce371e0e071c72d400180020012007cddb1c6e13bc712400183e2000412d81f5002e008c034800f0026108c0834023841608542f3807b00ea07b404a8083024a192c327802b0136013200bc25b03ea004c01184230596085416e82e70426124439791fb000607b411a86cf0cee1b5439886cd0db219cc22f802d0796110c6fc8df5002e097470a8343008a4394224804f06820dea00bc041002d013e086831d00ae02da016cf5b00d245fc0274017830601dc18189a10cb217e408f801680471174009d0b703ea08d436987a1002605ac1fb8523016e025c8fd806911660212010cddb003f08fc718401383ea0084001825b216e050488c82cb05d2004c21580c1025204b439782350d9a1cd404b91fb07ea0eac1e6837f00d23d6c027801f0736016486f8ef30bba3bda009c25b05d207b401090b7028200b4060801305ba44640fa82350d9a1cd41fa83ab079a0dfc034805108a230947ad8023009e0164245833900ee1fe425690df0bf210fa016c013223204a404b81f507ea000c883843d0ada00b4086806906fe3d6c027805f0ba2096c16581f5046a1b3c33b86d30e12025c8fd83cd082e008c3938c2509b6097428383c5051d00b604b81f509b217440f082450047162c0fa82350da61e843668735012e47ec1bf8f5b0b560e6c15c8e11047e3bda00fc069003e0c14391877f0d4a1dd4067402186fe080416f8a1b00aa09cc1bf809703ea136412d90b722320b2c16e82e907520d54016836d0046092432a8fbb060a1c8c38c802100b901561bf820108560dfc0fa82df004701a47ad80dd02c9008602d8c8c80331afc0ca812f0319000e00c800308422d7a001c0210006015400c842716bd000e00c8b69000600865b1801980c6001400c807d004202a42148b6c8043018c01180190042298a031c02300c601ac2308a4280d7008c031800d08be01ac0b380a680c7117c214846115b6017421489d1085201ac818809e8047008c031845f00fe008c031845f00e62ba44ee806b00322e4459b87230d4a1c7c3dd8b710516199c1ef83e901ca106c5c08219083a4892039c46100c7008c00c812d0042018c039846d15c501ce00c812d0042275c035807316ee0f7c03e8b370e461c7c38080050046018c1748167015e3e1c2ec87cb04722d32039c019004611a40314023803204b401081b700d60bc4039807d13ae228c1458b370e3e1c8c38d8b6d0d6a1afc0118b7701022b8c16984511706052c14b8d4d19f6022c05584150172402c5bf4081803204b40108073015a008e00c812d004201cc4eb806b00fa2db4145866720620fa4011841516fd01ce0db806b0cce0bc4039808f0126402481882d302960a5c6a6871f0e361adc187808b01561ad4040828b08ba2dac05c900b01a9020600c80808127))) (q (q (ReplayFast.packedGroup 5 0x3e5c00a80b70922030400680111c22397473f80132276006c855400d816e124406081ad0df6133c003800d1c86379471f90c30026083c3e190ad0562089c23a86f70efe00642478a9e801b124406081ad0df61b6426780070096138489d800f0026005c07990c30d62006c73b839b0019005e0038e6506623a52007cdef1bd6430c10e821b0341002617781eb000200fc8a886cd000e082c0048db11b5236b46d5830b09c20d8a004c00b000a000401f91510daa1cc41c386cd0ce60a8c0108491018200241bf84f507e603dc1d5913f1a1d002600282a100160c640d6800303d607cc000803f22a21b54398869b0d9a1b647cb80171c4600246ed8e25001e004c00d4021800200fc0438fa10142376a00ec091005e00a200dc21d034100562be9085093e1672009c0c9019a02d2006c0910dda412415f4007800e0012004ce351c4644ec6d840078012003400581f303d60a841418003000e08ac0b38001007e0be436987150f421b5435786cd0db20c9417b846d213e005400d80130faa058430f858f0b1a159490582db00ba197c21084a10e4a087a00ac001007e06c424c80270742392c76a82430216034c06481b509ba44ea006c00d08be00240058001007e07cc17c86d30f421b5435786cd0db207ac15183250506000c17b80070456108400e80a5041a112484f810d00ba0e7c00a85650a4e006c3ea8012803b108422f80090016000401f82f90da61e8436a86af0d9a1b641928003000e08ac0218217213e043402e8021047a081435d8045003a006c30f80128043108422f80e3092200da006c009001a083415081ad0016000401f81f305f21b4c38a87a10daa1abc36686d9052a07ac192828300060bdc003822b00420aa4011801b0026187c0b087d505ae159415e91810b1e163427d4013a13e000401f8e371e0e004c0f78e5b0882142489d81790869008e84f8001007e0be436987a10d9a1b6437183250362126401384a91daa39c41d08e4b01a6090c1e480c9227602342764021a13e0294004800b000200fc17c86d10f361b4c3d086cd064a000c003822b002a006c010858b0b22093c781817d222500862d687d50c2a26ec0bf861b209a091a00dd09f000200fc17c86d50d5e1b3436c82ef1e123c2c6e98e5d0882477489d806502f2467a00ac02709523b547388e4b049a3b3a006c009052a001c10b809d03f20a840e281f303d60a8c1418003001a105404c801b041212d400a401ba13e00040048043001600fc17c86d10f361b4c38a87a10daa1abc36686d90ce6136419282830006001c11582a9047a069c35d84db008a00cc116835300de0f3400e801b0042) (ReplayFast.packedGroup 4 0x383c0d28229086a159432f816301be036c27887ab0b3603e40ca4005801600040018dd103e600c48fd80071d320014109820d1612002673e82ab01f900160058001000637440f98f07006200148fd81d50daa1a440f58e5b0096383c03886cd0db2067c0038e9905420a0c71b80f30d623bd474c8e3701e602dc12c8675041606b473e83e5043a0e6c4b18fe3123d000e0018005000e0962001c213000a001c12c8009213e00140f9800d03d6000401f91510d9a1bec15082a30016001c72c82c31d2e3c2484e820b06320e1c00780031cf606b405d821b0182006a007c1f3000a3c240038e9703d6396470691510daa1a6c26782a10016082c18c80031cf606b4009820f0c32006a006ce351166377a004c00d03d6000401f91510d9e19dc36987a1099e002c0038009066e09ec01580f7101e151484f822f1ba50026002800d001207ac000803f22a21b443cd86d50e621b3437d82a103f60b2c000803f000e36f46d08dd31b66164c84e84e1003a11146e5839b016e00f400f400d800a00240f58001007e454436682950016082c18c838705ba000c17a800d213e0dfc3ad8673000e050c007849121d60fcc2388345075610cc89f836e801f02dc18d83ca801b001415081ad03d6454436786770daa1cc434d86cd0db21b8c1518283000e)) (q (ReplayFast.packedGroup 1 0x3a640f981eb23f63c1c72d81d50d9a1b3c36c86fb0cee44ec0cf826d04d6001418d800d042608340048ed2801b3c1c8fd80011ba200c46b780071d32) (ReplayFast.packedGroup 0 0x80070091000684f800b0002000c6e88031000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24054 : (runProg 6 (evenMask 217) (s24054,get4 s24054 0) p24054).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h82 h84 h86 h88 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s24054 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3996 u26 26) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z4839 u36 36) u72 72),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2105 u42 42),(R Z5603 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3151 127),(R Z6986 u105 105),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4178 u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1393,Z4982,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5760 u36 36),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,Z7567,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z449 65),(R Z4476 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1628 u24 24),Z5123,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2658,(R Z6064 u98 98),Z2658,Z2658⟩,⟨Z3575,(R (R Z7756 u98 98) u105 105),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z726 15),(R Z4698 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1925,(R Z5498 u87 87),Z1925,Z1925⟩,⟨(R Z2881 u24 24),Z6591,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4036 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,(R (R Z4866 u36 36) u72 72),Z1148,Z1148⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5648,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R Z3198 u46 46),(R Z7036 u122 122),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4354 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1434 84),(R (R Z5009 u96 96) u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2515 49),Z5792,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3394,(R Z7617 u122 122),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z543 79),(R Z4520 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1765,(R Z5155 u36 36),Z1765,Z1765⟩,⟨(R u49 Z2713 49),(R (R Z6167 u74 74) u122 122),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3617⟩,⟨⟨(R u79 Z747 79),(R Z4738 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u110 Z1964 110),(R Z5523 u26 26),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u113 Z2956 113),(R Z6721 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4084 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1271,(R (R Z4902 u72 72) u120 120),Z1271,Z1271⟩,⟨(R u110 Z2329 110),Z5679,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3247 63),Z7321,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4398 u26 26),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1494,Z5027,Z1494,Z1494⟩,⟨Z2541,Z5853,Z2541,Z2541⟩,⟨Z3458,Z7664,Z3458,Z3458⟩⟩,⟨⟨(R Z612 u74 74),(R Z4568 u36 36),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1815,(R (R Z5427 u26 26) u87 87),Z1815,Z1815⟩,⟨Z2761,(R Z6453 u98 98),Z2761,Z2761⟩,Z3661⟩,⟨⟨(R u79 Z785 79),(R Z4759 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2016,(R (R Z5546 u26 26) u36 36),Z2016,Z2016⟩,⟨(R u127 Z3045 127),(R Z6817 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4135 u26 26),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1344,(R Z4957 u87 87),Z1344,Z1344⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z5724 u96 96),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u63 Z3270 63),Z7370,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z366,(R Z4432 u36 36),Z366,Z366⟩,⟨Z1533,(R Z5097 u87 87),Z1533,Z1533⟩,⟨(R u49 Z2598 49),(R Z5991 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,Z7716,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z658 79),(R Z4610 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1891,(R (R Z5455 u87 87) u96 96),Z1891,Z1891⟩,⟨(R u63 Z2811 63),(R (R Z6546 u98 98) u105 105),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3703⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R (R Z4815 u26 26) u72 72) u96 96),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2050,(R Z5579 u26 26),Z2050,Z2050⟩,⟨(R Z3094 u44 44),(R Z6899 u74 74),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4004 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1075 u87 87),(R (R (R Z4849 u36 36) u72 72) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2212 u44 44),(R Z5607 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),(R Z6993 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4316 u26 26) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1404,(R Z4988 u120 120),Z1404,Z1404⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z5775 u36 36),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3342,Z7585,Z3342,Z3342⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4494,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1659,Z5134,Z1659,Z1659⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6108 u74 74),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3585,(R (R Z7767 u98 98) u122 122),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z731 15),(R Z4712 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1931,(R Z5504 u87 87),Z1931,Z1931⟩,⟨(R Z2885 u24 24),Z6620,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4046 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1155,(R Z4872 u72 72),Z1155,Z1155⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5654 u96 96),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u110 Z3217 110),(R (R Z7106 u74 74) u122 122),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z251,(R (R Z4359 u87 87) u120 120),Z251,Z251⟩,⟨Z1447,(R Z5013 u36 36),Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z5807,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,Z7635,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z557 79),(R Z4534 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1787 u36 36),Z5163,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6254 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3632⟩,⟨⟨(R u79 Z757 79),(R Z4742 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1973 u98 98),(R Z5531 u26 26),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6732 u74 74),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4098,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1283,Z4909,Z1283,Z1283⟩,⟨(R u110 (R u106 Z2375 106) 110),Z5707,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3252 127),(R Z7333 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4407 u26 26),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1499,Z5043,Z1499,Z1499⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z5863 u120 120),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3465,(R Z7688 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4578 u36 36) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u108 Z1852 108),(R (R Z5432 u87 87) u96 96),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2776 u22 22),(R Z6494 u98 98),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4799 u26 26) u72 72) u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2028,(R (R Z5550 u26 26) u36 36),Z2028,Z2028⟩,⟨(R u127 Z3057 127),(R Z6839 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3874⟩⟩,⟨⟨⟨Z141,Z4142,Z141,Z141⟩,⟨Z1351,(R Z4965 u87 87),Z1351,Z1351⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z5742 u96 96),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u63 Z3274 63),(R Z7424 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4446,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u86 Z1544 86),(R Z5101 u87 87),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2610 49),Z6000,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3522,(R (R Z7735 u98 98) u105 105),Z3522,Z3522⟩⟩,⟨⟨Z676,Z4634,Z676,Z676⟩,⟨Z1897,(R (R Z5463 u87 87) u96 96),Z1897,Z1897⟩,⟨(R u63 Z2821 63),(R Z6558 u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3721⟩,⟨⟨(R Z969 u87 87),(R (R Z4820 u26 26) u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2061,(R Z5583 u26 26),Z2061,Z2061⟩,⟨(R u108 Z3105 108),Z6930,(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4014 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1111 86),(R (R Z4855 u72 72) u96 96),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2241 u105 105),(R Z5615 u36 36),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u127 Z3166 127),(R (R Z7000 u98 98) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4324 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1418 u20 20) u26 26),Z4993,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u110 (R u108 Z2491 108) 110),(R Z5781 u36 36),(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,⟨Z3357,(R Z7589 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z517 15),(R Z4502 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5139 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2688 84),(R (R Z6131 u74 74) u98 98),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3595,Z7801,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z735 15),Z4720,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1940,(R Z5508 u87 87),Z1940,Z1940⟩,⟨(R u49 Z2920 49),(R Z6667 u105 105),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4064 u87 87),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1254,(R (R Z4880 u72 72) u120 120),Z1254,Z1254⟩,⟨(R u108 Z2293 108),(R Z5663 u36 36),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3234 63),(R (R Z7129 u74 74) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4374 u26 26),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1464,(R (R Z5018 u36 36) u120 120),Z1464,Z1464⟩,⟨(R u113 Z2531 113),(R Z5814 u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,(R Z7643 u98 98),Z3420,Z3420⟩⟩,⟨⟨Z568,(R (R Z4542 u96 96) u120 120),Z568,Z568⟩,⟨Z1796,(R Z5187 u120 120),Z1796,Z1796⟩,⟨(R u113 Z2739 113),(R Z6310 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3639⟩,⟨⟨(R u15 Z761 15),(R (R Z4748 u72 72) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1984,(R (R Z5536 u26 26) u96 96),Z1984,Z1984⟩,⟨Z3018,(R (R Z6738 u74 74) u98 98),Z3018,Z3018⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4110 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1315,Z4917,Z1315,Z1315⟩,⟨(R u110 (R u106 Z2379 106) 110),(R (R (R Z5714 u36 36) u96 96) u120 120),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u127 Z3261 127),Z7351,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4415 u26 26),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1510,(R Z5054 u120 120),Z1510,Z1510⟩,⟨(R u49 Z2549 49),(R Z5882 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3491,(R Z7694 u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z632 15),(R Z4587 u36 36),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u108 Z1864 108),(R Z5441 u87 87),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u86 Z2788 86),(R Z6536 u98 98),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3686⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R Z4803 u36 36) u72 72) u87 87),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2033,(R (R Z5556 u26 26) u120 120),Z2033,Z2033⟩,⟨Z3071,(R Z6846 u98 98),Z3071,Z3071⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4152 u36 36),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1361,(R Z4970 u26 26),Z1361,Z1361⟩,⟨(R u110 Z2398 110),(R Z5749 u96 96),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3317,(R Z7434 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z411 1),Z4456,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5106 u26 26),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z6019,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3538,(R (R Z7742 u98 98) u105 105),Z3538,Z3538⟩⟩,⟨⟨Z692,Z4676,Z692,Z692⟩,⟨Z1905,(R (R Z5472 u36 36) u87 87),Z1905,Z1905⟩,⟨(R u127 Z2849 127),(R Z6562 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3735⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4824 u26 26) u72 72),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z5587 u96 96),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨Z3124,(R Z6970 u122 122),Z3124,Z3124⟩,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4028 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4859 u36 36) u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5623,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3188,Z7019,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4332 u36 36) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1424,(R Z5003 u96 96),Z1424,Z1424⟩,⟨(R u49 Z2509 49),(R Z5785 u36 36),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,(R Z7595 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4514 u36 36) u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5147 u96 96),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u49 Z2701 49),(R Z6144 u74 74),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3613,(R Z7852 u122 122),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z743 79),Z4732,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1950 u46 46),(R (R Z5518 u26 26) u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u49 Z2929 49),(R Z6706 u122 122),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4074,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1264,(R (R Z4898 u72 72) u120 120),Z1264,Z1264⟩,⟨Z2315,(R Z5671 u36 36),Z2315,Z2315⟩,⟨(R u63 Z3241 63),(R (R (R Z7136 u74 74) u98 98) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4384 u26 26) u36 36),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1470,Z5023,Z1470,Z1470⟩,⟨(R u113 Z2536 113),Z5833,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3445,(R Z7649 u98 98),Z3445,Z3445⟩⟩,⟨⟨(R Z588 u44 44),(R Z4550 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1808,(R (R Z5419 u26 26) u87 87),Z1808,Z1808⟩,⟨Z2750,(R Z6412 u98 98),Z2750,Z2750⟩,Z3645⟩,⟨⟨(R u15 Z765 15),(R (R Z4754 u26 26) u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2004,(R (R Z5540 u26 26) u96 96),Z2004,Z2004⟩,⟨(R u63 Z3025 63),(R Z6783 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3858⟩⟩,⟨⟨⟨Z113,Z4120,Z113,Z113⟩,⟨(R (R (R Z1339 u74 74) u82 82) u122 122),(R Z4953 u87 87),(R (R (R Z1339 u74 74) u82 82) u122 122),(R (R (R Z1339 u74 74) u82 82) u122 122)⟩,⟨(R u110 Z2383 110),(R Z5720 u96 96),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u63 Z3266 63),(R Z7359 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4422,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5091 u87 87) u96 96),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u122 122),Z5968,(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R (R Z2593 u82 82) u98 98) u122 122)⟩,⟨Z3498,Z7705,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z645 79),Z4598,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1874,(R (R Z5451 u87 87) u120 120),Z1874,Z1874⟩,⟨(R u86 Z2799 86),(R Z6540 u98 98),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3694⟩,⟨⟨Z934,(R (R (R Z4810 u72 72) u87 87) u120 120),Z934,Z934⟩,⟨Z2040,(R (R Z5563 u26 26) u120 120),Z2040,Z2040⟩,⟨Z3082,(R Z6883 u122 122),Z3082,Z3082⟩,Z3884⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4170,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1388,(R Z4977 u26 26),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5753 u36 36),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R Z7446 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z423 1),Z4466,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5114 u26 26),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6031 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3543,(R (R Z7748 u98 98) u105 105),Z3543,Z3543⟩⟩,⟨⟨(R u110 Z706 110),Z4686,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1920,(R (R Z5478 u87 87) u120 120),Z1920,Z1920⟩,⟨Z2865,(R (R Z6567 u98 98) u122 122),Z2865,Z2865⟩,Z3759⟩,⟨⟨Z1023,(R Z4829 u72 72),Z1023,Z1023⟩,⟨Z2095,(R (R Z5598 u36 36) u96 96),Z2095,Z2095⟩,⟨(R u63 Z3128 63),Z6980,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z3980 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3998 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4840 u72 72),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2107 u42 42),(R Z5604 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3152 127),Z6990,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z189 u72 72),Z4184,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1394,Z4983,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5764 u36 36),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3328,(R Z7577 u122 122),Z3328,Z3328⟩⟩,⟨⟨Z460,Z4478,Z460,Z460⟩,⟨Z1629,Z5125,Z1629,Z1629⟩,⟨(R Z2669 u20 20),(R Z6079 u105 105),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3578,(R (R Z7757 u98 98) u105 105),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z728 15),Z4704,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1927,(R Z5499 u87 87),Z1927,Z1927⟩,⟨(R Z2882 u24 24),Z6595,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4038 u72 72) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1151 u24 24),(R (R Z4867 u36 36) u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5650 u120 120),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R Z3200 u46 46),(R (R Z7058 u74 74) u98 98),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z244,(R Z4355 u87 87),Z244,Z244⟩,⟨(R u84 Z1435 84),(R Z5010 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2518 49),(R Z5793 u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,(R Z7631 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z544 79),(R Z4522 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1783,(R Z5156 u36 36),Z1783,Z1783⟩,⟨(R u49 Z2717 49),(R (R Z6168 u74 74) u122 122),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3618⟩,⟨⟨(R u79 Z748 79),(R Z4739 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u110 Z1965 110),(R Z5528 u26 26),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2966,Z6723,Z2966,Z2966⟩,Z3826⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z4086,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z1273,(R Z4906 u87 87),Z1273,Z1273⟩,⟨(R u110 Z2330 110),(R Z5702 u120 120),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3248 127),(R Z7322 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z300,(R Z4400 u26 26),Z300,Z300⟩,⟨Z1495,Z5028,Z1495,Z1495⟩,⟨(R u49 Z2542 49),(R Z5854 u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,Z7665,Z3460,Z3460⟩⟩,⟨⟨Z618,(R Z4572 u36 36),Z618,Z618⟩,⟨Z1817,(R (R (R Z5428 u26 26) u87 87) u120 120),Z1817,Z1817⟩,⟨Z2764,(R Z6454 u98 98),Z2764,Z2764⟩,Z3665⟩,⟨⟨(R u79 Z791 79),(R Z4764 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2024,(R (R Z5547 u26 26) u36 36),Z2024,Z2024⟩,⟨(R u127 Z3049 127),(R Z6819 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4136 u26 26),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1345,(R Z4962 u87 87),Z1345,Z1345⟩,⟨(R u110 Z2388 110),(R Z5728 u96 96),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u63 Z3271 63),Z7381,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4434,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u86 Z1534 86),(R Z5098 u87 87),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2607 49),(R Z5992 u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3517,(R Z7717 u122 122),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z659 79),(R Z4611 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1893,(R (R Z5460 u87 87) u96 96),Z1893,Z1893⟩,⟨(R u63 Z2814 63),(R (R Z6547 u98 98) u105 105),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3706⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R (R Z4816 u26 26) u36 36) u72 72),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2051 u36 36),(R Z5580 u26 26),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R Z3095 u44 44),Z6921,(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z3915 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4006 u72 72) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4850 u72 72) u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2214 u44 44),(R Z5608 u36 36),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3163 127),(R Z6994 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4318 u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1413,Z4990,Z1413,Z1413⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z5778 u36 36),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3351,Z7586,Z3351,Z3351⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4496,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5135 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6112 u74 74),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3589,(R (R Z7768 u98 98) u122 122),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z732 15),Z4714,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1934,(R Z5505 u87 87),Z1934,Z1934⟩,⟨Z2912,Z6624,Z2912,Z2912⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4048 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1235,(R (R Z4873 u72 72) u120 120),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5659 u96 96),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u110 Z3223 110),(R (R Z7108 u74 74) u98 98),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨Z258,(R Z4364 u87 87),Z258,Z258⟩,⟨Z1452,(R Z5015 u36 36),Z1452,Z1452⟩,⟨(R u113 Z2528 113),(R Z5811 u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3413,Z7636,Z3413,Z3413⟩⟩,⟨⟨Z562,(R Z4536 u96 96),Z562,Z562⟩,⟨(R Z1788 u36 36),Z5164,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2731 113),(R Z6256 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3633⟩,⟨⟨Z758,(R Z4743 u72 72),Z758,Z758⟩,⟨Z1977,(R (R (R Z5532 u26 26) u36 36) u96 96),Z1977,Z1977⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6733 u74 74),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4100,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1285,(R Z4910 u96 96),Z1285,Z1285⟩,⟨(R u110 Z2376 110),(R (R Z5708 u36 36) u96 96),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u127 Z3253 127),(R Z7343 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4408 u26 26),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1500,Z5047,Z1500,Z1500⟩,⟨(R u49 Z2546 49),(R Z5869 u120 120),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3467,(R Z7689 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4580 u36 36) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u108 Z1853 108),(R (R Z5433 u36 36) u87 87),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2777 u22 22),(R Z6495 u98 98),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3677⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4800 u72 72) u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,(R Z5553 u26 26),Z2029,Z2029⟩,⟨(R u127 Z3062 127),(R Z6840 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3875⟩⟩,⟨⟨⟨Z146,Z4144,Z146,Z146⟩,⟨Z1355,(R Z4966 u26 26),Z1355,Z1355⟩,⟨(R u110 (R u106 Z2392 106) 110),(R Z5743 u96 96),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u127 Z3291 127),Z7426,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4448,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u86 Z1546 86),(R Z5103 u26 26),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2621 113),Z6004,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3524,(R Z7738 u98 98),Z3524,Z3524⟩⟩,⟨⟨Z677,Z4636,Z677,Z677⟩,⟨Z1899,(R (R Z5464 u36 36) u87 87),Z1899,Z1899⟩,⟨(R u63 Z2824 63),(R Z6559 u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3722⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4821 u26 26) u72 72),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2067,(R (R Z5584 u26 26) u120 120),Z2067,Z2067⟩,⟨(R u108 Z3114 108),(R Z6936 u98 98),(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4018 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5616 u36 36),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3175,Z7007,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4326 u87 87) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5000,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u110 (R u108 Z2492 108) 110),(R Z5782 u36 36),(R u110 (R u108 Z2492 108) 110),(R u110 (R u108 Z2492 108) 110)⟩,⟨Z3359,(R Z7590 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z518 15),Z4506,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5144 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2693 84),(R (R Z6132 u74 74) u98 98),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3596,(R Z7821 u105 105),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z736 15),(R Z4724 u120 120),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1943,(R Z5509 u26 26),Z1943,Z1943⟩,⟨(R u49 Z2921 49),(R (R Z6671 u105 105) u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4068 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z4881 u72 72),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2295,(R Z5668 u36 36),Z2295,Z2295⟩,⟨(R u63 Z3235 63),(R (R Z7130 u74 74) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z269,(R Z4375 u26 26),Z269,Z269⟩,⟨Z1465,(R Z5019 u36 36),Z1465,Z1465⟩,⟨(R u113 Z2532 113),(R Z5815 u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3432,(R Z7644 u98 98),Z3432,Z3432⟩⟩,⟨⟨Z573,(R (R Z4544 u96 96) u120 120),Z573,Z573⟩,⟨Z1797,Z5189,Z1797,Z1797⟩,⟨(R u113 Z2743 113),(R Z6312 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3641⟩,⟨⟨(R u15 Z762 15),(R Z4749 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1990,(R (R Z5537 u26 26) u96 96),Z1990,Z1990⟩,⟨(R u63 Z3019 63),(R Z6769 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4112 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1335 u74 74) u82 82),Z4919,(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R u110 (R u106 Z2380 106) 110),(R (R Z5715 u36 36) u96 96),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3263 127),(R Z7353 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4418 u26 26),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1516,Z5056,Z1516,Z1516⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z5915 u98 98),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3493,(R Z7695 u98 98),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z633 15),(R Z4588 u36 36),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1867 u98 98),(R (R Z5443 u87 87) u96 96),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u86 Z2789 86),(R Z6537 u98 98),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3688⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R Z4804 u72 72) u87 87),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z2034,(R Z5557 u26 26),Z2034,Z2034⟩,⟨Z3073,(R (R Z6847 u98 98) u122 122),Z3073,Z3073⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4154,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1364,(R Z4971 u26 26),Z1364,Z1364⟩,⟨Z2401,(R (R Z5750 u96 96) u120 120),Z2401,Z2401⟩,⟨Z3318,Z7437,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z414 1),(R Z4458 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5111 u26 26),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z6023,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3539,(R Z7745 u98 98),Z3539,Z3539⟩⟩,⟨⟨(R Z693 u46 46),Z4680,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1911,(R Z5475 u87 87),Z1911,Z1911⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6563 u98 98),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3739⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4825 u26 26) u72 72),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z5588 u36 36),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u63 Z3125 63),(R Z6972 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z3974 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4030 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,(R (R Z4860 u36 36) u72 72),Z1141,Z1141⟩,⟨(R u108 Z2273 108),Z5630,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3190,Z7020,Z3190,Z3190⟩⟩,⟨⟨(R u65 Z233 65),(R Z4340 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1428 84),(R Z5004 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2510 49),(R (R Z5786 u36 36) u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,(R (R Z7596 u98 98) u122 122),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4515 u36 36) u96 96),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1735 u36 36),(R Z5148 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2705 49),(R (R Z6148 u74 74) u105 105),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3614⟩,⟨⟨(R u79 Z744 79),(R Z4733 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u110 Z1952 110),(R Z5519 u26 26),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u49 Z2930 49),(R Z6708 u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4078 u96 96),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1265,(R Z4899 u72 72),Z1265,Z1265⟩,⟨(R Z2316 u46 46),Z5676,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3242 63),(R Z7150 u74 74),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4386 u26 26),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1471,Z5024,Z1471,Z1471⟩,⟨(R u113 Z2537 113),Z5834,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,(R Z7650 u98 98),Z3451,Z3451⟩⟩,⟨⟨(R Z590 u44 44),(R Z4552 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1812,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1812,Z1812⟩,⟨Z2753,(R Z6445 u122 122),Z2753,Z2753⟩,Z3647⟩,⟨⟨(R u15 Z766 15),(R Z4756 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2006,(R (R Z5541 u26 26) u96 96),Z2006,Z2006⟩,⟨(R u63 Z3031 63),Z6807,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4130 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u122 122),(R Z4954 u87 87),(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R (R Z1340 u74 74) u82 82) u122 122)⟩,⟨(R u110 Z2384 110),(R Z5721 u96 96),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u63 Z3267 63),(R Z7360 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z354,(R Z4426 u96 96),Z354,Z354⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5092 u36 36) u87 87),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2594,Z5988,Z2594,Z2594⟩,⟨Z3500,Z7710,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z646 79),Z4600,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1879,(R Z5452 u87 87),Z1879,Z1879⟩,⟨(R Z2800 u120 120),(R Z6541 u98 98),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3697⟩,⟨⟨Z935,(R (R Z4811 u72 72) u87 87),Z935,Z935⟩,⟨Z2044,(R (R Z5574 u26 26) u120 120),Z2044,Z2044⟩,⟨Z3084,(R (R Z6891 u74 74) u98 98),Z3084,Z3084⟩,Z3885⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4172,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1389,Z4979,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5757 u36 36),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3323,(R Z7450 u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z424 1),(R Z4470 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5116 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R Z6032 u74 74),Z2645,Z2645⟩,⟨Z3553,(R Z7751 u98 98),Z3553,Z3553⟩⟩,⟨⟨(R u110 Z712 110),Z4688,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1922,(R Z5479 u87 87),Z1922,Z1922⟩,⟨Z2870,(R (R Z6568 u98 98) u122 122),Z2870,Z2870⟩,Z3760⟩,⟨⟨Z1037,(R Z4834 u72 72),Z1037,Z1037⟩,⟨Z2096,(R Z5599 u96 96),Z2096,Z2096⟩,⟨(R u63 Z3136 63),(R Z6982 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R Z3990 u72 72) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4000 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1057 86),(R Z4845 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2108 u42 42),(R (R Z5605 u96 96) u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3153 127),(R Z6991 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z194,Z4186,Z194,Z194⟩,⟨Z1400,Z4986,Z1400,Z1400⟩,⟨Z2454,(R (R Z5765 u36 36) u120 120),Z2454,Z2454⟩,⟨Z3335,Z7579,Z3335,Z3335⟩⟩,⟨⟨Z470,Z4482,Z470,Z470⟩,⟨(R Z1630 u24 24),(R Z5128 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6092,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3581,(R (R (R Z7758 u98 98) u105 105) u122 122),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z729 15),Z4706,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1928,(R (R Z5500 u87 87) u120 120),Z1928,Z1928⟩,⟨(R Z2883 u24 24),Z6604,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4042 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1153 u24 24),(R Z4868 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5652,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R Z3201 u46 46),(R (R Z7072 u74 74) u98 98),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z247,(R Z4356 u87 87),Z247,Z247⟩,⟨(R u84 Z1440 84),(R Z5011 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5803,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3397,(R Z7632 u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z550 79),(R Z4530 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1785,Z5161,Z1785,Z1785⟩,⟨(R u49 Z2718 49),Z6248,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3619⟩,⟨⟨(R u79 Z750 79),(R (R Z4740 u72 72) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1966,(R (R Z5529 u26 26) u120 120),Z1966,Z1966⟩,⟨Z2976,Z6724,Z2976,Z2976⟩,Z3828⟩⟩,⟨⟨⟨Z88,Z4087,Z88,Z88⟩,⟨Z1274,(R Z4907 u26 26),Z1274,Z1274⟩,⟨(R u110 Z2331 110),Z5704,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3249 127),(R Z7331 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4402 u26 26),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1496,(R Z5033 u120 120),Z1496,Z1496⟩,⟨(R u49 Z2543 49),Z5858,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3463,Z7671,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z619 15),(R Z4574 u36 36),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u108 Z1849 108),(R (R Z5429 u26 26) u87 87),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2767,(R Z6456 u98 98),Z2767,Z2767⟩,Z3668⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z4765 u72 72) u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2025,(R (R (R Z5548 u26 26) u36 36) u120 120),Z2025,Z2025⟩,⟨(R u127 Z3051 127),(R Z6829 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1349,(R (R Z4963 u87 87) u120 120),Z1349,Z1349⟩,⟨(R u110 Z2389 110),(R Z5730 u96 96),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u63 Z3272 63),(R Z7413 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z376 u24 24),Z4436,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u86 Z1535 86),(R (R Z5099 u87 87) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2608 49),Z5995,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3519,Z7730,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z660 79),Z4618,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1894,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1894,Z1894⟩,⟨(R u63 Z2815 63),(R (R Z6548 u98 98) u105 105),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3716⟩,⟨⟨(R u84 Z951 84),(R (R Z4817 u26 26) u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2052 u36 36),(R (R Z5581 u26 26) u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z3096 u44 44),(R Z6922 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z3931 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z4008 u72 72) u96 96),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4853 u72 72) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u108 Z2223 108),(R Z5613 u36 36),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3164 127),(R Z6998 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4320 u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z4991 u96 96),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R Z2478 u46 46),(R Z5779 u36 36),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3352,(R Z7587 u122 122),Z3352,Z3352⟩⟩,⟨⟨Z512,Z4498,Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5136,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2682 84),(R Z6128 u74 74),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3591,Z7780,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z733 15),Z4716,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1936,(R (R Z5506 u87 87) u120 120),Z1936,Z1936⟩,⟨(R u49 Z2914 49),Z6644,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4052,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1247,(R Z4874 u72 72),Z1247,Z1247⟩,⟨(R u108 Z2285 108),(R (R Z5660 u96 96) u120 120),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3225 u122 122),(R (R Z7118 u74 74) u98 98),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z260,(R Z4366 u87 87),Z260,Z260⟩,⟨Z1455,(R Z5016 u36 36),Z1455,Z1455⟩,⟨(R u113 Z2529 113),Z5812,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,Z7640,Z3417,Z3417⟩⟩,⟨⟨Z565,(R Z4538 u96 96),Z565,Z565⟩,⟨(R Z1789 u36 36),Z5168,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),Z6260,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3635⟩,⟨⟨(R u15 Z759 15),(R Z4746 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1978,(R (R Z5533 u26 26) u96 96),Z1978,Z1978⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6735 u74 74),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4104,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1286,(R Z4911 u36 36),Z1286,Z1286⟩,⟨(R u110 Z2377 110),(R (R Z5712 u36 36) u96 96),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3254 127),Z7344,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4410 u26 26) u120 120),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1503,(R Z5051 u120 120),Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R Z5870 u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,(R Z7690 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z630 15),(R Z4584 u36 36),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u108 Z1861 108),(R Z5439 u87 87),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2778 u22 22),(R Z6534 u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3680⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R Z4801 u72 72) u87 87),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2030,(R Z5554 u26 26),Z2030,Z2030⟩,⟨(R u127 Z3063 127),(R Z6841 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3878⟩⟩,⟨⟨⟨Z152,(R Z4146 u96 96),Z152,Z152⟩,⟨Z1356,(R (R Z4968 u26 26) u96 96),Z1356,Z1356⟩,⟨(R u110 (R u106 Z2393 106) 110),(R (R Z5747 u96 96) u120 120),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u127 Z3293 127),Z7431,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z406,Z4452,Z406,Z406⟩,⟨(R Z1549 u96 96),(R (R Z5104 u26 26) u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2622 113),(R Z6007 u105 105),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3525,(R Z7739 u98 98),Z3525,Z3525⟩⟩,⟨⟨Z682,(R Z4638 u120 120),Z682,Z682⟩,⟨Z1900,(R (R Z5469 u36 36) u87 87),Z1900,Z1900⟩,⟨(R u63 Z2826 63),(R Z6560 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3724⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4822 u26 26) u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2077 u120 120),(R (R Z5585 u26 26) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u108 Z3116 108),Z6960,(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4020 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4857 u72 72) u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5621,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3177,Z7009,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4327 u87 87) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1422 84),Z5001,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u110 (R u108 Z2493 108) 110),(R (R Z5783 u36 36) u120 120),(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,⟨Z3372,(R (R Z7591 u98 98) u105 105),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z519 15),Z4508,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5145 u96 96) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2694 u120 120),(R Z6136 u74 74),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3602,Z7830,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z741 15),(R Z4726 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1945 u46 46),(R (R Z5510 u26 26) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u49 Z2926 49),Z6703,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4070,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z4882 u72 72),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2313,(R (R Z5669 u36 36) u120 120),Z2313,Z2313⟩,⟨(R u63 Z3237 63),(R (R Z7134 u74 74) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4378 u26 26) u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1466,(R Z5020 u36 36),Z1466,Z1466⟩,⟨(R u113 Z2534 113),Z5824,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,(R Z7645 u98 98),Z3434,Z3434⟩⟩,⟨⟨Z579,(R Z4546 u96 96),Z579,Z579⟩,⟨Z1798,(R Z5191 u120 120),Z1798,Z1798⟩,⟨(R u113 Z2744 113),Z6407,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3642⟩,⟨⟨(R u15 Z763 15),(R Z4750 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2001,(R (R Z5538 u26 26) u96 96),Z2001,Z2001⟩,⟨(R u63 Z3023 63),Z6770,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4116,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1336 u82 82) u122 122),Z4920,(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨(R u110 (R u106 Z2381 106) 110),(R (R Z5716 u36 36) u96 96),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3264,(R Z7354 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z320 15),(R Z4419 u26 26),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5088 u26 26) u87 87),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5956,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3495,(R (R Z7696 u98 98) u122 122),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z634 15),Z4590,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1871,(R Z5445 u87 87),Z1871,Z1871⟩,⟨(R u86 Z2797 86),(R Z6538 u98 98),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3690⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R Z4808 u72 72) u87 87),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z2038,(R Z5558 u26 26),Z2038,Z2038⟩,⟨Z3075,Z6861,Z3075,Z3075⟩,Z3882⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4158,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1366,(R Z4975 u26 26),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5751 u96 96) u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,(R Z7444 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z415 1),Z4462,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5112 u26 26) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z6024,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3540,(R Z7746 u98 98),Z3540,Z3540⟩⟩,⟨⟨(R Z694 u46 46),(R Z4682 u120 120),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1918,(R Z5476 u87 87),Z1918,Z1918⟩,⟨Z2860,(R Z6564 u98 98),Z2860,Z2860⟩,Z3756⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4827 u72 72) u96 96),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R Z2081 u72 72) u120 120),Z5589,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u63 Z3126 63),Z6975,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z3976 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4032 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1142,(R (R Z4864 u36 36) u72 72),Z1142,Z1142⟩,⟨(R u108 Z2274 108),Z5643,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3192,(R Z7021 u122 122),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z237 65),(R Z4348 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z1429 84),(R Z5007 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2511 49),(R (R Z5787 u36 36) u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,(R Z7604 u122 122),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z531 15),(R Z4518 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5153 u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2706 49),(R Z6159 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3615⟩,⟨⟨(R u79 Z745 79),(R (R Z4736 u72 72) u87 87),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u110 Z1958 110),(R (R Z5521 u26 26) u96 96),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u49 Z2932 49),(R Z6713 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4079 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1267,(R Z4900 u72 72),Z1267,Z1267⟩,⟨(R Z2318 u46 46),(R Z5677 u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3243 63),(R Z7156 u74 74),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4390 u26 26),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1473,Z5025,Z1473,Z1473⟩,⟨(R u113 Z2538 113),(R Z5835 u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R (R Z7651 u98 98) u122 122),Z3452,Z3452⟩⟩,⟨⟨(R u108 Z600 108),(R Z4556 u36 36),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1813,(R (R (R Z5421 u26 26) u36 36) u87 87),Z1813,Z1813⟩,⟨Z2755,(R Z6447 u122 122),Z2755,Z2755⟩,Z3649⟩,⟨⟨(R u15 Z767 15),(R (R Z4757 u72 72) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2007,(R (R Z5542 u26 26) u36 36),Z2007,Z2007⟩,⟨(R u63 Z3036 63),(R Z6808 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4132 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1341,(R (R Z4955 u87 87) u96 96),Z1341,Z1341⟩,⟨(R u110 (R u106 Z2385 106) 110),(R (R Z5722 u96 96) u120 120),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u63 Z3268 63),(R (R Z7361 u98 98) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z357,(R Z4428 u96 96),Z357,Z357⟩,⟨(R u86 Z1531 86),(R Z5093 u87 87),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u49 Z2595 49),(R Z5989 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3501,(R Z7711 u122 122),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z647 79),Z4606,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1885,(R Z5453 u87 87),Z1885,Z1885⟩,⟨Z2806,(R Z6542 u98 98),Z2806,Z2806⟩,Z3699⟩,⟨⟨Z936,(R (R Z4812 u72 72) u87 87),Z936,Z936⟩,⟨Z2045,(R Z5577 u26 26),Z2045,Z2045⟩,⟨Z3086,(R Z6893 u74 74),Z3086,Z3086⟩,Z3886⟩⟩,⟨⟨⟨Z182,Z4174,Z182,Z182⟩,⟨Z1390,(R Z4980 u96 96),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5758 u36 36) u120 120),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,(R Z7451 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z426 1),(R Z4472 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1619,(R Z5117 u36 36),Z1619,Z1619⟩,⟨Z2647,(R Z6062 u98 98),Z2647,Z2647⟩,⟨Z3559,(R Z7752 u98 98),Z3559,Z3559⟩⟩,⟨⟨(R u110 Z717 110),Z4690,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1923,(R Z5480 u87 87),Z1923,Z1923⟩,⟨Z2871,(R Z6579 u105 105),Z2871,Z2871⟩,Z3761⟩,⟨⟨Z1038,(R Z4836 u72 72),Z1038,Z1038⟩,⟨Z2099,(R Z5600 u96 96),Z2099,Z2099⟩,⟨(R u63 Z3137 63),Z6984,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z3992 u72 72) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4002 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1058 86),(R Z4848 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2205,(R Z5606 u96 96),Z2205,Z2205⟩,⟨(R u127 Z3154 127),(R Z6992 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4314 u26 26) u87 87),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1401,Z4987,Z1401,Z1401⟩,⟨(R (R Z2475 u44 44) u46 46),(R Z5774 u36 36),(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨Z3341,Z7581,Z3341,Z3341⟩⟩,⟨⟨(R Z480 u26 26),Z4490,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1631 u24 24),Z5129,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6095,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3582,(R Z7766 u98 98),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z730 15),(R Z4710 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1930,(R (R Z5503 u87 87) u120 120),Z1930,Z1930⟩,⟨(R Z2884 u24 24),Z6619,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4044 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1154 u24 24),(R Z4870 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5653 u36 36) u96 96),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u110 Z3211 110),(R (R Z7097 u74 74) u98 98),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z249,(R (R Z4358 u87 87) u120 120),Z249,Z249⟩,⟨(R Z1443 u96 96),(R Z5012 u36 36),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2525 113),(R Z5804 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3399,(R Z7633 u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z555 79),(R Z4532 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1786 u36 36),(R Z5162 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),Z6251,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3620⟩,⟨⟨(R u79 Z751 79),(R (R Z4741 u36 36) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 Z1970 110),(R Z5530 u26 26),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R Z2987 u26 26),Z6729,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4088,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1277,Z4908,Z1277,Z1277⟩,⟨(R Z2347 u105 105),(R Z5706 u120 120),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u127 Z3250 127),Z7332,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4404 u26 26),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1497,Z5034,Z1497,Z1497⟩,⟨(R u49 Z2544 49),Z5859,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3464,Z7685,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z620 15),(R Z4576 u36 36),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1851,(R (R Z5430 u26 26) u87 87),Z1851,Z1851⟩,⟨(R Z2775 u22 22),Z6460,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3670⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4767 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2027,(R (R Z5549 u26 26) u36 36),Z2027,Z2027⟩,⟨(R u127 Z3056 127),Z6837,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3873⟩⟩,⟨⟨⟨Z139,Z4140,Z139,Z139⟩,⟨Z1350,(R Z4964 u87 87),Z1350,Z1350⟩,⟨(R u110 Z2390 110),(R Z5739 u96 96),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u63 Z3273 63),(R Z7422 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z377 u24 24),Z4438,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u86 Z1543 86),(R Z5100 u87 87),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2609 49),Z5996,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3521,(R Z7733 u98 98),Z3521,Z3521⟩⟩,⟨⟨Z671,Z4630,Z671,Z671⟩,⟨Z1896,(R (R Z5462 u87 87) u96 96),Z1896,Z1896⟩,⟨(R u63 Z2820 63),(R Z6557 u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3719⟩,⟨⟨(R u84 Z952 84),(R (R Z4818 u26 26) u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2057,(R Z5582 u26 26),Z2057,Z2057⟩,⟨(R Z3097 u44 44),Z6925,(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4012 u36 36) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4854 u72 72) u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u108 Z2224 108),(R (R Z5614 u36 36) u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3165 127),(R Z6999 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4322 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z4992 u36 36),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R Z2479 u44 44),(R (R Z5780 u36 36) u120 120),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3353,(R Z7588 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z513 15),Z4500,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5138 u36 36) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2683 84),(R (R Z6130 u74 74) u98 98),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3594,Z7800,Z3594,Z3594⟩⟩,⟨⟨(R u15 Z734 15),Z4718,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1937,(R (R Z5507 u87 87) u120 120),Z1937,Z1937⟩,⟨(R u49 Z2917 49),(R Z6663 u105 105),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4062 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1248,(R Z4879 u72 72),Z1248,Z1248⟩,⟨(R u108 Z2287 108),(R Z5661 u96 96),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3233 63),(R (R Z7128 u74 74) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z262,(R Z4370 u26 26),Z262,Z262⟩,⟨Z1456,(R Z5017 u36 36),Z1456,Z1456⟩,⟨(R u113 Z2530 113),Z5813,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,Z7641,Z3418,Z3418⟩⟩,⟨⟨Z567,(R Z4540 u96 96),Z567,Z567⟩,⟨Z1791,(R Z5169 u120 120),Z1791,Z1791⟩,⟨(R u113 Z2738 113),(R Z6272 u105 105),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3637⟩,⟨⟨(R u15 Z760 15),(R Z4747 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1980,(R (R Z5534 u26 26) u96 96),Z1980,Z1980⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6736 u74 74),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4108,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1287,Z4912,Z1287,Z1287⟩,⟨(R u110 Z2378 110),(R (R Z5713 u36 36) u96 96),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3257 127),Z7346,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4412 u26 26) u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1504,Z5052,Z1504,Z1504⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z5872 u120 120),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3489,(R (R Z7691 u98 98) u105 105),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z631 15),(R Z4586 u36 36),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u108 Z1862 108),(R (R Z5440 u87 87) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2779 u22 22),(R Z6535 u98 98),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3684⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R Z4802 u72 72) u87 87) u96 96),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2032,(R Z5555 u26 26),Z2032,Z2032⟩,⟨Z3068,(R Z6845 u98 98),Z3068,Z3068⟩,Z3879⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4148 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1357,(R (R Z4969 u26 26) u36 36),Z1357,Z1357⟩,⟨(R u110 Z2394 110),(R Z5748 u96 96),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7432,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4454,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1553,(R (R Z5105 u26 26) u36 36),Z1553,Z1553⟩,⟨(R u113 Z2623 113),(R Z6008 u105 105),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,(R Z7741 u98 98),Z3536,Z3536⟩⟩,⟨⟨Z688,Z4646,Z688,Z688⟩,⟨Z1901,(R (R Z5471 u36 36) u87 87),Z1901,Z1901⟩,⟨(R u127 Z2846 127),(R Z6561 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3733⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2078 u72 72),(R Z5586 u26 26),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R Z3119 u122 122),(R Z6961 u98 98),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z3963 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4026 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4858 u72 72) u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5622 u120 120),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3182,Z7014,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4328 u87 87) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1423,(R (R Z5002 u36 36) u96 96),Z1423,Z1423⟩,⟨(R u110 Z2495 110),(R Z5784 u36 36),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3373,(R Z7594 u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z524 15),Z4510,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5146 u96 96),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2700,(R Z6140 u74 74),Z2700,Z2700⟩,⟨Z3603,(R Z7832 u122 122),Z3603,Z3603⟩⟩,⟨⟨(R u79 Z742 79),Z4730,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1948 u46 46),(R (R Z5511 u26 26) u36 36),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u49 Z2927 49),Z6704,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4072,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1262,(R Z4894 u72 72),Z1262,Z1262⟩,⟨Z2314,(R Z5670 u36 36),Z2314,Z2314⟩,⟨(R u63 Z3238 63),(R (R Z7135 u74 74) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4379 u26 26) u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1467,Z5021,Z1467,Z1467⟩,⟨(R u113 Z2535 113),(R Z5832 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3437,(R (R Z7646 u98 98) u105 105),Z3437,Z3437⟩⟩,⟨⟨Z582,(R Z4548 u96 96),Z582,Z582⟩,⟨Z1801,Z5192,Z1801,Z1801⟩,⟨(R u113 Z2745 113),(R Z6410 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3644⟩,⟨⟨(R u15 Z764 15),(R (R Z4753 u72 72) u87 87),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2002,(R (R (R Z5539 u26 26) u96 96) u120 120),Z2002,Z2002⟩,⟨(R u63 Z3024 63),Z6782,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4118,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R Z4952 u26 26) u87 87),(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R (R Z1338 u74 74) u82 82) u122 122)⟩,⟨(R u110 Z2382 110),(R Z5719 u96 96),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u63 Z3265 63),(R Z7355 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4420 u26 26),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5090 u87 87),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2568 113),(R Z5960 u74 74),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3496,Z7697,Z3496,Z3496⟩⟩,⟨⟨Z643,Z4592,Z643,Z643⟩,⟨Z1873,(R Z5450 u87 87),Z1873,Z1873⟩,⟨(R u86 Z2798 86),(R Z6539 u98 98),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3691⟩,⟨⟨Z917,(R (R Z4809 u72 72) u87 87),Z917,Z917⟩,⟨Z2039,(R Z5562 u26 26),Z2039,Z2039⟩,⟨Z3080,Z6867,Z3080,Z3080⟩,Z3883⟩⟩,⟨⟨⟨Z176,Z4168,Z176,Z176⟩,⟨Z1370,(R (R Z4976 u26 26) u120 120),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5752 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z7445 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z420 1),Z4464,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5113 u26 26),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6028 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,(R (R Z7747 u98 98) u122 122),Z3542,Z3542⟩⟩,⟨⟨(R Z695 u46 46),(R Z4684 u120 120),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1919,(R Z5477 u87 87),Z1919,Z1919⟩,⟨Z2862,(R (R Z6566 u98 98) u122 122),Z2862,Z2862⟩,Z3758⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4828 u36 36) u72 72),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5596,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u63 Z3127 63),Z6979,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4034 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1145,(R (R (R Z4865 u36 36) u72 72) u120 120),Z1145,Z1145⟩,⟨(R u108 Z2276 108),(R Z5647 u120 120),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3195,Z7034,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z238 65),(R Z4352 u87 87),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1430,(R Z5008 u96 96),Z1430,Z1430⟩,⟨(R u49 Z2514 49),(R Z5788 u36 36),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,(R Z7611 u122 122),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z539 79),(R Z4519 u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1737 u42 42),(R (R Z5154 u36 36) u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2707 49),(R Z6164 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3616⟩,⟨⟨(R u79 Z746 79),(R (R Z4737 u26 26) u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u110 Z1959 110),(R (R Z5522 u26 26) u36 36),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u113 Z2953 113),Z6718,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4080 u96 96),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1268,(R (R Z4901 u72 72) u120 120),Z1268,Z1268⟩,⟨(R Z2319 u46 46),Z5678,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3244 63),(R Z7297 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4392 u26 26),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1490,(R Z5026 u120 120),Z1490,Z1490⟩,⟨(R u113 Z2540 113),(R Z5836 u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,Z7660,Z3456,Z3456⟩⟩,⟨⟨(R u108 Z609 108),(R Z4560 u36 36),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1814,(R (R Z5422 u26 26) u87 87),Z1814,Z1814⟩,⟨Z2756,Z6451,Z2756,Z2756⟩,Z3651⟩,⟨⟨(R u15 Z768 15),(R (R Z4758 u36 36) u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2015,(R (R Z5545 u26 26) u36 36),Z2015,Z2015⟩,⟨(R u63 Z3037 63),Z6816,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4134 u26 26),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1343,(R (R Z4956 u36 36) u87 87),Z1343,Z1343⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z5723 u96 96),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u63 Z3269 63),Z7363,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z364,(R Z4430 u36 36),Z364,Z364⟩,⟨Z1532,(R Z5096 u87 87),Z1532,Z1532⟩,⟨(R u49 Z2597 49),(R Z5990 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,Z7715,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z656 79),Z4608,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1886,(R (R (R Z5454 u36 36) u87 87) u96 96),Z1886,Z1886⟩,⟨(R u63 Z2808 63),(R Z6544 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3701⟩,⟨⟨Z937,(R (R Z4814 u26 26) u72 72),Z937,Z937⟩,⟨Z2046,(R (R Z5578 u26 26) u120 120),Z2046,Z2046⟩,⟨(R Z3092 u44 44),(R Z6898 u74 74),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z3895 u72 72)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4176,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1392,(R Z4981 u36 36),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5759 u36 36),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,(R (R Z7452 u98 98) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z446 65),(R Z4474 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1627 u24 24),Z5118,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2652,(R Z6063 u98 98),Z2652,Z2652⟩,⟨Z3572,(R (R Z7753 u98 98) u122 122),Z3572,Z3572⟩⟩,⟨⟨(R Z718 u74 74),Z4696,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1924,(R Z5495 u87 87),Z1924,Z1924⟩,⟨Z2873,(R Z6580 u105 105),Z2873,Z2873⟩,Z3762⟩,⟨⟨(R (R Z1044 u17 17) u22 22),(R (R Z4838 u72 72) u96 96),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z2104 u42 42),(R Z5602 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3140 63),Z6985,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z3994 u26 26) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24054 ok24054)
