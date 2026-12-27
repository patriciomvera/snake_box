import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s29616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 57349) (lf 57349)) (node (lf 8117414157133615890572) (lf 102264782405656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 40136939708425) (lf 138552693194836) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 127556905664586) (lf 15772246187) (lf 15772246187))) (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 138548935098396) (lf 1384489) (lf 1384489)) (node (lf 133605361377491) (lf 8117414143935113560072) (lf 133605361377491) (lf 133605361377491)) (lf 139104664576213)) (node (node (lf 11745239183) (lf 1008913530189774888) (lf 11745239183) (lf 11745239183)) (node (lf 1548467) (lf 1116998268757737516) (lf 1548467) (lf 1548467)) (node (lf 1126020317460381850) (lf 103364025614356) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 68727329366109)) (node (node (lf 10268893331) (lf 1117009268907638868) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311917) (lf 9298059835337991585850) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693605) (lf 8707628905994274553894) (lf 7315693605) (lf 7315693605)) (lf 3227907))) (node (node (node (lf 1204363) (lf 3244363) (lf 1204363) (lf 1204363)) (node (lf 2214830105) (lf 8265096191712208519192) (lf 2214830105) (lf 2214830105)) (node (lf 127556839325832) (lf 9298167936022699835476) (lf 127556839325832) (lf 127556839325832)) (node (lf 138554371817700) (lf 103366038880306) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 6198790635083801870468) (lf 3441023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 7379481348182792060968) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51132995510293) (lf 115457848393736) (lf 51132995510293) (lf 51132995510293)) (lf 8121147495)) (node (node (lf 87970662170764) (lf 900827140072210486) (lf 87970662170764) (lf 87970662170764)) (node (lf 1098981675118133396) (lf 16643981356) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 121510733455517) (lf 8707754996888236507156) (lf 121510733455517) (lf 121510733455517)) (lf 141304224719069)) (node (node (lf 1261025489527668744) (lf 85771570872336) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 175930450911292) (lf 8043681241621995257920) (lf 175930450911292) (lf 175930450911292)) (node (lf 7047274567) (lf 134151559610406) (lf 7047274567) (lf 7047274567)) (lf 3326229))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 12953329809) (lf 7822203199355556839452) (lf 12953329809) (lf 12953329809)) (node (lf 61028197523471) (lf 6567707497755597504520) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584211053) (lf 115461874925636) (lf 7584211053) (lf 7584211053))) (node (node (lf 11476787339) (lf 756694357796782104) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723179) (lf 900812291967615016) (lf 59927477723179) (lf 59927477723179)) (node (lf 1098999269653364884) (lf 97865930522636) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 13872528070710259515496)) (node (node (lf 14161240211) (lf 107215269527616) (lf 14161240211) (lf 14161240211)) (node (lf 12282306713) (lf 7822320302841473335342) (lf 12282306713) (lf 12282306713)) (node (lf 15101296800) (lf 93469494558756) (lf 15101296800) (lf 15101296800)) (lf 1007735)) (node (node (lf 14698111115) (lf 79172353753104) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910847266882) (lf 9150593972437638709312) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 66528037642341) (lf 8707908131370195288106) (lf 66528037642341) (lf 66528037642341)) (lf 3260709))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 10773348923200854310916) (lf 8265006121918684200988) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6510157841) (lf 93467615510536) (lf 6510157841) (lf 6510157841)) (node (lf 16443662515) (lf 134153707094086) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720901) (lf 954870333855924252) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384938639) (lf 900819985864507436) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794139) (lf 8707908114877520871436) (lf 1794139) (lf 1794139)) (lf 8389615675)) (node (node (lf 10537345173) (lf 15033720928) (lf 10537345173) (lf 10537345173)) (node (lf 103916399583387) (lf 123157516910646) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 8117450188125295378468) (lf 1892547) (lf 1892547)) (lf 8658034801)) (node (node (lf 121506572230805) (lf 136349106503696) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 8043735289215570313288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1049465172316979368) (lf 134153036005436) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3277107)))) (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 221207) (lf 109961363914776) (lf 221207) (lf 221207)) (node (lf 7047028805) (lf 123159932829786) (lf 7047028805) (lf 7047028805)) (node (lf 68726792478765) (lf 129756465823826) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 84122371432583) (lf 3187075) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112224777) (lf 9298167905236374257692) (lf 57727112224777) (lf 57727112224777)) (node (lf 8043744303020015894674) (lf 7305793433487435923464) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139104933028053)) (node (node (lf 11745222791) (lf 109962102112300) (lf 11745222791) (lf 11745222791)) (node (lf 12685041813) (lf 963880277192015916) (lf 12685041813) (lf 12685041813)) (node (lf 53332555816989) (lf 120956211920916) (lf 53332555816989) (lf 53332555816989)) (lf 114852675792889672658419804)) (node (node (lf 12282159251) (lf 1117010368419266646) (lf 12282159251) (lf 12282159251)) (node (lf 12953559227) (lf 136351925076026) (lf 12953559227) (lf 12953559227)) (node (lf 15906709733) (lf 1359910) (lf 15906709733) (lf 15906709733)) (lf 3211529))) (node (node (node (lf 1597587) (lf 3162451) (lf 1597587) (lf 1597587)) (node (lf 2214797329) (lf 6862945485923151052828) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519691862294538) (lf 5460866824533992112136) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211047) (lf 107764756545596) (lf 7584211047) (lf 7584211047))) (node (node (lf 7379454317793767399558) (lf 878287698908119056) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90068884532266470469812234) (lf 7379535391378320605224) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12544308438262509879316) (lf 127552476479496) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 7986667575)) (node (node (lf 1543675923) (lf 981891933365026870) (lf 1543675923) (lf 1543675923)) (node (lf 12282388647) (lf 116555749425196) (lf 12282388647) (lf 12282388647)) (node (lf 139103322218653) (lf 9002920916466635718676) (lf 139103322218653) (lf 139103322218653)) (lf 139104664527069)) (node (node (lf 720660063086346376) (lf 7822176171160722800656) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953559201) (lf 113262583201856) (lf 12953559201) (lf 12953559201)) (node (lf 16040927463) (lf 115460130095146) (lf 16040927463) (lf 16040927463)) (lf 3522841))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 303139) (lf 7379535384781250838556) (lf 303139) (lf 303139)) (node (lf 130855776895174) (lf 7748299118475156291592) (lf 130855776895174) (lf 130855776895174)) (node (lf 8657969257) (lf 127556503011396) (lf 8657969257) (lf 8657969257))) (node (node (lf 13624500363) (lf 13087473688) (lf 13624500363) (lf 13624500363)) (node (lf 59926403915789) (lf 117659019165736) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 1146892) (lf 1761367) (lf 1761367)) (lf 1693423836756623464)) (node (node (lf 46731190542357) (lf 954873085252239432) (lf 46731190542357) (lf 46731190542357)) (node (lf 2040001) (lf 7822347324439237607470) (lf 2040001) (lf 2040001)) (node (lf 876645) (lf 108862657576996) (lf 876645) (lf 876645)) (lf 2105595)) (node (node (lf 15944730714125) (lf 100065222246416) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940565910645915652) (lf 9298276011418640646208) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500509225) (lf 1458226) (lf 66527500509225) (lf 66527500509225)) (lf 3457321))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 7600959364060951412764) (lf 1368103) (lf 1368103)) (node (lf 1513271053890682896) (lf 103363220307976) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 16846315699) (lf 120960372670546) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771571798154) (lf 107212853608476) (lf 85771571798154) (lf 85771571798154)) (node (lf 130853629116558) (lf 12482723884) (lf 130853629116558) (lf 130853629116558)) (node (lf 12765696388745191309338) (lf 90169885884436) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 16980599003)) (node (node (lf 10537312389) (lf 16644595832) (lf 10537312389) (lf 10537312389)) (node (lf 1126003273486450858) (lf 1008906379606097974) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1925283) (lf 108862657576996) (lf 1925283) (lf 1925283)) (lf 8657969217)) (node (node (lf 121506840682645) (lf 7084252369413516525592) (lf 121506840682645) (lf 121506840682645)) (node (lf 113812943986823) (lf 9298113886230101524552) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925227) (lf 1605700) (lf 1925227) (lf 1925227)) (lf 3424567)))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1138821) (lf 1138821)) (node (lf 1319067) (lf 113259898847256) (lf 1319067) (lf 1319067)) (node (lf 128106595147973) (lf 136354475212896) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429734148749317144620) (lf 1933420) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 84122371432581) (lf 3416479) (lf 84122371432581) (lf 84122371432581)) (node (lf 92919941079177) (lf 864783491727196200) (lf 92919941079177) (lf 92919941079177)) (node (lf 1744981) (lf 8117450172732132589576) (lf 1744981) (lf 1744981)) (lf 16712114389)) (node (node (lf 1187857) (lf 119859854393388) (lf 1187857) (lf 1187857)) (node (lf 1548437) (lf 1117002666804314156) (lf 1548437) (lf 1548437)) (node (lf 68725987057749) (lf 97866467393556) (lf 68725987057749) (lf 68725987057749)) (lf 114852565098911132447113276)) (node (node (lf 14429905047) (lf 123156241973344) (lf 14429905047) (lf 14429905047)) (node (lf 139100906021021) (lf 9150566947541339553850) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443613413) (lf 134151559610406) (lf 16443613413) (lf 16443613413)) (lf 3260685))) (node (node (node (lf 1409359877) (lf 3342675) (lf 1409359877) (lf 1409359877)) (node (lf 6509830161) (lf 9297915703657241051164) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173398212802) (lf 7305541231908302716936) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110620845065368920025317422) (lf 127555966140476) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2885787659) (lf 927831143100301328) (lf 2885787659) (lf 2885787659)) (node (lf 1053944579064422562) (lf 105564391079976) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 134704470319301) (lf 8707908112678497615880) (lf 134704470319301) (lf 134704470319301)) (lf 16712130743)) (node (node (lf 5570453523) (lf 900822190994817082) (lf 5570453523) (lf 5570453523)) (node (lf 16577388711) (lf 1135030259721961516) (lf 16577388711) (lf 16577388711)) (node (lf 9298167940976811344028) (lf 129752305074196) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445872513900345131228)) (node (node (lf 6107389979) (lf 837748699420786704) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 123158187999296) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 129753781469226) (lf 16040911047) (lf 16040911047)) (lf 3490077))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 8264979100320919928860) (lf 1351843) (lf 1351843)) (node (lf 1071970524325265550) (lf 9002677715489687502856) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852679219) (lf 8707908145663846449220) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559941) (lf 1135014318682636312) (lf 15944059559941) (lf 15944059559941)) (node (lf 11068532865973856010252) (lf 138549740404776) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1540295949585793046) (lf 134149814779916) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 16712130793)) (node (node (lf 10182981046450943836164) (lf 1117002671837872200) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1116998272919339160) (lf 9298113871936450363438) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 106994141370981130044981282) (lf 120957285662756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2056431)) (node (node (lf 51131384569877) (lf 105562780467216) (lf 51131384569877) (lf 51131384569877)) (node (lf 125908377182341) (lf 119860189937736) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835915945) (lf 107764756545596) (lf 136904835915945) (lf 136904835915945)) (lf 3375405))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218610196615) (lf 9298059818845317169180) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438002440724053245970) (lf 115457848393736) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 9003002015344788996178) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154255887) (lf 864783498371137576) (lf 3154255887) (lf 3154255887)) (node (lf 11289920813158002606098) (lf 102262098051116) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139083) (lf 91269397528596) (lf 138003542139083) (lf 138003542139083)) (lf 16846250203)) (node (node (lf 7822122132367603810436) (lf 113260637323342) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548349) (lf 7600923351756606799930) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 120957285662756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17249050817)) (node (node (lf 121506572181645) (lf 92369177608216) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489772093634) (lf 13825343566) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 134153572876356) (lf 7181262891) (lf 7181262891)) (lf 3440955)))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 1138823) (lf 1138823)) (node (lf 1269903) (lf 123155503644696) (lf 1269903) (lf 1269903)) (node (lf 127556839325892) (lf 138555109113976) (lf 127556839325892) (lf 127556839325892)) (node (lf 138554371817700) (lf 134155183489116) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342749833) (lf 1008898681950535720) (lf 11342749833) (lf 11342749833)) (node (lf 64327135158341) (lf 7748524298456525225992) (lf 64327135158341) (lf 64327135158341)) (lf 16443547861)) (node (node (lf 88520417976457) (lf 11678277678) (lf 88520417976457) (lf 88520417976457)) (node (lf 2007189) (lf 14362001452) (lf 2007189) (lf 2007189)) (node (lf 123709890978005) (lf 8117450179329202356244) (lf 123709890978005) (lf 123709890978005)) (lf 139105067180253)) (node (node (lf 10330320810210796666888) (lf 1135043458626453624) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16980091037) (lf 109964048269376) (lf 16980091037) (lf 16980091037)) (node (lf 16443547813) (lf 9002893904764476096550) (lf 16443547813) (lf 16443547813)) (lf 3178773))) (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 12953329821) (lf 954848888547016732) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 8117197971152999383048) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 7748524331441874059332) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 89619862257680) (lf 9597722763) (lf 9597722763)) (node (lf 33538124898341) (lf 109962437656616) (lf 33538124898341) (lf 33538124898341)) (node (lf 134705007206549) (lf 90169349013516) (lf 134705007206549) (lf 134705007206549)) (lf 16577781943)) (node (node (lf 14161191059) (lf 1008913531397734458) (lf 14161191059) (lf 14161191059)) (node (lf 1499305) (lf 7379535394676855488558) (lf 1499305) (lf 1499305)) (node (lf 1843297) (lf 9003074038853966594068) (lf 1843297) (lf 1843297)) (lf 9335178535360133824700)) (node (node (lf 14698127515) (lf 954842291477250064) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 954868681635692608) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 111062083518506) (lf 15503777959) (lf 15503777959)) (lf 3522847))) (node (node (node (lf 2617319431) (lf 3211625) (lf 2617319431) (lf 2617319431)) (node (lf 1351717) (lf 7379562406379015110684) (lf 1351717) (lf 1351717)) (node (lf 7584096335) (lf 91268592222216) (lf 7584096335) (lf 7584096335)) (node (lf 7718199347) (lf 8117513257211776352326) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887652997286160605194) (lf 900827138327379996) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1360147563759845390) (lf 954855487496159272) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 118211594469526) (lf 8117513225325939146764) (lf 118211594469526) (lf 118211594469526)) (lf 17249018089)) (node (node (lf 10537312403) (lf 14228676692) (lf 10537312403) (lf 10537312403)) (node (lf 67623924949035) (lf 109963377180726) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 8707709969688055742500) (lf 1876163) (lf 1876163)) (lf 8658067577)) (node (node (lf 85837127663781805736280076) (lf 116557896908816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412670170696942895236) (lf 138551887888456) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474212521) (lf 1540156) (lf 128108474212521) (lf 128108474212521)) (lf 3408175))) (node (node (node (lf 40133852274697) (lf 3309941) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707362447522) (lf 119857237147676) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605092925651) (lf 129751499767816) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936101522781798484) (lf 129757942218856) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5301723143) (lf 954870334661230632) (lf 5301723143) (lf 5301723143)) (node (lf 16308953267) (lf 927847081589604396) (lf 16308953267) (lf 16308953267)) (node (lf 1126020867820241098) (lf 93468420816916) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 2072701)) (node (node (lf 3691175955) (lf 963886881576763476) (lf 3691175955) (lf 3691175955)) (node (lf 33539064438813) (lf 109963645616186) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258181) (lf 8707908128071660404772) (lf 7047258181) (lf 7047258181)) (lf 1157563659344150720)) (node (node (lf 8117288054694580748428) (lf 83570400264216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 119860995244116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 127556637229126) (lf 15906726059) (lf 15906726059)) (lf 3350935))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 90117) (lf 90117)) (node (lf 270363) (lf 105563317338136) (lf 270363) (lf 270363)) (node (lf 7047028807) (lf 119861129461846) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023324234301610) (lf 1720402) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 927827292662120476) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410953375891) (lf 8560136001704948105224) (lf 120410953375891) (lf 120410953375891)) (lf 16980549875)) (node (node (lf 13892722831) (lf 92369916395560) (lf 13892722831) (lf 13892722831)) (node (lf 1466533) (lf 1135012667535654956) (lf 1466533) (lf 1466533)) (node (lf 1810525) (lf 107762072190996) (lf 1810525) (lf 1810525)) (lf 68727329366077)) (node (node (lf 10268893319) (lf 1135023667417153620) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311901) (lf 116560715481146) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 97867675353126) (lf 7852564549) (lf 7852564549)) (lf 3260675))) (node (node (node (lf 1335435) (lf 3342667) (lf 1335435) (lf 1335435)) (node (lf 2214830097) (lf 9298113859841822457880) (lf 2214830097) (lf 2214830097)) (node (lf 127556839309448) (lf 1117009263874408532) (lf 127556839309448) (lf 127556839309448)) (node (lf 16913375460) (lf 107764085456946) (lf 16913375460) (lf 16913375460))) (node (node (lf 7379382255801213173892) (lf 3506559) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 7822203205952626606120) (lf 1400875) (lf 1400875)) (node (lf 64327672045589) (lf 8117513223126915891208) (lf 64327672045589) (lf 64327672045589)) (lf 8121147479)) (node (node (lf 87970662170760) (lf 13087719478) (lf 87970662170760) (lf 87970662170760)) (node (lf 1499191) (lf 16912449580) (lf 1499191) (lf 1499191)) (node (lf 139103053766813) (lf 7748542319452104507412) (lf 139103053766813) (lf 139103053766813)) (lf 141304224653533)) (node (node (lf 10268893321) (lf 756683905188560912) (lf 10268893321) (lf 10268893321)) (node (lf 1441222253865304096) (lf 8265042170506912530496) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 7047274535) (lf 103365502009386) (lf 7047274535) (lf 7047274535)) (lf 3375385))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 15100813457) (lf 100066027552796) (lf 15100813457) (lf 15100813457)) (node (lf 12322920480632667160590) (lf 6936642379230459625480) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211049) (lf 8117513256112264724548) (lf 7584211049) (lf 7584211049))) (node (node (lf 13624270987) (lf 878304192119652376) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 9298059825442386935848) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098995421161226388) (lf 103363488743436) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 13872528070710259515496)) (node (node (lf 14161436819) (lf 13423108168) (lf 14161436819) (lf 14161436819)) (node (lf 16711606441) (lf 116559910174766) (lf 16711606441) (lf 16711606441)) (node (lf 140752589652128) (lf 97867541135396) (lf 140752589652128) (lf 140752589652128)) (lf 1007727)) (node (node (lf 14698373275) (lf 1116971880478507024) (lf 14698373275) (lf 14698373275)) (node (lf 11953868501719538221060) (lf 9298167925027583557696) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66528037642313) (lf 103366038880306) (lf 66528037642313) (lf 66528037642313)) (lf 3309861))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 11342749829) (lf 864776897878818844) (lf 11342749829) (lf 11342749829)) (node (lf 7583899665) (lf 8117333079141820743688) (lf 7583899665) (lf 7583899665)) (node (lf 16577880275) (lf 115462277578826) (lf 16577880275) (lf 16577880275))) (node (node (lf 702640716170477700) (lf 963877533110681628) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 96218677297294) (lf 12214255660) (lf 96218677297294) (lf 96218677297294)) (node (lf 51133398278219) (lf 90169885884436) (lf 51133398278219) (lf 51133398278219)) (lf 8255135803)) (node (node (lf 117108525703317) (lf 15033983072) (lf 117108525703317) (lf 117108525703317)) (node (lf 138001394393259) (lf 12214730806) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 8560172045895129923620) (lf 1892515) (lf 1892515)) (lf 8658034785)) (node (node (lf 103914386186381) (lf 8265096187314162008080) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821732469624815622) (lf 8265096218100487585864) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150634525732254580904) (lf 108864805060676) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309875)))) (node (node (node (node (lf 155659) (lf 3195205) (lf 155659) (lf 155659)) (node (lf 221199) (lf 7600959361861928157208) (lf 221199) (lf 221199)) (node (lf 4899512329) (lf 14630649946) (lf 4899512329) (lf 4899512329)) (node (lf 62129722662957) (lf 134154512400466) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 92918464454791) (lf 3219847) (lf 92918464454791) (lf 92918464454791)) (node (lf 1333122667058085896) (lf 1116978477548830748) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8929188018558074372242) (lf 7453367386077380771848) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16980582645)) (node (node (lf 13892706439) (lf 109964249595948) (lf 13892706439) (lf 13892706439)) (node (lf 16443220147) (lf 981894675969933356) (lf 16443220147) (lf 16443220147)) (node (lf 68725718605909) (lf 127553281785876) (lf 68725718605909) (lf 68725718605909)) (lf 114852675792889672658419772)) (node (node (lf 14429642899) (lf 1135024766928781398) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472891) (lf 138550948364346) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443580645) (lf 120957419880486) (lf 16443580645) (lf 16443580645)) (lf 3293449))) (node (node (node (lf 7158066364012550996100) (lf 3227987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 7084306414808068325404) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 76974940848136) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 8707746011679214305340) (lf 7584211023) (lf 7584211023))) (node (node (lf 7379454317793767399556) (lf 107212047745040) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 102816082649227) (lf 102265856147496) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510330785989) (lf 129751499767816) (lf 121510330785989) (lf 121510330785989)) (lf 16712130803)) (node (node (lf 1812111379) (lf 1008913531129298998) (lf 1812111379) (lf 1812111379)) (node (lf 12282388631) (lf 1135023662652096556) (lf 12282388631) (lf 12282388631)) (node (lf 139103053717661) (lf 115458653700116) (lf 139103053717661) (lf 139103053717661)) (lf 139104664527037)) (node (node (lf 1269787) (lf 8264898028930557345808) (lf 1269787) (lf 1269787)) (node (lf 140750441906336) (lf 116561118134336) (lf 140750441906336) (lf 140750441906336)) (node (lf 16577798375) (lf 1392682) (lf 16577798375) (lf 16577798375)) (lf 3375389))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 319523) (lf 102265050841116) (lf 319523) (lf 319523)) (node (lf 113813011087502) (lf 81372987424776) (lf 113813011087502) (lf 113813011087502)) (node (lf 13577380161132323242088) (lf 129755526299716) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7453250302387237781643) (lf 954870333587488792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723149) (lf 123156577386536) (lf 59927477723149) (lf 59927477723149)) (node (lf 1540295949585891398) (lf 120955675049996) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 1693423836756607080)) (node (node (lf 10182728842672787832836) (lf 1008916278633300040) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1384601) (lf 8265096203806836424750) (lf 1384601) (lf 1384601)) (node (lf 942181) (lf 111061680865316) (lf 942181) (lf 942181)) (lf 2105591)) (node (node (lf 33537319477269) (lf 7379535378184181071888) (lf 33537319477269) (lf 33537319477269)) (node (lf 125908377215173) (lf 113263120072776) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807456308923179341512744) (lf 120958225186866) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162411))) (node (node (node (lf 11208417415) (lf 3441009) (lf 11208417415) (lf 11208417415)) (node (lf 30239724216359) (lf 7822320292945868685340) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 107761266884616) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 127557442535506) (lf 16309182643) (lf 16309182643))) (node (node (lf 85771370446980) (lf 1116999920441557020) (lf 85771370446980) (lf 85771370446980)) (node (lf 1071952929991475342) (lf 927843783054671916) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510733439179) (lf 8117306064141126238228) (lf 121510733439179) (lf 121510733439179)) (lf 16980598971)) (node (node (lf 117108525670533) (lf 16913031292) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126003273486450842) (lf 1116992771199991862) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1990851) (lf 111061680865316) (lf 1990851) (lf 1990851)) (lf 8657838145)) (node (node (lf 103914654638221) (lf 85772107743256) (lf 103914654638221) (lf 103914654638221)) (node (lf 127008023060679) (lf 9150593976835685220424) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 120959433146436) (lf 7449976939) (lf 7449976939)) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 1319063) (lf 116558433779736) (lf 1319063) (lf 1319063)) (node (lf 110514274869385) (lf 138553498501216) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314407980) (lf 1998964) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 92918464454789) (lf 3441021) (lf 92918464454789) (lf 92918464454789)) (node (lf 11342766217) (lf 900812289283031080) (lf 11342766217) (lf 11342766217)) (node (lf 51132995625029) (lf 8560172030501967134728) (lf 51132995625029) (lf 51132995625029)) (lf 139104664461525)) (node (node (lf 1140957193) (lf 13087146028) (lf 1140957193) (lf 1140957193)) (node (lf 2007229) (lf 1135017065582231596) (lf 2007229) (lf 2007229)) (node (lf 53332555767837) (lf 103364025614356) (lf 53332555767837) (lf 53332555767837)) (lf 114852675792886373586534460)) (node (node (lf 7896026202252887867526) (lf 123158389456992) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559197) (lf 1008908578629353530) (lf 12953559197) (lf 12953559197)) (node (lf 15906676933) (lf 9002857875967457067046) (lf 15906676933) (lf 15906676933)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 6510092321) (lf 900805692213264412) (lf 6510092321) (lf 6510092321)) (node (lf 981897982089117834) (lf 7453115184498247565320) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 129754989428796) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033271307) (lf 927848735286345744) (lf 5033271307) (lf 5033271307)) (node (lf 1053937981793255562) (lf 7822284270745919422504) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 117112149942421) (lf 9003074032256896827400) (lf 117112149942421) (lf 117112149942421)) (lf 16577880279)) (node (node (lf 10134659219) (lf 13087752250) (lf 10134659219) (lf 10134659219)) (node (lf 16577388695) (lf 136347495825452) (lf 16577388695) (lf 16577388695)) (node (lf 1135030266232520860) (lf 8560280123490093989908) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9445872513900345131196)) (node (node (lf 10537361555) (lf 864770297587662864) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 12885819456) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 134151828045866) (lf 16040911015) (lf 16040911015)) (lf 3522845))) (node (node (node (lf 13221798021) (lf 3162467) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 837755300114546716) (lf 1368227) (lf 1368227)) (node (lf 6510207049) (lf 90169080578056) (lf 6510207049) (lf 6510207049)) (node (lf 7986896947) (lf 9003056050843736145988) (lf 7986896947) (lf 7986896947))) (node (node (lf 24740957921293) (lf 756694358065217564) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 8265069178910537269288) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 107761535320076) (lf 135804116164807) (lf 135804116164807)) (lf 141303956283625)) (node (node (lf 10182981046451145187332) (lf 1135017070347386952) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1531963) (lf 7379535399074901999670) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 127554355527716) (lf 1892581) (lf 1892581)) (lf 2023663)) (node (node (lf 51131384569869) (lf 109960827043856) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026937276696404162) (lf 123158724870216) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108608430249) (lf 108864268189756) (lf 128108608430249) (lf 128108608430249)) (lf 3391789))) (node (node (node (lf 1122313) (lf 3178869) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 113260167282716) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438020455122562727954) (lf 1114120) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250681444) (lf 127558113624156) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301739535) (lf 900827139132686376) (lf 5301739535) (lf 5301739535)) (node (lf 11289920815357025861650) (lf 1135009369000722476) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139035) (lf 7231871355800711905300) (lf 138003542139035) (lf 138003542139035)) (lf 16846250171)) (node (node (lf 1237015) (lf 1135020368882270286) (lf 1237015) (lf 1237015)) (node (lf 35738222026797) (lf 8265006138411358617658) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 127554355527716) (lf 1876069) (lf 1876069)) (lf 17249018081)) (node (node (lf 121508719730837) (lf 900803493190008856) (lf 121508719730837) (lf 121508719730837)) (node (lf 7896134315035445444742) (lf 136353267253326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 115462009143366) (lf 16040960235) (lf 16040960235)) (lf 3506491)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 1237135) (lf 10201464856) (lf 1237135) (lf 1237135)) (node (lf 110514207752328) (lf 8265096221399022469198) (lf 110514207752328) (lf 110514207752328)) (node (lf 138554371817700) (lf 129757942218856) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637749925) (lf 92366493286440) (lf 15637749925) (lf 15637749925)) (node (lf 46734814781461) (lf 108860778528776) (lf 46734814781461) (lf 46734814781461)) (lf 9298276040563618513108)) (node (node (lf 720655664502898824) (lf 13087653934) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12684927125) (lf 14630469676) (lf 12684927125) (lf 12684927125)) (node (lf 139103322218715) (lf 8560172037099036901396) (lf 139103322218715) (lf 139103322218715)) (lf 139105067180221)) (node (node (lf 1261025489527685140) (lf 684626311150501904) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1135012671898730652) (lf 7600959383852160712768) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15369543845) (lf 108862791794726) (lf 15369543845) (lf 15369543845)) (lf 3195157))) (node (node (node (lf 4630618117) (lf 3490135) (lf 4630618117) (lf 4630618117)) (node (lf 15100813469) (lf 1008892084880769052) (lf 15100813469) (lf 15100813469)) (node (lf 5302214727) (lf 8707493781512778776584) (lf 5302214727) (lf 5302214727)) (node (lf 16040714415) (lf 108864805060676) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403029131) (lf 107212048302096) (lf 10403029131) (lf 10403029131)) (node (lf 24741897609229) (lf 7600959370658021179432) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704470204565) (lf 90169349013516) (lf 134704470204565) (lf 134704470204565)) (lf 16577650871)) (node (node (lf 12013723795) (lf 13087801408) (lf 12013723795) (lf 12013723795)) (node (lf 1499289) (lf 7822257252446690033710) (lf 1499289) (lf 1499289)) (node (lf 8657838173) (lf 91270471270436) (lf 8657838173) (lf 8657838173)) (lf 9445872510601273245884)) (node (node (lf 12550627475) (lf 963849490866208784) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 9150539929242110165056) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 127554758180906) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178789))) (node (node (node (lf 4764803079) (lf 3228009) (lf 4764803079) (lf 4764803079)) (node (lf 10773348923201055662114) (lf 105563585773596) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 6510206993) (lf 93467615510536) (lf 6510206993) (lf 6510206993)) (node (lf 16577896691) (lf 8560235114981610897478) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887652997285959254020) (lf 10940022812) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 96218744414351) (lf 9150539916047970631720) (lf 96218744414351) (lf 96218744414351)) (node (lf 135254360342678) (lf 127552744914956) (lf 135254360342678) (lf 135254360342678)) (lf 1153058410315284712)) (node (node (lf 117108525670547) (lf 14362632278) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104750433446281242) (lf 7822320307239519846454) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1876131) (lf 9002857874867945439268) (lf 1876131) (lf 1876131)) (lf 8658067569)) (node (node (lf 85837127663780156267462668) (lf 119856431841296) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026937276495052932) (lf 7896134315027861192776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835670185) (lf 120958896275516) (lf 136904835670185) (lf 136904835670185)) (lf 3522863))) (node (node (node (lf 40134926016521) (lf 3342709) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486285992611741450374) (lf 123155772080156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211795902611) (lf 134149546344456) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250566740) (lf 134155988795496) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5301985295) (lf 963862690173468712) (lf 5301985295) (lf 5301985295)) (node (lf 12550824083) (lf 954868679756480556) (lf 12550824083) (lf 12550824083)) (node (lf 990912328639266970) (lf 93468420816916) (lf 990912328639266970) (lf 990912328639266970)) (lf 68727732084845)) (node (node (lf 5838659603) (lf 981901280086278228) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860077) (lf 7822320309438543102010) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258149) (lf 9003056033251550101540) (lf 7047258149) (lf 7047258149)) (lf 3162371)) (node (node (lf 8117414157133615939732) (lf 95667712540696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1646665) (lf 123159530176596) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 129755660517446) (lf 16040943787) (lf 16040943787)) (lf 3375425))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 155653) (lf 155653)) (node (lf 270359) (lf 8265006119719660945432) (lf 270359) (lf 270359)) (node (lf 4899528713) (lf 14362214486) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 120960372670546) (lf 1941613) (lf 1941613))) (node (node (lf 79791760605869320014209030) (lf 3506553) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 9298113862040845713436) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361344659) (lf 8707709954294892953608) (lf 133605361344659) (lf 133605361344659)) (lf 16443662549)) (node (node (lf 11745222795) (lf 1134999476013858856) (lf 11745222795) (lf 11745222795)) (node (lf 1466517) (lf 13422362668) (lf 1466517) (lf 1466517)) (node (lf 53332555817045) (lf 111060607123476) (lf 53332555817045) (lf 53332555817045)) (lf 68727329235005)) (node (node (lf 12282175639) (lf 981902379597906006) (lf 12282175639) (lf 12282175639)) (node (lf 68723570745373) (lf 123157785346106) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564517) (lf 103365233573926) (lf 7852564517) (lf 7852564517)) (lf 3285391))) (node (node (node (lf 1597579) (lf 3490127) (lf 1597579) (lf 1597579)) (node (lf 4362346525) (lf 1008889886931681304) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 1117010363386036310) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 115460666966066) (lf 1957999) (lf 1957999))) (node (node (lf 7379454313395251101828) (lf 3539327) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 32438747504683) (lf 783718701655769128) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135043605) (lf 9002956938666584981512) (lf 64327135043605) (lf 64327135043605)) (lf 8121147447)) (node (node (lf 87970662154376) (lf 954863187500105782) (lf 87970662154376) (lf 87970662154376)) (node (lf 1396180759362289686) (lf 954876376337989676) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 139103322218709) (lf 111060607123476) (lf 139103322218709) (lf 139103322218709)) (lf 141304224653501)) (node (node (lf 10268876937) (lf 7379454313390888255504) (lf 10268876937) (lf 10268876937)) (node (lf 1441222253865304096) (lf 9150485886046581620800) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 7449927719) (lf 107763548586026) (lf 7449927719) (lf 7449927719)) (lf 3424537))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 15101075617) (lf 8264961085922410414108) (lf 15101075617) (lf 15101075617)) (node (lf 131405532717255) (lf 7231790284410349322248) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194665) (lf 8560235113882099269700) (lf 7584194665) (lf 7584194665))) (node (node (lf 11476885643) (lf 900827138058944536) (lf 11476885643) (lf 11476885643)) (node (lf 33538124849165) (lf 113260972589096) (lf 33538124849165) (lf 33538124849165)) (node (lf 9003002017000365523092) (lf 107761535320076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1693423836756623476)) (node (node (lf 7748434236364146507923) (lf 13423370312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581225) (lf 123156980039726) (lf 1581225) (lf 1581225)) (node (lf 140752589652128) (lf 103365099356196) (lf 140752589652128) (lf 140752589652128)) (lf 974959)) (node (node (lf 8043618171440365453450) (lf 1134986279256424464) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940559313576148996) (lf 1116998268758130752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642281) (lf 107764085456946) (lf 66528037642281) (lf 66528037642281)) (lf 3326245))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 15369314469) (lf 9298023790048298139676) (lf 15369314469) (lf 15369314469)) (node (lf 7584096273) (lf 8707628889501600137224) (lf 7584096273) (lf 7584096273)) (node (lf 16577880243) (lf 129755928952906) (lf 16577880243) (lf 16577880243))) (node (node (lf 702640716170477700) (lf 981891931620196380) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130853629149350) (lf 864793387331960876) (lf 130853629149350) (lf 130853629149350)) (node (lf 67626206978131) (lf 7231862348601457147924) (lf 67626206978131) (lf 67626206978131)) (lf 16980599027)) (node (node (lf 10268876933) (lf 1335408) (lf 10268876933) (lf 10268876933)) (node (lf 138001260109979) (lf 8265096208204882935862) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990891) (lf 8707745998485074772004) (lf 1990891) (lf 1990891)) (lf 8658034753)) (node (node (lf 121506572230797) (lf 9150593946049359642640) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393167559) (lf 954873079682203720) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117020816129196200) (lf 111063828348996) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3326259)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 188431) (lf 7822320290746845429784) (lf 188431) (lf 188431)) (node (lf 57729259970569) (lf 138553095848026) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 1802332) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 110510650499207) (lf 3375485) (lf 110510650499207) (lf 110510650499207)) (node (lf 1333122667058069512) (lf 1134992876326748188) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 8929206032956583854226) (lf 7748515291257270468616) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 136905641205973)) (node (node (lf 13892968591) (lf 1335340) (lf 13892968591) (lf 13892968591)) (node (lf 16443138197) (lf 1008916274136809516) (lf 16443138197) (lf 16443138197)) (node (lf 51133398294557) (lf 129752305074196) (lf 51133398294557) (lf 51133398294557)) (lf 114852675792889672658288700)) (node (node (lf 12282159239) (lf 1008926176385433690) (lf 12282159239) (lf 12282159239)) (node (lf 12685107357) (lf 9298113878533520130106) (lf 12685107357) (lf 12685107357)) (node (lf 15638241477) (lf 127554489745446) (lf 15638241477) (lf 15638241477)) (lf 3326217))) (node (node (node (lf 1089541) (lf 3277139) (lf 1089541) (lf 1089541)) (node (lf 6509830169) (lf 7379454319987958022172) (lf 6509830169) (lf 6509830169)) (node (lf 120410416439435) (lf 6936606350433440595976) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 115461338054716) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 878307490117713936) (lf 1138699) (lf 1138699)) (node (lf 129205167055019) (lf 9297996775047603634216) (lf 129205167055019) (lf 129205167055019)) (node (lf 134705007206611) (lf 134149546344456) (lf 134705007206611) (lf 134705007206611)) (lf 16712130791)) (node (node (lf 3422724115) (lf 1116999922186387510) (lf 3422724115) (lf 3422724115)) (node (lf 16577388723) (lf 117655261069356) (lf 16577388723) (lf 16577388723)) (node (lf 1135030266232520916) (lf 120956211920916) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 139104664395965)) (node (node (lf 3959660571) (lf 756683909751963664) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 117660629778496) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 120957688315946) (lf 15638257863) (lf 15638257863)) (lf 3391773))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 352291) (lf 7600896313666168111132) (lf 352291) (lf 352291)) (node (lf 130855776895118) (lf 8117233999950018412552) (lf 130855776895118) (lf 130855776895118)) (node (lf 1990771) (lf 134153572876356) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 981891931351760920) (lf 1155085) (lf 1155085)) (node (lf 11068316684945203691532) (lf 11275206696) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1540278906820018198) (lf 127552744914956) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 136905775554793)) (node (node (lf 10182981046451145187346) (lf 1008916280780783688) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 2039977) (lf 954858786031042606) (lf 2039977) (lf 2039977)) (node (lf 942183) (lf 115459727441956) (lf 942183) (lf 942183)) (lf 2105583)) (node (node (lf 33537050976269) (lf 102264245534736) (lf 33537050976269) (lf 33537050976269)) (node (lf 117111478853765) (lf 116561655005256) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807751456828358694338600) (lf 127555295051826) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3244331))) (node (node (node (lf 13355901063) (lf 3457393) (lf 13355901063) (lf 13355901063)) (node (lf 56628540137479) (lf 8265042150715703230492) (lf 56628540137479) (lf 56628540137479)) (node (lf 50033618231379) (lf 108860778528776) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 129756465823826) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85771571798148) (lf 107213658357800) (lf 85771571798148) (lf 85771571798148)) (node (lf 1466419) (lf 954865381221548076) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 8707601874500905631764) (lf 138003542139091) (lf 138003542139091)) (lf 16846315739)) (node (node (lf 14295474325) (lf 1008919577168183374) (lf 14295474325) (lf 14295474325)) (node (lf 1126003273486385306) (lf 7379562422871689527354) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1990819) (lf 115459727441956) (lf 1990819) (lf 1990819)) (lf 17249050873)) (node (node (lf 121506840682637) (lf 8264843990133075312664) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023109831) (lf 116562057658446) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 127556503011396) (lf 7315742795) (lf 7315742795)) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (node (lf 1319055) (lf 117657945423896) (lf 1319055) (lf 1319055)) (node (lf 128106595147913) (lf 16643981424) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788191944845590572) (lf 127558113624156) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 110510650499205) (lf 3473789) (lf 110510650499205) (lf 110510650499205)) (node (lf 15637749927) (lf 11274649640) (lf 15637749927) (lf 15637749927)) (node (lf 64327672045651) (lf 8707745983091911983112) (lf 64327672045651) (lf 64327672045651)) (lf 16980549861)) (node (node (lf 10035172900632860393480) (lf 136352529055788) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1351829) (lf 13825065004) (lf 1351829) (lf 1351829)) (node (lf 68725987057693) (lf 8117414150532183326740) (lf 68725987057693) (lf 68725987057693)) (lf 139105067245805)) (node (node (lf 1253401) (lf 1117015865977405536) (lf 1253401) (lf 1253401)) (node (lf 16980123837) (lf 9150593969139103825978) (lf 16980123837) (lf 16980123837)) (node (lf 15906676901) (lf 7748515307749944885286) (lf 15906676901) (lf 15906676901)) (lf 3326221))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 10805813401) (lf 10469343260) (lf 10805813401) (lf 10805813401)) (node (lf 1053955576127045770) (lf 7748263089678137262088) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 134153036005436) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885804043) (lf 1008895936393117712) (lf 2885804043) (lf 2885804043)) (node (lf 1053944578863022218) (lf 864783494948585512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 134705007206597) (lf 81373255860236) (lf 134705007206597) (lf 134705007206597)) (lf 16577880247)) (node (node (lf 10403094675) (lf 927848738104918074) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 138546787516460) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1135028616763703452) (lf 9003001981259928535060) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445872513900345000124)) (node (node (lf 10537361547) (lf 900799095143497744) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 136352327729216) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 107763548586026) (lf 16577781959) (lf 16577781959)) (lf 3359007))) (node (node (node (lf 7231862348606289805445) (lf 3260771) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400995) (lf 9150422815860589019164) (lf 1400995) (lf 1400995)) (node (lf 7583948873) (lf 7231862342004387381256) (lf 7583948873) (lf 7583948873)) (node (lf 8255332435) (lf 9003074065242245660740) (lf 8255332435) (lf 8255332435))) (node (node (lf 9887580933094851559428) (lf 878301993364799516) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 61026049777679) (lf 927833889731887144) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211661586583) (lf 8707745985290935238668) (lf 118211661586583) (lf 118211661586583)) (lf 17249018101)) (node (node (lf 86321931657363) (lf 13826023502) (lf 86321931657363) (lf 86321931657363)) (node (lf 33539064487979) (lf 7379562420672666271798) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 129753378816036) (lf 1925349) (lf 1925349)) (lf 140754267586798)) (node (node (lf 85835946946058649289785356) (lf 7822320286348798918672) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 954873085387358340) (lf 13422690376) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136904835899593) (lf 111063291478076) (lf 136904835899593) (lf 136904835899593)) (lf 3457325))) (node (node (node (lf 40133852209159) (lf 3228021) (lf 40133852209159) (lf 40133852209159)) (node (lf 100617059360903) (lf 116558702215196) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222074355730) (lf 120955406614536) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172250681428) (lf 129757136912476) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5301723147) (lf 11275624488) (lf 5301723147) (lf 5301723147)) (node (lf 12550856883) (lf 900825483422728236) (lf 12550856883) (lf 12550856883)) (node (lf 138003407855819) (lf 7748380189865518874644) (lf 138003407855819) (lf 138003407855819)) (lf 16846119099)) (node (node (lf 3691192343) (lf 963886874261880867) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 864793390553235514) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 129753378816036) (lf 7315726437) (lf 7315726437)) (lf 17249018049)) (node (node (lf 121508719730829) (lf 10200907800) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486430125394151096454) (lf 138552290541646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 1622086) (lf 16846266603) (lf 16846266603)) (lf 3178813)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (node (lf 87971266216078) (lf 136349643374616) (lf 87971266216078) (lf 87971266216078)) (node (lf 1044945627757707400) (lf 8265105231896812109908) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906717924) (lf 134155988795496) (lf 15906717924) (lf 15906717924))) (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447385737) (lf 1116985074618040360) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327135158293) (lf 8560181037701221892104) (lf 64327135158293) (lf 64327135158293)) (lf 2023543)) (node (node (lf 720655664502898824) (lf 1008913530592428078) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443220133) (lf 15033172012) (lf 16443220133) (lf 16443220133)) (node (lf 123709890977949) (lf 7748524305053594992660) (lf 123709890977949) (lf 123709890977949)) (lf 139105067049149)) (node (node (lf 1261021641035644936) (lf 83572547584016) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1581121) (lf 7822320312737077985344) (lf 1581121) (lf 1581121)) (node (lf 9003074085041038983332) (lf 9002956955159259398182) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277077))) (node (node (node (lf 2483200005) (lf 3539287) (lf 2483200005) (lf 2483200005)) (node (lf 10805780625) (lf 85769423519772) (lf 10805780625) (lf 10805780625)) (node (lf 7449731147) (lf 6051198663690790535176) (lf 7449731147) (lf 7449731147)) (node (lf 1076488969238724782) (lf 111063828348996) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11476770955) (lf 1135014318145765392) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964965) (lf 7822320299542938452008) (lf 59926403964965) (lf 59926403964965)) (node (lf 1098999269653364932) (lf 91268860657676) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9150697582724241866934)) (node (node (lf 14161207443) (lf 927848738507571264) (lf 14161207443) (lf 14161207443)) (node (lf 2039991) (lf 105564793733166) (lf 2039991) (lf 2039991)) (node (lf 1585337444088905760) (lf 91270471270436) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 1056891)) (node (node (lf 14698111123) (lf 981863889644126224) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 9298113881832055013440) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 129753781469226) (lf 1908841) (lf 1908841)) (lf 3195173))) (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 7600923335263932383260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7583948817) (lf 6936741458422261956616) (lf 7583948817) (lf 7583948817)) (node (lf 16846332147) (lf 127556637229126) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887652997286160605188) (lf 13087506460) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 131403384971431) (lf 1008898683024703528) (lf 131403384971431) (lf 131403384971431)) (node (lf 135254360244374) (lf 129751768203276) (lf 135254360244374) (lf 135254360244374)) (lf 2056315)) (node (node (lf 14295408787) (lf 14362894422) (lf 14295408787) (lf 14295408787)) (node (lf 11585104750433446215706) (lf 8265042165009354391606) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925351) (lf 7748515306650433257508) (lf 1925351) (lf 1925351)) (lf 8658067553)) (node (node (lf 85837127663781805736230924) (lf 123154966773776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 9150512912042392404040) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 127555966140476) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162419))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322021408760414342) (lf 10469900316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605361361107) (lf 7231970428395444469768) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028083) (lf 9003074085033454960744) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956875) (lf 981877088682983464) (lf 9731956875) (lf 9731956875)) (node (lf 16308986035) (lf 1008911876090232876) (lf 16308986035) (lf 16308986035)) (node (lf 1126020867820241050) (lf 8117333085738890510356) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 70926889558125)) (node (node (lf 5838659591) (lf 1008922875703066708) (lf 5838659591) (lf 5838659591)) (node (lf 68723570860061) (lf 8265042167208377647162) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 9003074047650059616292) (lf 7852630117) (lf 7852630117)) (lf 3187075)) (node (node (lf 8117414157133615939724) (lf 100065759117336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4899528773) (lf 14227996756) (lf 4899528773) (lf 4899528773)) (node (lf 16846250187) (lf 1654858) (lf 16846250187) (lf 16846250187)) (lf 3408193))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 270351) (lf 864774698855563288) (lf 270351) (lf 270351)) (node (lf 57729259986953) (lf 138552827412566) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722712109) (lf 127557442535506) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 79791760605869320014209028) (lf 3539321) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112241161) (lf 1008892085954936860) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056162730178) (lf 9002857859474782650376) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 139104933028069)) (node (node (lf 13892706443) (lf 107214866432044) (lf 13892706443) (lf 13892706443)) (node (lf 2007219) (lf 954873077803057196) (lf 2007219) (lf 2007219)) (node (lf 68725987057755) (lf 1212436) (lf 68725987057755) (lf 68725987057755)) (lf 68726792364093)) (node (node (lf 14429659287) (lf 1008923977362178134) (lf 14429659287) (lf 14429659287)) (node (lf 11658900734477227884572) (lf 12483166266) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 6778560549) (lf 107763280150566) (lf 6778560549) (lf 6778560549)) (lf 3326211))) (node (node (node (lf 1335443) (lf 3293521) (lf 1335443) (lf 1335443)) (node (lf 6509830173) (lf 756690502258327580) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 1117015860944175200) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211051) (lf 120958225186866) (lf 7584211051) (lf 7584211051))) (node (node (lf 7379454317793297612932) (lf 1597475) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 90068884478223274941366282) (lf 7084387486198430908456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308438262509879364) (lf 120955406614536) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7986798647)) (node (node (lf 1204243) (lf 954870335600754742) (lf 1204243) (lf 1204243)) (node (lf 1396180759362191382) (lf 1008922871206674476) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 123709890928797) (lf 8707773011286746021908) (lf 123709890928797) (lf 123709890928797)) (lf 141304224522429)) (node (node (lf 10805780617) (lf 92368640737296) (lf 10805780617) (lf 10805780617)) (node (lf 175930450911264) (lf 9298059838636526469184) (lf 175930450911264) (lf 175930450911264)) (node (lf 6912794663) (lf 108863060230186) (lf 6912794663) (lf 6912794663)) (lf 3490073))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 8265006124671490523280) (lf 7084387479601361141788) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 113813078204559) (lf 7453151213295266594824) (lf 113813078204559) (lf 113813078204559)) (node (lf 8657969261) (lf 120959433146436) (lf 8657969261) (lf 8657969261))) (node (node (lf 13624369291) (lf 10939990040) (lf 13624369291) (lf 13624369291)) (node (lf 59927477723173) (lf 116559507521576) (lf 59927477723173) (lf 59927477723173)) (node (lf 1098999269653250196) (lf 108861046964236) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1693419988264583272)) (node (node (lf 1220629) (lf 927851487487967304) (lf 1220629) (lf 1220629)) (node (lf 1581209) (lf 11677859886) (lf 1581209) (lf 1581209)) (node (lf 17181712544) (lf 107763145932836) (lf 17181712544) (lf 17181712544)) (lf 1720445434587955310)) (node (node (lf 1286173) (lf 95667175669776) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 1135012667536048192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129453998121) (lf 115460666966066) (lf 62129453998121) (lf 62129453998121)) (lf 3424553))) (node (node (node (lf 11208351879) (lf 3211631) (lf 11208351879) (lf 11208351879)) (node (lf 1026913085091496068) (lf 109961632350236) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1513271052682723344) (lf 97865662087176) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16846315731) (lf 134153975529546) (lf 16846315731) (lf 16846315731))) (node (node (lf 79174300680324) (lf 1008913529384468508) (lf 79174300680324) (lf 79174300680324)) (node (lf 130853629149326) (lf 900822184887795756) (lf 130853629149326) (lf 130853629149326)) (node (lf 12765696388745191374874) (lf 7748371182666264117268) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 16980599019)) (node (node (lf 14295441557) (lf 1597552) (lf 14295441557) (lf 14295441557)) (node (lf 846779546229620890) (lf 963870383332311094) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1925315) (lf 9002893903664964468772) (lf 1925315) (lf 1925315)) (lf 8657969249)) (node (node (lf 88521223348365) (lf 9298167898639304491024) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007486189767) (lf 9150539933640156676168) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117020815994978472) (lf 115461874925636) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3359031)))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1106053) (lf 1106053)) (node (lf 1288047087359016974) (lf 8265042148516679974936) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 7047028745) (lf 15033303136) (lf 7047028745) (lf 7047028745)) (node (lf 13429788193594314408036) (lf 1900648) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 110511187370119) (lf 3391869) (lf 110511187370119) (lf 110511187370119)) (node (lf 11342766245) (lf 837761893560320040) (lf 11342766245) (lf 11342766245)) (node (lf 8929206034056095482002) (lf 107761266884616) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712114405)) (node (node (lf 7600842263877932630150) (lf 1597484) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1548453) (lf 109958679560236) (lf 1548453) (lf 1548453)) (node (lf 68725718605853) (lf 134150351650836) (lf 68725718605853) (lf 68725718605853)) (lf 114852675792889672121417788)) (node (node (lf 14429642887) (lf 1117012567442522202) (lf 14429642887) (lf 14429642887)) (node (lf 16980091067) (lf 8265105217603160948794) (lf 16980091067) (lf 16980091067)) (node (lf 15638241445) (lf 129753513033766) (lf 15638241445) (lf 15638241445)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3293523) (lf 872488965) (lf 872488965)) (node (lf 4362346513) (lf 92369446043676) (lf 4362346513) (lf 4362346513)) (node (lf 129206509461643) (lf 7231754255613330292744) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449731119) (lf 8117513251714218213436) (lf 7449731119) (lf 7449731119))) (node (node (lf 1006739467) (lf 13087408144) (lf 1006739467) (lf 1006739467)) (node (lf 837765199679471754) (lf 7379562412976084877352) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510330785941) (lf 9003001974662858768392) (lf 121510330785941) (lf 121510330785941)) (lf 16712130775)) (node (node (lf 5570207763) (lf 1135014320695902262) (lf 5570207763) (lf 5570207763)) (node (lf 12282290327) (lf 123152819290156) (lf 12282290327) (lf 12282290327)) (node (lf 1008927827197329564) (lf 127553281785876) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 139104127525053)) (node (node (lf 6107144219) (lf 819734300642869264) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 119859653066816) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 127554758180906) (lf 15638257831) (lf 15638257831)) (lf 3440925))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 417827) (lf 7822257242551085383708) (lf 417827) (lf 417827)) (node (lf 130855776862350) (lf 8707529810309797806088) (lf 130855776862350) (lf 130855776862350)) (node (lf 7852679251) (lf 9003002007648207601732) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944059559947) (lf 1008913529116033048) (lf 15944059559947) (lf 15944059559947)) (node (lf 11068532865973856059404) (lf 136350717116456) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1540295949585891350) (lf 129751768203276) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 16712130805)) (node (node (lf 10182981044251920580612) (lf 109964249923656) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 2039961) (lf 9150539919346505515054) (lf 2039961) (lf 2039961)) (node (lf 942187) (lf 1343524) (lf 942187) (lf 942187)) (lf 2056439)) (node (node (lf 51129237020685) (lf 8264979093723850162192) (lf 51129237020685) (lf 51129237020685)) (node (lf 125907571875973) (lf 117661166649416) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835915977) (lf 129754318340146) (lf 136904835915977) (lf 136904835915977)) (lf 3260715))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 100617059377319) (lf 900805694897848348) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033618214931) (lf 111059801817096) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 134154512400466) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 878304193193394216) (lf 1171471) (lf 1171471)) (node (lf 11289920815357227327522) (lf 1008908577555300396) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 121510733439131) (lf 9002749779680795328532) (lf 121510733439131) (lf 121510733439131)) (lf 16846315707)) (node (node (lf 14295408773) (lf 1008919579315667022) (lf 14295408773) (lf 14295408773)) (node (lf 1126002723126591642) (lf 105565599039546) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1597603) (lf 8117513238520078680100) (lf 1597603) (lf 1597603)) (lf 17249050849)) (node (node (lf 103914386137229) (lf 756688303235072024) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393151111) (lf 123159127523406) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 129755526299716) (lf 7315742763) (lf 7315742763)) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 1269911) (lf 119856968712216) (lf 1269911) (lf 1269911)) (node (lf 128106595131529) (lf 16912449648) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788193594314358828) (lf 129757136912476) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 110511187370117) (lf 3506557) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447402121) (lf 927833887449907240) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995624981) (lf 9002893888271801679880) (lf 51132995624981) (lf 51132995624981)) (lf 16980549845)) (node (node (lf 79724190736521) (lf 878304193596047406) (lf 79724190736521) (lf 79724190736521)) (node (lf 2007205) (lf 14227767340) (lf 2007205) (lf 2007205)) (node (lf 68725718556701) (lf 107762072190996) (lf 68725718556701) (lf 68725718556701)) (lf 139105067245789)) (node (node (lf 10330320810210796666888) (lf 136352529055856) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 139101174472861) (lf 1135009369001164858) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547845) (lf 107763280150566) (lf 16443547845) (lf 16443547845)) (lf 3490065))) (node (node (node (lf 1409392645) (lf 3408215) (lf 1409392645) (lf 1409392645)) (node (lf 10805813393) (lf 927827290380140572) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173196812426) (lf 76974940848136) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 8707854098070271393852) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 1008913528579162128) (lf 5033517067) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 9298023796645367906344) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330671253) (lf 81373255860236) (lf 121510330671253) (lf 121510330671253)) (lf 16577781975)) (node (node (lf 12013707411) (lf 981891933633462330) (lf 12013707411) (lf 12013707411)) (node (lf 1581239) (lf 7822239238048180518958) (lf 1581239) (lf 1581239)) (node (lf 1135030266232471708) (lf 9003056024455457079316) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9445872513899808129212)) (node (node (lf 12550643867) (lf 9664036880) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 138551351017536) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 8707755008982864412714) (lf 16577781927) (lf 16577781927)) (lf 3490079))) (node (node (node (lf 1006706695) (lf 3178857) (lf 1006706695) (lf 1006706695)) (node (lf 1466531) (lf 9297996768450533867548) (lf 1466531) (lf 1466531)) (node (lf 5302198289) (lf 90169080578056) (lf 5302198289) (lf 5302198289)) (node (lf 8255332403) (lf 115462009143366) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887652990688889487364) (lf 878304192388087836) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1360147563759878158) (lf 8265096200508301541416) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 135254360342726) (lf 115458116829196) (lf 135254360342726) (lf 135254360342726)) (lf 16712114409)) (node (node (lf 10268876947) (lf 14228414548) (lf 10268876947) (lf 10268876947)) (node (lf 32439015923739) (lf 105565330604086) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 134151425392676) (lf 1990885) (lf 1990885)) (lf 2105473)) (node (node (lf 85837127663781805736280084) (lf 113259361976336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1026930679425286276) (lf 136352864600136) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899561) (lf 115461338054716) (lf 136904835899561) (lf 136904835899561)) (lf 3359023))) (node (node (node (lf 22541666230281) (lf 3277173) (lf 22541666230281) (lf 22541666230281)) (node (lf 6715398561535624495238) (lf 117658213859356) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410953392339) (lf 127552476479496) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724918087124272316500) (lf 134155183489116) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3154239495) (lf 954855490918711336) (lf 3154239495) (lf 3154239495)) (node (lf 12282388627) (lf 12885426220) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 9002758786880050085908) (lf 120410684874907) (lf 120410684874907)) (lf 9298289549712696230074)) (node (node (lf 5838675991) (lf 963886874261880899) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 9298023806540972556346) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 134151425392676) (lf 7852597349) (lf 7852597349)) (lf 17248821441)) (node (node (lf 6936696433977169445004) (lf 1008889885857513496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466154191170060422) (lf 117661971955796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 120959567364166) (lf 15906726091) (lf 15906726091)) (lf 3277117)))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 138548666662936) (lf 1318945) (lf 1318945)) (node (lf 1044945627757707400) (lf 9150593983432754987092) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16913375466) (lf 134156257230956) (lf 16913375466) (lf 16913375466))) (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (node (lf 15637749897) (lf 1134999473395957800) (lf 15637749897) (lf 15637749897)) (node (lf 64327672045637) (lf 8707773004689676255240) (lf 64327672045637) (lf 64327672045637)) (lf 8121147507)) (node (node (lf 79724123619464) (lf 878304194132918326) (lf 79724123619464) (lf 79724123619464)) (node (lf 16443220117) (lf 917548) (lf 16443220117) (lf 16443220117)) (node (lf 139103053766869) (lf 108861583835156) (lf 139103053766869) (lf 139103053766869)) (lf 141304224719085)) (node (node (lf 1261025489527685128) (lf 7084252365015470014480) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 175926223011872) (lf 7896107289032050409536) (lf 175926223011872) (lf 175926223011872)) (node (lf 7449944167) (lf 120957419880486) (lf 7449944167) (lf 7449944167)) (lf 3293461))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 15100813465) (lf 95667980976156) (lf 15100813465) (lf 15100813465)) (node (lf 7449731143) (lf 81372987424776) (lf 7449731143) (lf 7449731143)) (node (lf 62129856946281) (lf 8707773037675025088580) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624254603) (lf 878287699444989976) (lf 13624254603) (lf 13624254603)) (node (lf 33538124898317) (lf 8265042157312772997160) (lf 33538124898317) (lf 33538124898317)) (node (lf 990909030104334484) (lf 93467883945996) (lf 990909030104334484) (lf 990909030104334484)) (lf 2039929)) (node (node (lf 12013756563) (lf 954868685058244672) (lf 12013756563) (lf 12013756563)) (node (lf 12953510057) (lf 109962840309806) (lf 12953510057) (lf 12953510057)) (node (lf 17181712604) (lf 93469494558756) (lf 17181712604) (lf 17181712604)) (lf 1056887)) (node (node (lf 12550627467) (lf 1008885487811002384) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 1008911877164236864) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 134151828045866) (lf 66527500754985) (lf 66527500754985)) (lf 3227941))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 10773348921001831055364) (lf 7822284264148849655836) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7584096329) (lf 7231889363602151653384) (lf 7584096329) (lf 7584096329)) (node (lf 16443662547) (lf 129755660517446) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321394720907) (lf 927848736091652124) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971407) (lf 11677319212) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108003719927611542) (lf 134149814779916) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389615707)) (node (node (lf 86321931657349) (lf 14631329882) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916399648939) (lf 116560447045686) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 107763145932836) (lf 1990887) (lf 1990887)) (lf 8658067521)) (node (node (lf 86322065875085) (lf 9664593936) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 9298086864632337252424) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425576) (lf 129754989428796) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3227955))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 136349911810076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410819158163) (lf 103363220307976) (lf 120410819158163) (lf 120410819158163)) (lf 16712114419)) (node (node (lf 9731956871) (lf 1008898686447255592) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 105560632983596) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126020867820175514) (lf 97866467393556) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 70926889558077)) (node (node (lf 5838921751) (lf 1008922877850550356) (lf 5838921751) (lf 5838921751)) (node (lf 35738221912093) (lf 900822187572265018) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315693637) (lf 93469628776486) (lf 7315693637) (lf 7315693637)) (lf 3219847)) (node (node (lf 8117414155484147122316) (lf 7379535382582227583000) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259987013) (lf 136353669906516) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 120959835799626) (lf 16846250155) (lf 16846250155)) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p29616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207a7efc12300ce09ea7eec19b1fb7212c3d2c8830f493f6613b827d0b660b9a7ebcea104fa16bc20f4fd585c6042408080a089df13bc10e4fd3807e0f1a7e8c1511f9f3d441e347c791061f1a41dc84f10751fa644187e89f9b019c10e4fcb9f8619da7e4c23d02453f1e33b8fc5878e3f0e408887899ef04b47cd4cf399e633da7e0c79f10f13efe2c983da85c31d54170821c9f7b01bc2dc83f89f770424082802a878f0ebc1e34fb9802e15640764fb78ed614f27dac5250a8536566848ddb039a332a67accf5093a126468b4cf59a561294720448b877a122a679ccf319ea12946ca4cf3893a12646794fb386fe144c7cc4fb184a2011c7c1855301d93ebe1128375035a075a722c4a5093a39127d6c1c101fa08727d5c7630a263e7c113885103ae1ece40387b29f3308cc7cc4fa983621b8c6b0c46d09cd3576375836899cf339c6ae8ce5092e35827d3c04907b13e962d785e29f471d8c29e86c11f43212c440c88311013e7e11385130a7932066408f9f03a2074c6144f9f989a073461c4f9d8b5e177a640cc43185a073c6404f4f808a0282738c59b1e9d393e3ee88089a6b34d4727849b1ce13e6e1d7803f029e3d441e3448b8cd6122a6cec3bd076e130a6ccc6b709b933de67b8d9d09363662705cdf11a1e126c705448b8286122a7ccc76b0a7a3bfc1d24f97877618042b84f958ac2007c13e4f93891a121c0c584dc9f23014c1ed4f8f827212327c6c017003e02827c5cf811f053e2600d80a09f0f35b42498d5e9f0b0bfc01582ab037e0db27c1c06304f93e062db85b30ea90bc612782f09eff0b2c65c4f7d877a04e42454d6f8dd60daa673cd6f19ce124c6754d6f8942126c6b74b89976a29fc1ba8b889ef70ef42454f798b2a03b27bbc85d0f1721143c54f7584a616bc13c4f738dd60db27b8c60101920ad27b7ccbf19860b046674f6d8af2173271fc5ef0be238fa7b5c2e51ed318e431a857087870ebc1e14f67849a02c415449d393a6299c0698b049ecb3d9472484071c753d9620684011cb93d8e2068579078d3d866058c170a0e303a7afc18709b53d7601d8f569eb7084410b81a89eb3093405b82a89eaf15fc1e44811908a20427aac12f007a12747638f538f3a053a3cfc8450f3d3d4640987a18ff21e827a7c05301d91bde2ae855f0ded3a862dc8ea09e9b040c2264f4b8eee09141d54f49820204821cbc3971e8f1dc41d54f458eba08cc7a1c38107493d063af83a29e7f0ebc2bf83c49e7b15f438186149e771f2c3dd4f398fba1e6279bc6e70eda1d5279ac24304cd3cbe3bb8f2e9e671b4436c875481870bac061810d08693cc605b82a68fbb22243ee4125963a1834609411f824a085408f4f2f848a151a796c10302393cae79585850b023952795cd650afa359a794cd470506361a793c167098d3c960a1848e80ff00d41e2807f1e471e244054f218b1e03b278fc03507893c761dc8069021a0fe278dc3291d413c662c78f17809a03b278ac0bf08653c4e311802b036608724ebc46508b2275a783c7671df63c1c3fd87d7913a1f5a788cce3050633c2787c8490f5b22443d646e78dce1b942b84f0d8482099e080812281db094413340e981d20044076427b84a609ea785c0bf08693a861298ea09e13162c36b85de9e0f18b413582d89d6304347584f05817e10da781c5891e0317dc30e4eff90062136427884c9dfb09040914efb84660e9a106c26b0c5a0b6410683269df3012c09a802a9def1a2439a42018202090408d41ff83fe08441004ef5894a04b40a8425f8af6097a779c2831de30974777c0811ddb1ef43c4c88b0f113bae0e385349dd3090c3bb85469dcf07d40754ee58492097a233c40f08cd15262a48ee390c21efa770c835113a1e8a233c1130c8a119a017c02f0226035a76fc72f0c3d3b7638084a30cf13b3e12480391d9d3b6e2f782c30c213b661b0821c9daf0f1430a880d10c321f44304ed583d604640714ed38ab615541594ed18e0619e23c2c78510ee19e2767c2c904c13b362c1803f094a0f22765c56b0aae0f6a764c49d025e0542763c58504c13b1635d819109b53b0e0a8879d8f821b4e434879c8d9b1b3436987549d83013c1eb4ebf82ee1a8c75ec19f1d771b2475cc7a7109e221275ac6e909f902ae05e80e2815302ac00780a88c2f0eec75a46138b5e0a54197806b04f9152630b85490c253ade2f686149d6b180406484349d671bcc1b44135826a04cc10e4eb18c76113239dc63b08a11ce639c87490e752076036802a902b222440e477d8efa2052755c8151112215a40fc3b71d551f2e44487ca902f205c40f4eaf830e0872416c785105921662d083e08eff1dfc42c47e18f0a1f8240bc77f102d3ab60178cba90bf185440e888910bd3aae2cb84bb07b51f7e3b283a48f9b1f7c43e87cc9d5308dc07081f88c47062c0c7802a8c3f188c2aa861e831b06340c4802a9d4f060c0c0802a9d4b1ba4751c1b909f93a86037827c9d3f08e41d54e9d8116024c0154e9b997e0b246d84e998592334274bc213042e07f20f4c1e103d2087212ec24904b93a564af846d12b93a4e3a48e91836e0daa747cddf0c8a3772746cdcf0c8a3732743ce871d123a2e5e9846513a53a2622f845517dd3a1e60789df08c22f52742c06700d60872741c04f07b53a0616582c1197d39fe16082c71a7d) (ReplayFast.packedGroup 6 0x43422750d39a8a330c15d8da2a04b0dcc1529024a19f0d7486783a4a1a30d74867c7ef0ff9433605e8f72a19702740914f738bf20aca3eac62d06e60a9416787d10faa1f5c40082d7040e400a1c8c3911ee53fee1198ffaa193304460a90c788be2f5a2f3c5e713c143160db8d6e8bcf30442328c148bcb17942a985e6a187010c07150c188ee136a857c63b215d42fe2ff82b4a17b1b7c38750bb9822145453f50b9808a028a85bc2ed066942d6288822d1f2542ce0c884dc9f2714f47c9870ca1630ef41dd84faa15f043417450ad836e07ea855ceb11ee23fa2854c1bd0439429e3bb8544a14b13fc10c844c8f671ecc0ec4899835a1b8444c81d88157012c05550a3830e3bda850c1af09cd427e10c84fea13b11dc7624fe9821a3fa284dc795102542663bf880aa06f40dc1d35097809e3eda84ac0451f0a00aa849ce351a26129471450919f0a0282847cf930a79423610c8122a11701241ea508986fe41d2843c7a50ffe0e9a842c6010899420e1f4844aa0c7089c0a490631f3d42060dc851d03f941fe09d802aa0fb03f4090507b84861dbc2a3507981de1e1a83bc839109541d61d281d920e71ec44015071a07a0f1a837c2150a8d3fb63b78feca0db06cc0da8e9ca0d70384789504b835a412a834c1b3036a00aa825c37d2095419e0ba819e9e8f09047a34f73836e3dca832c1b302b607ea831cfdb034141863a5874f0e6d21963ca8864a0bf1acc3aa505d8dde0dac332c6650ea9416e31782d6a0b3173482bc77f0f7941563dd86510f6d1bce379836ca0a706b41ba81d8a0a30e0c7a0504f8ea20db2826c1ad20971b841ae50498bf20ac2823c75f208b0e94387904390ee1ff2820c04f07a940fe17182e90c6a0ad281ec7c5102540ee28d8542a0730e8c81bcfef033d40d604e811ea0671bd428050318292066a817c50109fe11dc29b502d8d5205fc268502b80960392814c0ff0245226638787b38f662262813c103024540960d890238dc60d72810c215043606a280fc06304f5407620a8122a03716bc13d50198b260f4a80bc177033d405611d8546a02706e427f50118b720fda08ec2190239403e0d7850f09d31b7c274500d8e56131a805c1c30dea13fa804c3e50895401e3a984dca00b0894801c7690749400608181209fff04041734fed8a523fb27fec3a505a21f544004ffb8ed60e92787cf0f03b13fe605f80ea9fef1ba427f4871900a21c27fac23f0a8d3fce12185429fe3090c2a34fef8f4e200a7f6c23b0a853fae7c280a49ac306bc36f8d609fd318ec17342d98c5e0b62705ccf51c153f9e2c683d29fb320b44074fd790d21e0a7e3c6df09cd3e4e43b88489f170a1c6a94f8580be018410e4f7f8b5a3d8e2c485de9eaf083c42a4f5580320282798c5831f8d3c7e43485509def0f9426e4ef59a8e160c6ab4ef38eba145429e4edd81a6333a1adc7ed06b53b5e12b8f849dab0ef47c94ec7875e3b5a452c2531fb1228e1298fd69143094c7c5407f875e01fa061c3bb0185227e0198ef2913b1d8c29e489b8afa3b72448c5851da1223e01a8f6287b70eec1ed488b858e3dfa444c2491ea9220e1d78f5690fb0ebc78f486f8be23cc242cc3b110b1213e01e8ec684bf092412f484580863b52421c03f1de9201e3b68ef68553093415442a7849a0a9a1f1c3b107c5109e1d9842684b7092412d426184920982179c24f05e50bbe12782ee878b0ebc1e243c1875e0f021e4c3af079111c61da847087c30ec41f04475876a11d23dac8070f69201640388048fb7201c3ed47a9900e1ea2107c84f041d1ec642787b0904b213c41247f9909e210a3cbc84f0f2d1e9e42787a6801b1fe400647c58ff21f123cac7f90f291e363fc878c8fcb1fe43f24827908a209a3c9c8450f2520be422882e90db21bc43647d590de1f523e4c86f0f9120ce44188329073220c41c48779122223a420c89110811fbe44887ee8fa722443e947b9913a1ee23c3c89d0f0d20fe44e883e906b227441a47ed913a1fb23f3c89d0fcd21a643488768fef21a43fb482190fa20823c7c87d0f1d18c644586308f6f22243db477b91121dea414c88910511d1e452874690cf227c3a3485591461d1a429c8a10e8d1ee644d87468c63219c318455190aa15423dbc8530aa1083e3db820e8f6b1ee410747878f6a083a006c78700191e0e3c1800c8f031e04006477b8ef600327dfc051096e3f82214c3b3085111ce1da84729f6f0edc7df4fb184663eda148c2911f613e9e1db8fa69f07094c7c14e83876e3a0a7c8c3b71f213e5e12a8f969f1f0ef47c74f1b8b723c6a77dc76b1df53d662f88f589fcb09047a44f1587763c52792c66b1e493c161dd8f049d9b0ebc7664ecf8b023b3a785c3bb1e153b2e0278eca9d830edc7604ea58a463a92157c255055d0ace12a82b2856309541584fe387763a0a1ecc3b707b10f5e1db83d687ab0edc1ea4fe1876e0f6a1e9c3b707a510ce1dd843288630eec2184487877a121a13ec25304f909e6129827884ff094c13f42b584aa0ad2247c3bd091d12261de848884ef094c13b43f787720fda17fc25705fd0ade12a82b687f30ee41fc43f587720fd21f8c3b907e10fce1dc83f2886b0eec21a4437877610da246c3bd09193ef61dc8fbc9f2b165478b4f7184aa3dc22b7c56f1f290e5e11c83968c27094c309481f80a2)) (q (ReplayFast.packedGroup 6 0x2a0c5378a68988304b4328814f18733ce41794c31a132172a08ec211023930a61a982b491370b24427489185e61f347b34815816617b440a482f8b5a0fd2233c2c508cd1e463698790905b20bc3f14609858a09822dfc6e909f115462718bf888e317e430e4467839a3b0c13043d18bee10d21e7c2b30aba09ea1dac601086d097e2ba918b20ae0972004c04f0092014c02885970b260f3c1e8858d04be003c008802d0012127470940d78166035a004cd2f189615542b98553196e11c400483b519de34a414482c9086a097421c87c3104e119a1dac5550ae6154c67483b51a4911d629681b90a6d0ed621b843505120b2412e87bb0efa10e48e284e11052193c1da847509920fdc68f43b580160ed2004cd3919da349c32782890aa210dc21a87bb0f86138421c877d10521e2c8e28d2107ee132423a840f02260024040447188e234c22a8c28922c911c667480b3076b0a24164825d0f8600be3c9802e84bf00b400891bd04be46fc1da4427816617b421343b58aaa15cc6278c3d18a230a4164864f1d9e1eec3e187c110521e4c434867911221be43808c43189a0c0462091a509c210dc29a8c47038e02cc06d425f8aaa15cc2a9802d0022003c8e091bf18ae193c09783b50492226c61d825f08e211cc26484e107ee10dc6188c330b4217b42718551187221a436986791d921be4775425f849220c441688290f8a21cc12f884f0cf219dc2df86090aa1226e655864f025e3b3c3dd87c30f8220a43cf886908e63b2433c889b09c2071c37c8535194d47162d0840700b60f8242cced1039a21e43cf8ec8903311cc40c88589ecf17bc1618f66a3871bac39951c1995a46fe2078bcca37b34bc73d812f0ae600b43278e791ae6336c6548249059246f442784730f861f04270879f10d23b2433c889b038e1be429a8e72a37b20c43d087c5029e3b9403e8bcc9ea73d4c76751bb8f42053a8dcc74f0e9646de34a8732a1f31aec87c43f187e20fe4032842290bf02cc2f6885f084d46d609882f3235609827eccfd9079146ce43491b185e6210c1be8678a35f1d941d191a10d8946b62c286511dca0bc48d5c7dd0f7541d61129074a3530f2440987c504c1469609891a4a34f161c0208260a34b19642395163a2c621528d1c00b05e546864028886a33f1f743fa519d8eca0e9a579c38315e5466e2aa85650d3518462f78610a333008400980e6a32f00640735195804203aa8c9c72f0c4146462c485dc9da312743278ed0a31f126433b518d881e168402d85cb010211741f04ee384b63b8c308518b8b42191420185ca9eef02047bb85caa3131ed441e910ea2870d548a14817902e109a8aec70122b9461e772903d078946160f780eaa307162430e5181806a0f1c7918080a2ff157430c517d8d2e187a8bdc5910d36159430c51798e5218628bbc55322eb157430e517382ee43d48b8ceb9033545be407865110d219da8b6c4a519ed45ae0208ee50f7a3db63bf8f6ca2d341c477251678162035a15bc60101920ada40cc82d103141662bd905904bd4596019825ea2c703ec1075139825a44e28b0c5b900de09fa8afc5f71e0945762c082611dc63ada8adc01901c920563dd87c30f7e20543c98861084e035c22e8610a2b341cc0eb515789d63c128aac06507ed10a605b85f10851453e2cb914ea2a71f044348672a2a3197c34d514f896a3a0a8a6c1430cd60bfa8a5c5f70c31452602483d6a28f16347415145a27e035a8a1c003000a0aa43e682f2a2830d542f78f66a27f1e3c3df513d8b2644ba89dc0bd055d44e60a7879d04bd0f8e20385a100b60f8a89bc5971f4d3db61ff85a11ed944d632c813108e144ce130867710d21f02898c049082e0f5a897c0491fc144b63288676a257018c13b51298dc21ee2893c7e70ff5449681e825ca247095412982e48ccb19a433251218b2e3b0288fc74b09b944763a68546a237151c10a844ca233061c0d44eed8d4605dc268408381063bb4772481d843a04f440e511783861bd427e4f938eba3e4a88ac0fd01fe00aa889c1b50366444604880890055429e12290a6a1cb1ae419a507f8ee6151a826c385054a41327f2c24102023f9483f82e705c61d341d58393068a4392887c1770d46133a884c2ed0cde0c8244cc37d113141fe12081011fca02f48878345221203841c983ab066e1d24786856f04aa018c7c1802b0aba06cc15a907f0439442619b9108a21f0ba43a683ab071240fa884c3451fca02f412a8101048244241d587490e9a0ba42b78f0d0086018c7c1802b0aba0ad40dd82fb06d544365fa8459182d442e31184dca2130d147f280bd02020e2481f82b50aba09f400780ea9df302f412a8ef8a20f02f407551058d4a1b0a541c45f08a62a0a537c45914dd3c3e11381af0a123c3c29e510382ea44063528326a1ff33341648d52824b0494607507f84aa0aac83f836aa1fb3dc412a8501018a06f415a8567005543ee6a78e110592332287cc19109bd43de116819ea1eb1a8c36250f3836607da09ec141027a0872878c47f0a65408e0d79022a1df11dc26b50ed943e14544f5488b91163842875c13f1dad43a609a804502e1439e1ca8f46a1cb0cdc45290e3801e006407550e1836e0e340fb50df8476149c2a050dd836e087286dc1b706d9436603c9066a1af058c0d45085856618cc84250d58c76) (ReplayFast.packedGroup 6 0x47e2966c1772071495e352925701b94b2e58292c5a58a2c72964c38314754b1e04e8422a58b114c58a4fdfa03e3f7a928cc8924a20a82346c74d0ea61a32961c14903b54b062919012a2e345c4362520783220cd2847c539240d33be8478ceea57f05fc26752bda24e40fa3c6c1a508450f8e03982a08103016c1f1878d01014aee1ca861ea573439c30f52b780ca112a95ac46d099d4ace11b91ea9dc33b840cf52b18a2a4abe1c18f98a55b14ac39a52ab8a4a131a954cfed0c3d4a9e0c5848ca54b0bd453752a385ea29bc10b8334951f05d41924a27944e0dd454752a189fe13e40de8f7aa53f05d40cd527f86f249fa78fcf1f0cf14a763f48326a53701041e45299826a064a94bc3cb0d32167294ac3e50c794a4e09f821c9d7b1a940ba8ebc8f171e2c0405291833e3ae4362528f88be26fa946c0411dc94a2e34a859ca507010494152898426151a346c68d0db54a1e42087fca50b04f42465283a24a483a89fc03922ce44fc12e50bd835e1ecc85e52819956392c2008e5ea36f090c3a68542840b11b473741dd848644720edc1db040607720d0c7510e9a46da0cec1a1040a067293fc1ad1f5549f610481d6a4f71d3493cc3931d3d49de446870a9e3b3ef478e82e2a4eb0fd408482e2a4e74954037863b23e549162aa85531e924912938c765207149be8ef80bd071a03aa922d2450241496605d9258a4db02fc073526ba49e3e12934c043249d499e5fe860d180149963068bb6a4c718345ec526183860dba92ac06f04f501ae0359254a497013c07552438c1a2b4286cc7510e9a1d4c30982e09d771a9475d90d89e4701647915127820a492a69bc7650456449a68dc7510e9a490a1b0c21906c20b8a649cd1b192634da7b3c3a31ece1ffa92fc0110032029a7abc6a502ea3d5a92ec06300c20cd28adc00f22b5496e0f780e8a4b3078c0715257a25221fa92ac32f04f9494e0d184dca4a301bc1fa524f8176078c075524d80b64602893d103224e0e8a62ac03118a940e6115903886c30d84062903ea49702f4171524983ea131a923c21b02354916081863ca487149439852418e9a1d4c36d40dd8d4a1b2206cc0dd00060362791c0351e4548fe20a8065105d3c8e0408f2310f948f6440886aa4770404171523985ba18f291bca91153e0ddc5475235820248ce11b8122a46302f4073522f96462ba41bb8af6a45b010c073522b846e07da914cab706f62a9a913c03f094a1944798522580ca0fd2911c4091e7d4886328812d05e530c661883c4a42b15542a99214a43f0c0c1b5521d82a2002c06d521b846e046a90cc12d23a1485e3dc887f0d89485616e827b00320aca771c5811dc546d632c91b49ea700e47a94ec78afe3b1a12fc03904bd119e01c846698871d6462148598afa216289cc03d227145ae2bc916aa1ff43fc70d50b58eba42d286cc22921b1479e11391e6a353161c8d4489b8492226a75bc57f1d6d450616091409ac314346b0520f8b0e483a153c2c3054d484e1bf9004a0a308948285081847642027dac76f1f693d761d78f5c911f0ebc447484f8492213a106c6a5041947b602391eca4230d141cd520f80820f12906c211043204828ddc5792375482e0278ff8a413161c25091a8a40f2b1422d8aca854f02c42f782a6a40b40fc15750b38d7642ca901c5a90b561d52898c58d226148062c68ec0a3fb14848fe43258d4a0c928ffc0bd01720b9a8fec4771d4547ee11d8540a1af08d486b51f980fa43da8fbd1f70816101471d51f799360ff464751f5853e02a28f9c5b107e93d96034821c8c5f18bc230845f13bd18be4ee8463181d110e07d862f088534ce63981131991327611b80ff0439324e24f84a51a6532267b28c89193a100c6494c899eca327464451f1825a3b0a64ec40907fa32728f7c305060207ea8f6c29d1e413f367c0827d03063f328f5c103043947a6115819aa3cf142429e51e58a2634b28f1c6010192148c21b51e18c6615c2844c2270ed642228d4c0412351477e05e82b4a3bb1db436d51db847a3eb48549110a3b3089c0eb51d7844e0762829c22520a547563b190f4a3a710ec5f851d18ca20bc28e7c65f091d3b0e01e8ec31dc9097e164825ea39b43d48e5c83510fd3c3e3b18f0e9e770a64053486f8492213c79d886ea393165c74151c78fba093c3db82f30bd230a23cdc03f078e20243ee812d05e2440c7cd47898f121e6a8e2c03d029d47061498f82a2d301048b4481b817a0aca3c6c78d1035154624985508107016404151bf8b263b028dec16d01d1227e02c889e9f23166c7c843e188760f828ddc40d10f946ce2fc82b4a34b17c43db518d8f2a036a8c5c23322ff1dac77fc3a71dfe3ec28b2c063014d42660288fb6a0b715ec01c8260a0af138c8d243e180ba169c1f047858f0a203a822c55322fd40468dd88129f830e6439940f988b2286a07ac0f501f21dea7b3c8810d913ce67e086789e4b1cdc18987309dd703ec82d4ec98efe131269cc769074134a6821870c9a4f04e42444d218ca204b41e388091026203c3ee87a123651dfe1de8f248efb202c3bf88130f1a20243be918c9a3f01941f94cef8eba1c4a676c6a302ee1d941d387ff0f4a20e4440819f09a2101c3644c4f8dea070c1b64c4d8ebe1b7c8224c4780de4042621c5110ce22a0e44e8fa10d8929be1c78d6e94d3))) (q (q (ReplayFast.packedGroup 6 0x37c0f8937100553b5e132861c96af1da41d34a459bd2353c512c58725051df63be90350be62d7430e834d0c761df408f8ed7068a01cc19c86050c4a2d5c4f690c9144a164c34a8a44a58f11645e54ed796ba1df4080811f0126022c2f9861d06721a542ac85570e9a090c9b9875126ce4bc419092931dad1df63be85f30c3a164c2c492c6a55b04b48d652519bd237d47098c7300b633d48c0477d96ba1df404980eb0526449a3bec5f316ba044430e863b0c720a042b982650d2a164c2c4925105424d7495684911c1e37a46fa8c73006a1df444752ada66237a46fa8c731c26341c02d84a5230149fe1cc87510e9a4ab22a8ce0d1bd237f42a88e029c0337b470e8e071c0237e424c843b17d9491620184091bc52d761a585f316ba18741cc823726121d443a6855b04ca4d5434a924502061cd406f81e503e2048c10e8e9d02760c825aec34d16b92da609b817096bb2d741a285f30c3a09942c48bb9013a07745e04a25944a3a245e94a25984e2da4512936102ea40da5aec5f30c3a09942c48bb9013a17cc30e82650b122ee403985930d2a0d1430281dd219227b4312833916ba29164f687510e9a189493f85030e6a0dc418889ed24fe140c3b283a7100221b4401884d0ffe22042638a44a4ff1d9477f4b5d8eca0e9c400886d0ffe1e9460793a50b86283c8338b5c97730a8408f833921c64d3a5bacaff14c62dd493f8bb8a47b0e3c98890c704ae4782863c38f05fa4c425e0cbb11766117c5cc4b5796ae2f148638bc0a3cb05248f24b5797662e643b085c316ae037491e864aa75300e482c53a790da192a528caef14a20dcc51d53a58ed2192a993c7690c9621c48014af186fe0dd45784aef86fe0dd4577513f857644fa988cd5d262235ba545c9ed073e0e9c3b48a8a950f200c42687ff11021d9429e8bd316c24b9460744cb8d46132a522c765148a2a1c7cf932717992a1e607864b0b862f4a522ca45264e299a522c765148a29b49728a86a7474d2c0754a8b95160dfc59953a187720edc20f539f87720edc20d49ed93d208ac11289ec8287050c261539da5260bfa9cdc2ff06414e663418f68a72f1d443a6935925fa1cca9cad0c10a654e4e4028ffa88fb11f429b52958b624a529c8c51f0e613e4e33885111f2546868d086c6a71f08442a3538d82da07fa9c5c5250e694e263418320a6eb1d949ba5387865e0a829c2d1a121e94d9e3a8874d0a4a4d9a9c1c8770e114e06949802aa6ff050c246537d8a361cc27b3c6a51ecd4dee2328bb287df0fbc0385379891e130a9bbc2f90cd94c8e1349322a6a7258c9a98954a6eb1d645e153738e5e3fca9b8c321252704ec9495001848640029b7c29306694db6020803d1a2d4dae12b813f1d394c261dc9308a6d304e40b853678d2e1cd29b2c5b107f14c261dd930926c7040c22553618ec61d945df4f678eca3d9a778c0331de1366e02d80591b3532a660b851514f9326e654840f0806326a654cca9080a39725b3c6a30d4a2d9a4f4c233044e08b44f4532788be14ec53e8c1514364c9c5fe52fd8b164bf2923c213248d4d562a99354a6bf05245dc4bc7978e298c1be8b74a6bb01bc8f9510ba5c2442a987c213261d2816502822114c14cd63309334a6b72ecc5d8845917514d662c492fca6af1d443a6920325fa4d562aa863c972306bc0d68b90a6a7114c4a253518a1e3022984c56126114d3e3a8874d26854d3629984c4a69702ec05c821ca11f423c4d3534980d20fd296ec0bb25b94d1e2fd82b2a4a748949295345818a08729a1cf8104fd4d06398831d0e6d4c063519300a67f077c075533d8ada123299dce83023d4236108908ca6730ef41db84bca66f438c13f5335a5be130a999c40d186d4cc602580eb265f00840b84b9b88762e6a986c213261942d6370837b21694cb608190caa65717ec15853299076200a084c019021240fa5fac45517e94c9e7ee82091f554bbe29092eea64b1a0c3364fab82923eaa991c5bd05411fae19287eb0fce21343d3887f113a066c25186c4a6430fc420c531f921624242b8531d8b52178298dc01d07e93d0611283831e82468497a53198a520e6439b53178abe159431e527d844249f41d15315829208ac1c185171e8249f63ff88030f4a1ec493e517182ea1a948b852ad8d2e4ab28cfd19f070d4c4e78b80ed008e047a86dc1b721b54c460df82b2a61f086c091530d843604828b1c1750d4a458a985c47909b54c262b3863ca1b71d441c690db260607da983c5f30c354c160db838d05ea0daa68dc6971a354c0e2fd881aa5f71d443a692faa4fb49f40cd4fc18ea21d347e05301a2521b841be888d911a1c3297fc5a90bbd4bf62d485dca5f71ccc97cc5f30c39478631b91e0a5ef0bf41b54b3587062cd297ac7590ce21b12979c017004a03aa978c13502e14bbe23e8ea2a5db027479a52eb836e29ba974c3170e654b9e3a8875308f21a1433652e58b860372971c3110e65487e187921ea5c30ef41dc84d6a5bf095c1de866b0ae1401e1099006a5bb079407552db8086029a96cd2d308f2105496c84da9fbb08b40a48fdd1f3d4b6610981229537170c2e48a9aa5af0954129923a8d97120429746c78d961cfc36352d58d461b22969c47909ad4b461bb86e10ce21c32087c10f0439267e113899ea54f137495384d6a59f030415951f982ea) (ReplayFast.packedGroup 6 0x1df62bf8f2a8b432dcc53042639c2236ac7098e0f199237d487d8d4f1a0e37242ba824d0bde00dc1d885a120aa0982040c34b069a020404e82630c7618e491281010efa0a043a8874d204a1a5c399838f248a47b48988297207e449c6fa8de907fa408a922c6350c761d343a886970e62147c21892099c2237d47078dfd0c8a474a812c081013a098c31d8639244a024c96b83d5204a1a5434192fd1ed218f44a2502581020a7c3a687510efa1cc42818081012602741ea82630c7618e491283451e45408e87d8a449e471d347f8863d12952df63228bd48103098c08092d70efa1d443a68753010208dc1cc811b0e6e3eac0f2801f00524b8410e8b5d8672064a040cb7d04c64b5c3a6877d0ea23c8c2ec80810d2e4bec3989023076e12ac7b4830116b9408e131808116fa3c8c2ec810125ae18ec3a9811f273e106c8718f6925b24d92040cb7d1e461764040826325ae1df43a890230d063da41de83bb25e60474280852f1e49408e5be8f230bb24cec040874d0ea21df4398852f16fa3c8c2ec826325ae18ec31a8751023e42349cf841b21c63c2c2808f6909024d92791cb7d04c64b5c3be87510ea64e847928fab0e5a0c04791902504ca408a812d3a10ea21d4c94b90239ed219b425584229f571d443a6873303424e62791c77d1e4a1d345be82630c7618d41408751023e108c785914f1f22013c399926f1c1e38446fe8d4f1b5619142f682bd1dc52ee673f8bb89d030af44374b7d8102098c080863b068a1df4919811f1e4a438c28191f318e637d4202894b92962f02040c26325ae1df4545811f25e6020434a93988103098c976877d1a36040431d811f20823c9428d8a8b21c647cc979863504864b5c3a681110ea21ccc1c791df24760a545be8f690ea21d34399828106022d748bf84c9191231cc6f480350101369e6d38d52810331cc6fa80811c1d369e6d782bd1c35098e1a682629493369415e8d46940b352415e8da6926337bc6fd8e1f1c120ff424c8bcc84c7098c04e8093068a1df45248237073249fc7e08a8b140a4e5c1ea932b1c1e37a47088dd91b560b043a687510e6e140c9848bc1081224c49654a4984c602743a683450efa1d440ee8a490d2a45246f48e111d021cdc9a08e0d071e0c7c6a7932b1a0e482415e8daa9d031a548a48de925fa383c2818df9978210244a5c94b17a529264f487510e9a1ccc398838f204527b65248a5915ea0de45b6463da48a37b41fe8df884c70d343be826307323f0411b8a0526563a043a687510e6e1be408f908d261e07c48a78c9d1e460fec20d85b10c7a17a44f64e7f9cfe36c415c8d549e471be49cb91f3191238446d585ef13d93a0611b9026971f17ec31e4b759b460b0c6ef4a6d857e3a046d849ed9c2231cc6d58dd91a0e37a416080311d8d27a64f689e884c71d347f8811f068a1df4088826314da3c949aa83fb26062dd41408503171e1cb4812851f1d06108c14a8f22971f140c98187510e9a1ccc8a784230b7a1d443a687330cde2dd45c74bb99b46377c15e8d44971f4a0c9ad4a6d823e283c984877d0ea21d349ab877d2612047c5078b8504c61d347f8930316ea0d14281872d204a147c7d5850306e21d4c9878ef7023e283c066874d1fe24c243a8830f06022ee42ec91e11d0619b420d846b07ba2e3a131c11f141e1d347f89309068a1df43a88a6d04c6087c5c2935f0e624d0497e8bb8a6bf4c0c5ba90238a060dc419c93710a3e4d7c811537186e23eac9afc7df150e43225c2c7510e9a1ccc0d08b84a6831d443a69340a04b0dc481290229f570dc47d55357a6ae1cc2792c7510e9a3c92941c9ed23424a0a9abc695170b1a0c8f04263a61e42348f5811f26964d5c075826317710d6e4f68f9914f62e140d6835aa6bb29f422a8a72972b1f5c7754b7396e60de457e4b938a122fe2524ca4906fe0dd45734a4994660dcc5244b8f9dfe3e645c98769200a41d43ff81ad10722e3c2658b949727309c5c98765178b06b483a4bbf84a2098c0154b758ea21d341c78c4f0e661cdc34b852e86b741d40ec873d0ed21eac1ad8b92940f2f145df8a0716e94c961c7836ca1b72ff42898a7c9f572ec45da8a031756296c5b781ad1f55408e1b8838f073227a45d88bb517661d8429e88470fda2bdc59e8a5b16de2ebc1529022a04b1f7c3fd87ed1f322c746048b85204a2d12862c22b16ad281686d830d218927a64f48a04a6330dd41bf8ae889df3b140c884eea5072e247cc8c109dff29ec5258eff146946863b291a1074d48f61bc8b6ea2ff04f42444af195e228f41b98a52941f005401180ea9297283c8bf49318c6e18cc3a8874d0e660684341923d263e15c44a589311dff0dcc7cc4b7d84ca1672545c7510e9a4c62507c2330456283a536ca8b26aa3b0498180cd21c64d6c9ab91f319121d443a68a6d06261cda536c9ed0d2e140c396852f189e29b45c487651dfe2f4a545d3551d824d5c06687510e9a3f04399873121c60dc41c7850323e632249ad8a6d8fbe200c3d88f9914c729b48298b7c8fbf27b43ef8a8a940f281c9af8a62a3b306bc28491d89e4736246f48c731c26160c791513f9a9e36246f48c730b0e3c8a76bccc91c1e353c6d5857b227d2d763a8875326491df61a585f316ba3b5c3be861d073208dc08092d70ea21d342ac86950e6a48cc7a4808b0126)) (q (ReplayFast.packedGroup 6 0xdfc5164c2380fa067a2e4c5c90b8e308a676c22b19d944fe9638bd4a1d72bc457f507195f628e41ba8aec95332a448c58a989faf43ac1904e3f827a3dea0d0c1a1023d35ee2c992f8964b2ca45938459164934165fe8bfb08b22fb2652d1a70b0e01048384c6d86b60d42628c5831af5213e11e81a88d1b18547638d05094a19e4434880f241d18566d28d031bde37c471f82bd0c2a213a1d8d1a7207a483a1adc329064106863a8874d18a21a340d08733229e1cda0d0c3130d1a0e6402783b718a206840408f1706b60fec37c81110ea21d343a987311d06438c50780eb1f7e124425580ad1f16329435f91dd08220c046a78249227e31ec6368c59187e319c2c2867b0762017401e812d1fad44fe6c4886f14c643262c28e1e994b02040d0868d076e0e643a6875118a21cc48718a0f1d0612ac7c5804f16f244541ca8fc919493e2e3a887530b6609f477a93771ed11a360d08c511f160d6c04081111e2e0fec34646cb8ea21d4c31d8f6926ca19b497386ca9f173e2c2d98081073243242d9835b0102108c19e85dea193438c13e4d798afe15e46bc50898af616042c38e509f1702042d98f8b046e048c0808fde9f17094c97990e31f563bd62d9827a9c03387c2528d0c994b0c043a98351261e0cd2628c1a125f131261429058988b3bd42c285871be113be09e848d09de3dea5bfcb7f188a312424c8c5096ff2dfc252849b19492dfe64b849d191921be141933a83430d6c700858d08421a545bf8fc106b638045bc83cb0aae1d440d0804f249e482c3a687311fe214bc2808f7b0ab6156488a8f910aaa0e3c8ef92951f920b4c998886e9c030d6c700858f08453806700841b06b521be4378d4e9d03147c9bc4d05808234346828cf90bda3a02763c0411c3e36cc2f78e81857a3b1a700c35b0aa60fec04081111c0249543464e0186b62dfc9cc823d261e15540d0838f23be1d343a886950e623f042a983fb0ea60b4c31d8f1d1e16136c7008f8b18f2314c63d8c6f18b63a0461f4f8b9f16353a437cdfd1c2636ac6838f2310dd3e2e019855503420e3c8ef8de90d2a15cc78783c710261f141308f239b560af47084f0f9bd23c1e70984a51a0d380602584af26d12d4e7008c7716a6314a700ce011f1634ea700c289050636325c2cd49249a351a5bfc5890b26108c1ad4b79802646525a9c289050a316259ccc7918a60af462d4a63850649ba346cdf9227d0d6e1ad868d0b5202042f0855503420e3c8ef85e50d163f048718b85019a1a341ad85a9010217842f2868b1f821d343a8873103420dc41c790e316f2298c2c6855526aa040c9b98fc90896147c8ab93311c162f32531c5030b5202042f290e7105e4e5c31d821f04860cf455c8bc114ce0e7c40187b114c6475c829820b16fe2ce47838b529bf331cc6c48d1b8506353a5c2d23b067a09f25bcc68d010216a42f0858d250529a62368e02926317148d0468d8d1a2e146fc835b010224c411b83991516048c9cc81011e2e4c0c5dc92ca92631a345c28df91e1e0d6c87380cd01021d443a692f3141e3c8c78b90c9071e24c479a8f6917824b2c5e98b790d0629a40d687310a064222498c08106b63c3c987868d170a37e47918f1721920e3c981893125962de459f93711b4e0a9469f828918b524c698b874d0486346c2a2851b26961cb478a80eb002612344988b7d1c01432650792f31f564c0c5dc8b049e4743240d04df9a61e42341ad810323d63f2411b9363017e18ec98490e70ea21d3450780eb009a4a2c8f086830e62140c7914b858b624e5c11b8b8521c647ca5c2c5b1272e08dc12183b90d1a0d6c3a8874d141e2e148f086831bf21cc25c2c5b1272e08dc1ad83b9141e2e1434690c98d2a0c3c2ce4f0f950e1a36987835b0ea21d343a98ec1224241042a993991f821cc4255821521c6482c26d83f7089648221adc081216e0d6c2f9838f23be0e643978371019a1d4497c90e30aa6164c8db868d1e164d548468a87247613fc5e9827d14d23c3c19e90c89e1f3c3c5e8468d810242dc1ad839925f21cac31d81030aa6438c13d90e701021d4c9878fc923ba1d4c180868ca36f020485b835b0e5e46da85bc5a90b12178277fd2a1090e1542577c2891ddd2a1e5438409081e31aa543cc77081637b2346c33506a10d6e3a8874d24a21a5c39a850324fe4c3c84681dd21ce4be487185932732087c11e835b23e618f49af435ba5f2154c93f90e3019a02043a887530c76433413d93250d1a2f04864919d0eca200c4268a87216e14f41ad8aef1dfd494684b930f03ba02047ca81110ea21d343a992f90aa615cc34a87351bf24e6411b823d26620c8492884dd09154e66987908d024647ac08093549bf3140c8739397047a383c6fc8de8a72f4c3c846812323d64d22928cc89266249449c0cc731a9e0a247074bc586ea2f124b2c94312c3258422f8964956b2b747cc8ab4a6ff0d441809206a6e718cc7829362a6e32b0455d8459157d4d7e3a8874d0d2e1cd4281894aa6af1a2c8ee53418b92171c60a533b80b23bba863c5fb0562431c2b84e9b857a3a6a937c05924dd4bee2ba8d72a5b30b749a3528398e6102c6f4526f8b023bbe0198eef1dc9491612b9380a0ab00fc2528f30a04b0c1c39946158f861efc4088861241e185415e8da48cd719ac9bf5023807a31125b9c5811dc9) (ReplayFast.packedGroup 6 0x4d5498e863d1fe2185698b937086c306841ed894b02021d443a684ef0e6606840408615047a068c19d821d11420d8230ac08103420f6c3a8874d09de1ccc1c781010c2a18d418092c7204a497c15a903f11420cf42f282628c2b1d443a68043257a2284031833b014d0f6e0d080950d96185420993630d1a1a5434b83da8d1b1d4c0d084ef0d9618ec30a841726ae104c9b1808125c6025404d87510e9a1ccc7e083951ff24c34950461581020684365863b25c618dc04a809b07f613bc96386f90ea21d3430a8f09082a1ccc7e09363072a3fe498692a10d7e154230ac6cb0c7613bc7a9808103424b8c7928503204a1d3430a83131fe2439c54c46158d9618ec2778f530102068497183fb1e4a140c96390250df21d443a6873306e20e541808ff1083211147088915188a18545038e8d0c8a19443468d52922b4c5c55a46cb8342026c2778f2501021d4c3658915082e4d5c4fb914f21ce4c348eb49f78ea6068448a841726ae104c365874d013613bc04087510e663f041ca92a1261a482c904491593ee1afc2778081122a16a478483fb258e1be42a84a079d8e355a30acc450c2a351a4fbc7510e9a13bc04089150b523c243998395071e0684365809b25fe4a849aa8213043628ea48ac4ef0ea64d5c36581a1011a026c04090e725420d440c8935e8fbf2c5458e8459163d1b2e3a68ff10342023404d84ef1e4a140c81280810ea2094c450924d1dea0cdc19e86cb076e105c7d58371071e0e6418987df1c1e353c7088645140e3e6479189f68fbf0edc12992971e391b2e27781a101361d347f880810ea2228419e85b30d963c2439983711f8216f419b826900e64d6c8d387df12270a2c476c7c70ffd1b2e040875103421d34450833d011a3bd4277924d04a640943658bb91f56383c48a89130b8a23b2365c4ef204a02043a881a10e9a22841948f2507320c4c94580810342023477a874d04a63fc420c83b90d952aae5558a2e95e32bc45d94aab95560dd45584a3b947604827ebcaf7263228d251dc101257927de4fb8b2f14762bf49288b269d134c0c744845317e13bfe00a801d014d38a671884091c5139168d48e48929701948f944efa1ce4be42ca86950ab6156404084ef216e06843a8874d129608dc1cc8fed0e6a140c77f863b02064b8c72291131f17068c10e4effa612324e8d08b9892974be42ca86950ab2155c27781a101021d344a5863b0206324c7f88eff047a02440d281a30676022410e8321273a06fc9224eff8ea21d3497c86950e6a140c9718595216e391692f8f731531324e040894b0c760684971810325f216542c985530ea613bc85b9357192608f404881a3043a493c9064c938ea64dfc8aa8d891a9e383c31e82851571252e97c85950d2a15642ab81a10ea24d540808c93129608f404881a503460cec0448fd70439252e3a8874d25f21a5464987350a064d5408084ef0342154c91285950b261d4c04090b726ae0d444a5824326ce43a4190863d1bb20bd44f6494ba612252a649d2f926aa040427781a10aa648942ca85930d2a155c3a98081216e1d443a6872f06223fcc2638eff047a494c19d8e3f1142131c8d390c7192639145e64eff89de1cbc3a98081216e4d5c0d0875124be0d441e890b31dfd13be87381a1012a02047bc84ee9e3b12ac7c545519c26341c7e28de889df17cc8c185511e3a068404d80810ea64d5c1a880810e9a3fc4281872f0ea613bc951932b1533353c7078dab1bb2362415c8285153113be6bd872f0342023431d810126ba08dc93f92f90aae13bc762935fa6ca10629aec1010ea64a8c04092bd144f353c7078cc91bb236241628285144d15463a685f30ea215449ae50c7a18e39ca98bcd4f1c1e0a146c445518342026c2f980810ea61cac2a88351230647722a8c1a101360c441808f1d01021d4c19e937f0aa1431e6cf82851ae115463a983350312085c3958399034202543a892f90aae164c2638f7b09fa4c347fc85509e3b0684046874d0be602043a888a10b6601ac77a8329218e0cf47b193170e5e1ca46bd83211e3a4d7c30e4f1d8c761d4c2578f1ca6bf155c31d81a1012a026c3a9935f1e3b136c78e8418a6bf3e3c2919368a62f1d443a685f3262e4d7639a86950c394c5e188808103421d347f8808d1dea18ec39592f90b26131c7068d0f1a094c265e0918b26073a2460752e98b2645221cfc19f1fde0e7a973c5b1088a4892971c0631de9461e10b84fc9c8b2fb42298bfa89ef031c27b81c499e74d745334ce78b0e01048c34a9197560dfc53a4a27944e2a42649ccf319ce0a146498e450942394a7e2c583007e12947e2867a997b33341428cbca5974b2c6ee51a7a34e2b32687d2e31a1e127c68152e3894612846f852cb9a8a0a146c251a1a3162f4a65dccbb23414b1e3a8874d06324b8a950c351067a1d443a6875323ae0cd41808732a52b090c79651d7a3ae0d4293ec5b304f121c64388b56a4df12ac7c852518ed246da91cc5b32471493616e8f52a42b15ec203805b1ddd475e1838334a36f052493e50c784aa02042d9921505ba4c2486350258ea21d3418792e89ea71d443a685fb26560e3c81293109d3704b47a94cbb9d3635041618cbaa34f2b2c22c8ac4a34336f466e82bb1ae929460bb84cc8b4329442d05195847a491c0d4487190e24e928abcaaf1526)))) (q (q (q (ReplayFast.packedGroup 6 0x4edc2b085670ab215ac7dc856f05d2206c1ed53b7805609542b185690ab609442b683da9c53154c1fb448984764c24244900120fa10ca698c55d0aaa1772244d1fb1fda187c293823b0a8e1d3479793091e9a12248f690fb17eb2c5458f84551609122668f908b17ea121c244865f027218f47878bcc97eb187c69881f317ea2f3c5e68b0517aa2f44931846d1cd92fd69dd8bf51c52305c1c08bb297eb38a45fa845507022ea2698d3b70c3e4ee469893bb962a115458f53b997fa11545f64d319a624ee46058bf1180a11b41ef8e56a77318345fa53b78c3e2f345828bd517b218346984f2584aa3c929dacec51d414dfe070900104764c248fd85270a8e1d2c0708095276a4edc00992250abe12349bf53b7a61a13729dac23b20fe0254008800f0a8e1d349848fed07e64cac04980950bca004421993b38c3e48221f9c3f307ee3d342ae8436a76341a40fb40db806e073406d45cb8b46172a698cd311c96126c73641cf839e32d40e88cc2a75f29d4600851517f54b8e02992e2849b0934058877a8f231e440a7518580964612677c75d19dd4eb673084991cad193e097849d0c9e11ca9d5c70b0e86192a9d0c1b9047614740fd50a18a1a4282420c6af09ad20de42088368c7318e43aa50cb8482432a9ccc76f0a3614fa0e0c51b1d6906f60e081bca5df010c9775397830e1ece11a81a88e1b1ecc3865385848615029bfd30d09b54dde9978571085613fa245c1c32066122c9bb537983864dde37a836aa25f10648978420a6eb156c2b6869aa6d3162c34d43ed8c6e0fb422753618b2e0f4a98fc3bb0b224c7a77bc74d0e963bda0dec1bd00554d7e26c84d704361d4c2275073846e3cb21d1d0730745494e3b79252a6bb452408f53558892112c3a9821b09bd427e224844b0ea2427a40ac8151d9d40ce0e19032a65f1bb43788570a657040c22740c7818e10da00ac015004e05c2992c011265d4c7e2fb8570a63b41ec30f4f3b808e3cea98dc76f0a7d4c663b99250a617019420980a6a61314748fd502b83e240aa177c65105dd4c0e0328418a5ff12bc7c752ef817e00aa973c0111fc14b8e2cd83d6a5a702e405f844c85e3196417842b7a6560adc22652c784824cb2358c6b10ea90ed606483b4a17f01bc85f52c1847e1502951c3990e714a8600a802301cd4a2e742827ea17f16e41fa436386c642fa93fd27f05c944ce2c2913293ff01dc4ff4ebf845201dc75f46678cce198c3aa527f820a0ad232ec65d0cb61d52939c2951f4949163b29385074d3d0e36f850b0e1120661178f428cab05640b48fba85b30dac0a286f50dde121a07dc0fb05b113963b58233074e1ffc44086a30d9248e40bb92450b861a8c3b5823308b2190c8c583a70ffe1fec3d288390f7247a4776910f0caa1394097805b10311aae35686ab0ae149561a7834b0bc9494e292853ea4a31abc36d524d8d5e3bde1f28ef70436113a922d0f71fdf3fbc77d523982ee1a8c3b283a70ffe1e9441c888123d2443c24e86c4a3af0f9421051cf9fde2d5a874c5cf21d1468637486e50e9e47743448687254e0fac37350e98baa1b9a867c3e521a9021e26a806d07ed021635784dc8003021c0008084a18f160c42186511e712b6e56d8abca16f16d43aa503fa4061772812cf5b03f13f062c983d89f57166c1ec4f53a24600ac7dd806305d13c9612982ea8f3b131c8e784be874b08bc1d2414b8f3a052a78ec55f0bb937ae2e186c89217158c98d49099212242c0154d0f8abe4d22684cd0f1bd638642528d089bcf12846f34ed18dc2054a763c6bd0ea934d628586711a693a3603280a495b72b6c2e18ad88fb337ac702849b1a110a9602883d4840f14ac39c42038e921d3c36d415386e60a943b4862d02a60b5c103820b219d054e3ec87d70fde1fec1ae82032005053611f907e800b054c002814c945316242ae85f51e66177a0e9c3771451073e0e781d31a012ade2c98618954f28ac55b837d154d2a361bb8a8c9af3333455ac2bb1b5d2a662be8ed090b300dc42c4a8b8bf648e251dc5871af11df6302877c944f1d8c9ba4a078dd64c9248ac6b32615217e3b09360903b1acc969468d8ee63fc231ac6ed25dd16ce37492c08ae716e492a455187722072277c5b324e50f6e5dc863d263d0d86009801b014d06860238f7881030f6c2778f250a0640940d080810e9a0d8431d92e31ea615441a3834f1fe217942b98313153115ce2a88361047a06840d191eb0e9a13bc3a88733012208f4081924f024115461ed84ef03420204346874d06c23fc404081a107b613bc31d8f5325c618dc7928503258e409437c87510ea61ccc1ca89150d7e47742f086350ae610e442f855113ef37a41fe8df490bf019497380a7008638446fe8cbb10be332248ac3710bca2454365ce0f0c8a384230ac2851b1d0d861ed84ef204a068404087510e9a0d8434a86970d164bf4365833b11423fc47d3894b0c7a1852365c36107b6068427780810d1b439c34592fd060e0c4c7928503204a1d4c1a8925d014e005400b80431f564b8c7a992a3144e2a2c54c436183420f6c27780810ea21d34399838f06c21a3411e833b114206848a49355020228ea346c08107b618d40d080490ea21d342778733072a1d4c053806300c2477495046358b5216342f043618e9a13bc0d083db12964094040836125c6) (ReplayFast.packedGroup 6 0x16fc858897909f2260c10887490a8623824a8c8c501320fec2ac8561069e178a4a4c3b71bd124262ac8567232643ea46cc0811ffd23169cf8c73076e0ee48fb88c51a9e2364479c3171c2523660128029003e005c48488f305020ee46fa805b077a380c1db8de90cde160c24c91811292044425e8d9d02da40ac46c892181a63322462c3b71bd2161c9cf8c73077247dc47982811bea016c1de8e03069a0ce41a2834b1dde45a44a889211276231424c849b0eca08bc8b848f3803e15642b088f319ea353c68d82891b12383c13e833d1f4933d61db83bd062e0c547098cf509862522a0fc62d0c56246ca058954a5c31a7435192e112b9398e1db83bb077a38f424c8e62a83b0eec6fe541b876e0ef4705498b8e9e1cca497c92f21f2262aa0cc3b907764d8aa0bc52b24f31a5c39c52118a3616fa071c0e31fca24ea85ec33104f925060a38d9c915b18341c290bc81c7038c45648b3925643e44c348aba1f2248a071c941116622dc3bb80e324f222a2071cf4b01c60e5445e40e3804a005c0e380e311563d2c2ac85670df2186c1c48777048a00942b39211056a3ee465d48bb861e32ea459d40b1166116445d5415876e0ef47398e6b092639224cbd415132a1d9c4cb54158ec21d8c4c95413876e0ef40b684bea823235487c88e29d7f1d842e28ebea81f15642b3861c8b7f0eec1de85be9283502c4aa845d12cd2396472850f0a2a2632472c8e70a0e2392470c8e10a2e14544bf48e191c21444473493d82da1312456c8ad281624f422e8940a81b14744bc540b8c760ee41dd810d08a1502610b821303f5501e1db83bd2805501635792e0a80739a472384991ced50061dc83bd27ff061c26c4d61876e0ef43ec4979837242c2446c3b9077a05d40bb888c8e77043439d4927846a05840fd488d924e43e44bc483f8dbe35843ac8671107e22329fec1b302b207ea152d041054a07e29fdc6a3221e472c362423984720e4c0fd44cd82ee1e9441c91e9092e13329f8d3f115954fe675090aea7ef08d486e53f586ee3e4a8f9c62f1571391685791f305d135ce7228d72a7e71c8c38c8754a72b4e5429b53f1945e4ac456853ef85ea0cd255dc45915754fb62ff82b2a7d716d43579154a7d317cc2fa8754a24b090c2818540a11305d487b4bc78cbe0c825cbc58722492a368348237043a048406f818c94a72f1c5468a5307062e5a546c375151935960f891fa94771dcc80a442f820e10ba343d089147635942ba8d628cfb19f43438570a24b010489283c6a7cf090c09053e5a15e185a9dac141037642ac9da51c38ee2470a9f1ccd70932337a9f0c2b3055e17fc1b553df8b6a1abc1fc53dd80760f12878d0f10a6d4f5e2fc93d6a2db160c8b653db8ca20bca9ecc5790b4630c28ffd1ff01d5468e1aa91a305514f5e8d982b101820ba2217c42f08994f568ff8f52a2d3161c8b44ee182ee3b8477653d38d1a053405053d182020ba2004c3d500120f4a7e7c5f923bd29b67e7800493df0dc45368f6e80f74f4403d89a300fa266a03dc07b00f227ba9e8ca93136a01dc4f952078d76481a9e7c3e526554f3670f8cd1058636ca9dad3b51f7916662cc80ec89e317f42788436a797157c2ab85dca79312dc1524115839204526f5c6a31bd542f628790bc856f0abc08382b6a3a307ec8a781f684db162430c424b8fba092c328812d0f6e1dec13691d0a78f210c0e380eaa78b157c2ab85e2a787164430e53c18b2e3f82304c5850c11484690883aaa77f08dc0fd47b582ea1ed29deca1901f303e450853b78ebe06bc287907485f31ad417c8334a1a30dd480281ad21a14ece14386c8a5ef1bbc97b537f80b24dd62bc840d23014d163339284a67b0abc953c0c1268920562c0881491932324463802aa5330674843c22b210d0bc609882f0a4cf17dc21b5239845648e273ed2990439035601d83c5213603520f9d1fb24ce07c411d93090a8e1d2c9bf8e7d03e52e2e5c58b2306ee2ba25c5c38106e62e2a933d30923f6149c11d85470e964dfc0f992e120fe3fb49539267261a07d499e825726ea0c82933c3db25c2136c26e806524ce087407e8117020207dc9d98b1706263c3a9d9c61f19760e3415752a79fda08ec8fd852726fe07cc98485470e960f6c9708251267a4a9c30f8f0f275b41f4708533d822e037c0f28f8520d54a9e18e920d2455499e0a0933d20d139f60f0930d09b631442b692fe98a34b8426d821d02724452218c57f0af2160c73e43f18af231421edd08b1fc2104c2ab92a683e73fb430f83db01363cbc8fd823b20fe02749bf81f3082610541dc808d08620ee411d85470e963cbc83f835124ce086c08081030ae60fc419a8563060a0c049d8526784760482218c11701be079410e8351065e0634128931711e907ce11d85470e9a47ec984907f0a4e0f6c7f68f2f26fe4cac0f9912f0aaa10c49d9481580720b2440a507da4ce2c5a58dc55d0aaa177a0f9c1f301be41f21f9d3ad1c7507ce04e84890ade105c8f683f303e607d4534c31321f63c3c58b456f8ac215642ef44898ac6156c2ef43f3a3da0234015906907e6087408b90fb24562c6458b8b1b027229a21f9c09b013a06341a843dba6fe08ec2a3874d23f6149c984907f1fda422c244811701be07d40f2861f1f0a08741f9932b08660f6c14f93b287b74b6c2f28181030a)) (q (ReplayFast.packedGroup 6 0x14cc25e40058ab200942b383b7002e0ef40988167000a243c7ac84bf0a4e0fca002c9630262059c1db83bd000a26643b1819d12a6231425f84c30136140c33788bd046212e20cec00512c60ee41dd845308c225cc9b188bc800b258c0028969026206741198347127506763ae813102ce4b841db83bd2826130c281866f150500164b1813102ce065424883b7077a1cfc44684bf0986067481580050da6203c1e18948911b117c474473f917e258c09881670a2a089c0128567076e0ef4261866f19de181446582b32562038a098c1310e7e258a3d6c3b9077a1a8c35288b28e7f1cfc3d647ed871a42b239fc527282503ce07980f10e7d1eb64878f590ab200942b3801707e7186c1f9443f873a038c48b8337068a247c477826b220504c6446843f0a2a1d74113853d108e1fb409883bb077a1eb495880e31236257c8198933209a243a3d6c1c70a720edc1de84e10f5a051c9a647ad8a2a1d74113853d10921eb48ec88bf870a243a21fc131087e234445f443f826210fc475816d1cb910fe116888d0eba04c429c83b707720eec1de88e10f461e9441a884b0a7a140c262816d119a239481990b109f2427c46b82170e9e237c89484df087e3bb447148e182620ee41de88e121f22344471817711f243da470c8f92112248a468c16d1b392236468899911c204c44a0822d0ec6140c29e884b0f4a22340cc88f980e62312470c131267122361dc83bd02ee05d44974131826225aa25cc53d109622043b183b9077a1b148ea86a5125d04c6098888d097123361dc83bd0d461a94a08488d8a06243c4468559004a159c07182b30c42232e48788c39eb20bca446c3811f3112e61de8147076e12fa098c491033a04c40b684b912f21d74337888d0a0e263c466822d07720ef48b99171130a43e4494488d9a2a0e4c7cc893a897325e43ae866f004a159c25c837b0702038c49d82b3047206dc49b88c30dbe141c1168cfd0a7a0b049c18848897325e418b83b71222141c68c91a919d5067601285670972243c7ac819d19d234441858d1307020ae407182b319f504c629c83bb077a243c09888e1061a0c7c7138e210a2a23941bd903311ad20c61cb893a90570ee41dd845926c6251a2d3c3b70772169a410c6591a35138e0b384e28fcb040c22847bd847a3d2239fc96f2816247233bc7751d3d169e20c841b013e15ba271c6971b390e968ac83a488e70a0c63341d7844a06bc0eb442981a641d215fc2bf1a810ff61fe8d4e87e703ac87d42f39e46353a0cec2ed1eb2243c2ac80250ace04c417983f30c4206740fa838d056a32ea1f9cf59121e00942b387290e5a4bac15a8bb885e73d646a785590ace0bcc31083f287fb36ac15d8cc887e73d6448792f321f50bce098890f0e521cb46ec82c71c210676692813192923d640128567076e0eec1de819d1ad635b46b881310cb2138c7c38473106220ac3f2882105e610a41a982b51a8106760ce83bd1c1a124c701419d9c1a50741de8e030082161c7ec400d801a06747ac890f118a0edc2b083bd07e60c6418984bf13020d241a6833d0dae1a2c49d88f92382260c1c092ca87e70c641db83bd11c2358424b8de6833b00344628029076e005c1dc83bd097a0ff41f9941b280e051c0d2817112f2067487c833d1312263c2368e41093e39ba0cec8c51eb20edc1de8f870b4e3e340ce8929125a1414346892a833b3d641db83bd1f0e06742d3c8c5076e0a0414f941522d637a20cec8c51f1a06744c783510a0a429c4ca419d918a01cca0283490d1a24ec0ce88cd0a0a233a0cec175033a4a643d1873f0ed620d44c692b5130d0ff6462807307fa26044658349069a223449d8f8d04561a340cf8fef12fd01763ff8efa801b093c7ac88c5004a0eb41db856107720eec1de8d2b1b4200346af8d6b1ada35a46bb81310b063e9424c8677064621cc8e08d3d0b4e1edc8e385f11a810036695890f077a003416280391292161c02e941b062238b424c8e3480bb231400f83b7002e0ee41fe805d07f6029c14f863c80bb0ef46d0805c87fb23140d2834f1cb900361de8d2b1b42093c46280250ace0eb41db856107720eec4a8800d1c7638f47208e4d0262161433b88730fba0bc4179832306a6470415a8d971b6a169c8d2400d918a0ee41de858700820034140829f251a0ff43de8e571eda39aa4a8c8c500520edc00b83bd0922506c0d2817103e221ee9f18cd2801b0ef46d0824f118a00942b383ad076e15841dc83bb12a238ec71e8e411c9a04c433b887310f61f7417882f306460d4c8e082b51b2e00346da4951877a36844a8805d878e202440987dd00b9368632c86511cdd017612788c5004a159c1d6856107720eec1de8f311cce39bc730813105e20bcc191835323820ad46d08dbf001b017405b800ca0573d641db803f007a357a695c3131a490ff669583fd078d34ae7ac88c50ac2202440987dd0f8a0bc47dc832323824c5a692cf591a9e243c2ac85671bb20b1c8bc8e1091c30edc1dd83bd1a2e12fc6928d2b1a5a138c24988e09fb33f6482b4fb98b0e4a327d2c5830ca20bc43f2887b231d3d6646282991f713976a0d8d9d1301346e09887cd86aa0bcc3e68f5892a325441fec3b907f92546462801707f6007c053895101490ff61fe84091cb933d690894011d2925ee4ae940102e123861dd83bd12f6) (ReplayFast.packedGroup 6 0x3bb20ccc5a30af60a142e6417d8b0e15e46a9417b850a44e2071c0490149033e3af8d29074101fe0e78d948053095c12a86f506dd0016002890e804b08ac8e791e8801b160c1e34005a81e001435f800d1eb200942b388c3056a353c7088dc9058e0d7c6ec401f8d520c9200bc7510e69001600b88dd000a256401483f325d60bb400f807f12d2033c01483f30dd64c1449140cf845a1d8c35281750fd500a60718932802f038c4998029000a007c0ca8017038e05c403f819907760ef481989590a5e479203fc19912c5007e0e283fb03320fcc0718969000a00a400f8025075a0edc00b83bb077a24cc4ac88a712c612f44649033078650044ae84750d4601fc4578231113a212c41c88330772133c46e852f01ca05ec0be8e4319b200ec06980cf0f021dec0cf878f101238bc1e280db0b0612a203fc01f002e00a401288c928022574002819912c612f41e183f300fe0ee44258fb110610ee60718933036e0fcc4b486a3000a12f44ac8839064a4a94491407f838a007c00b8029004a232404d811112d250044ae86a308ea00140cc8963097a0f0c3b183bd0776038c499903307f60edc1dc88dd0a5e06ac72c8e431946212c02d807f1102160c2bc86c0838b0f7c0cc83f3038a4d4a1efc19912c6251423088ae83330ee41de819907e61dbc94484d883330fcc2ac83b70ac20ee41de8fed12ba11d426489550332169c4a283df1c72115c204840b115e396c2208c988333237400289590052007c0128017119205c40a4819889930fcc25e8fed11ba06bc23a895d12d200a400f8025002e0ee41dd93630896259c45780ef0446118c4a285a7119205dc8c44475800a11d44ac44bd81c60eec1de89332066257a25cc46d099e08247e3447588ea3a521f9c00512b211d41f9856b0ab2001434d896907720eec1de896b12be1d6433886df097211b44ae90f926aa248c4aa86a5087a485a25cc3bd1cdd11d607183bb077a40cc49943f3800a15ac2ac869b1cc60eec73342458d4a1b120cfc0e3033d08163a78734833f0e3c48340e392d209142b58559000a038c34d83b9077a0fcc0cf940d12b2257c338847521f208144ae4475800a2564122896912461a943ac86e125ea21fc3dc941f12cd067e0cf88dc87e700144b4824512b2258c23a893b068e09144b4800512b219c44b18029003e009400b83f3119111d6370823327e90fce85a890e848b038c4b5419f838e15ac2ac800501c61a6c4b48029076e005c1de83f3033e14d4122837d12be256469a883f12f5091607181c7000a067c29a83f30ad61564002869b280e260a0cfc19f048a1b7423a43f392d6145c4ac4245833e0fcc122874f08eb0eec1de85010422151c1f9c1c7004a005c1dd83bd0e9213e407583f2848b067c12290b11fe2140c0d6800501c625a44b58959115e1d641be867104461c34069890e848b0ee41de821709be091428184f30eaa18940718969000a25ac4ac895d0eb219c498044418132178a122c2110a86067e0e380e3000a14dc0cf90b10dba1d24108824506e20dd41d5893a848b25a4002896312d625641138f9281c7038c1de8ea5004a005c075824501c61ba42df83f386a6007c00b83bd121e3d64484837921fa434a122c0e3077a3a9446e423f8ec2170c75d40e392be09143b78fed01c6429c2a2893b047e0fca21fc765236d0fce4b48765000a00a400f8025002e256446e88c90a1a06c61ba91b681c7259c0028959048a3fb446e824512be25a41f980e30ec2140c0d886e30052007c012801707720eec1de941f123610fc3fc8fa92142257467a90f926aa232449189550442458a21fc76107720ef4a0f88550d461a94455895c87e70dd4281824512be1b8c014801f004a005c80288030f621fe47d790a1029233d446443c38a0a2562192c46d257d0916122896312ce11944574245a83225544b1845912cd07160408244833f0eec1de850108ea13e20ccc3b907760ef4691843b1a3903ce3b785251fe500164b483b9077a03cc0e28005077606649aa83c31d0d06661dc83b70832231414f856e81e706644ae4005833200143d6898701e6265c4c983f311ce067c3d388850d92170c2e2894d12020274462419fa802233c11083b9077a43e44958175033d03cea0088cf07720ef487c892b02ea1cfc4c688b7045203cc3d1819f91f2067a079c8b701e61f9c3c3843f064a06c417692eb12710f0e1e1882b129d0f0e2298954833306642718004848b0ee41dd87e483330664014801f004a005c46441c5838a00120d5c76323cd0666002873f03561a5c0bb81c5033226320e2c697076e0ef429284bc8357001434b817709721a8c1dc83bb115223e412283c3038a1d94938819f1dc20dc43d187a50fce10fc3b7852526ce1cd436e86eb10a606ac3c380ef0882114449a837511bd06ae0d781aa838b0f0c0bb81c50f46067a0e2c93b072a1dc41e1869702ee132439f8029003e00941db83bd0fce071421fc8e7116e06bc0798786848b23e445981770eca08ac81b41c58a4a09142628735066e1bac0e2843f1cfa06c483c48b3800a439c49d48a9800a1a5c0bb8199845a0edc1de88c51b3a12f403981470a060664446cfdb113906ae0d581b111ae29bc95282ed151e235239fc51f0b7d12e600283f38a560edc1de869712790f0e1108229115106760bb91e88263))) (q (q (ReplayFast.packedGroup 6 0x10346da46e5836e35a2310c6210dca15c26ceccdb2666334a6cbc44d217e32226cac1591151364e84693be9ad704749154d69817a071415749ab9aba3acc4d54d618b6e42f26afd3e90ae1356e3458d418eda1cca69ec1bb043934d60269106986309f445f818d04392ef600d88c494e3086410a81fa94b329c46188a5894e30e041bf8a70950b07b40f2821c94bf297c1c0837f1509297e5de838514bd34ae14a8f9c8ccb197433283209a53049c7614d2583260872691c04f01cd347632e85709a370a845664d198526407a68accfb084130c61c28ba68af315e46184d11834e068c9a54cfd8482048267dc33922c133de02c85a31eed33d68ba85dc99df4d2c0734b9b88062e6a675c8bf0439336638087071bc1331e02f92b699471db4373873099330bec9a5802a9893355c74c8e1e98231aac418c08110611e4e01b879f0f26487209dc13b03252fe66ec8cc91c26384442c8e02940b28146fd4bf39aa236b415e8e1692cf0b244b34bbf81020e6a5c9d1ab11351e1e01c878695bb09ac3af891392260e9a476c26b11d92b4e46584fe8f23384487d8cc91bfa38346a78e130072457206bc0370f22035a560c121241a2aee0a288a8951b06fc541c1bb005529b68738a0713d928962a0853f0426447a4d6cc9d21c526ae1328620934b46fc2c9935c9333313c3354997847a040410e48ed851623b477d445388a6265c4d28abf26562aea4cbc45f08aa26ac9958ad288a72b0456e89ad08a64cac56a4995855606fc82782e693271dbc81d4991895e349a4c7c58719ed16660238598931b160c7e94989894a210c7a8800c930f1d8c06e8eb9211126165828983a4c62f524c0cd571c3a0a2463d45fda70a03a2219c435086617f427e494b9c3637bc20683ff18f2252c6fd497f999a331420683ff1856252c663497b8ea616d47a683f492f33c7434d43a3844a0dd41d18fae92e7243c1fa497185323de24b7d09b1d9925b60f880e892d700ec798429780c60a5c80d4969a28a416a4b3cecf007245124b1c55f0aae17824afc41b0b5a177a4aec5570bbd25660199058810700cc141808292ab3e7419a495385922892411c4b5226d1e863d088228f131e248e249518b5a0fe226fc35509bd253e01f8a6c929b00e4899425b858e096c3e087bf10d2218433c854f1e792526766803f2021251e7dc8587207a4a6a4a2c03d189125062c18fcb253524f60b682388a0b24f42888505181924f6600850717f124ee49c8a810a0e29e249cc5090a2a303249bc9370a262e4a49bca790a0a29d249ac5650aae1872499c00f232d225e081901d089d197e246865f0dca1cd21f1c22b1a6e3d9c0ba82690b7a0f8c93844b9912e1fe44498839097124be35492be925b004400c80c50142069c7c5492b80864242494c68f0cfe15c2491c5732165247e328857d0e0617bc33c88730f961f748d1491d853639c248dc583093e1c043c28882923312cc84c491785fe0c04627490d8c5a4c9a220c4411219238628788e092231dcc88d46ed903206a2242c6ed090a3a8a487c06d1ec924262ea85cf0ae1241e3b88697072a1cd2480c83f03f123e645f81f891df032430082b28ab34c1417a818d0ab123ae085802a91d30e640dc8523124d239e7c0827c91cb034c66148e3846a085c0fb80df01c22062271c5210372138a470c1af1f8e4a1c82840e380ca038a46fc5931e012376655840b1c95235e2b185af0b5a01c401548d18096234246ac6e90e65234605d933e8b6316c485b447588ea007a002c005151919f6002867c919f001497748cd800a4dda465c005265d06f600281bc919300149d848c5800a3d4a461c00520d522fe0029068917b001487448b9800a4682355c0050d5519560028654916f00145df48b5800a41b2459c00523c122c600291da915f001488848ab800a444a454c0052229229e0028ef8910b00147b4483f800a425241bc0051ed520c60028f369057001478946e7800a1b9a0c6c005031920660028ea68c47001431147eb800a3a72015c005005515c600285708fcb410c1dd47ad800a02549ea81208f4f094412993168f4736bc1428d7e8f1f00f43c3c65122650e7e115839e8f03026c8a445bf8aae16fa39fc383276d1c4e3b08dea8e231ba49c84609807218221f8c58707e11c361178b568c6702f41b1442f8c6610ba32cc0531f55178e00282d308ae3eea2dfc55f2669169e9b9932a8adf1d94972456b8ebe4b422b3c289242915863b280dc8ab31d3c19a4545a53a1ffa1f9c3f31219150e65f82b9197113ce40083a689c708d40b181fa89bf19648a191b489531d7c40c4457923212a496b845709be22e422d897088af246496b84571322137e22b89190952138c26f88b489c7115c48c84a908ca11744b644df88b222c2264c48f098112f618986da8953043431d8f2488eb20dc7d444579232448c129825505c6085488e44418ad2156c30e825104aa4a8465d43f384a209545dc855b0ad218721efc6e90e69065e1148077032d0f6e6c98d5b0506321a014c1c300510f0e02483da877b001408181910d764dbc8f5936b017604821ddc7130e7a1c421dcc005023a038483443b78d4a05d43d287e91102066c54786c5028e44221d6cc1117e6116460a43258b5e0a5c7c141cf800a1a243a790e923b907161b583670bfe206a0cfd2d52396) (ReplayFast.packedGroup 6 0xe3c6ec4cf19b0e351c4a28d028a9b15342d18cf09d3f40743c747a38f460ec24acc21303ed142e14489588973142c25c48c987e6232216dc2db1d3d262601f8988848b1d9412248e387e6238a779c76527f522e645e88b8932b129486345bf8aca16fa41bd135106d1bbe37790c8844f089c7794105820a2652334c7631f3d038e20980e2827f19a409f5135a5ae11021d2c223074912f625e83f285b306ec16c442986fe10a2812c235204928a62f98a28a247448c89947a3a03a1e8c6735133963a26dc22d8b14a24724b484787a3997a0aec3d145799c1e353c6f485791b11423e8478aca928b168c4a2511f83da0794495511d83ce077c495511b9bea36ac6fe85f11b1144565da8bb70ce22eaa7aac0111ea9150e2a18dd8a227351c6f782c9198944466718d0d059232d2884cd471bca37bc40a8cc4a1fb010c8cb80a09a93353c1d88de89a2f391c72684a31a2d2f267088dc91c26247c6d5492d9a92352c69d85f11a7d0306060892c891f130c2638521091d1f2624d8e028f1f37c46e28d470f1e340a279c7c909e5289e5db851514b51406513875d179113fe28084ff095614da874c77b10120f1a869cf0f213541d62608fe0954f08dc906811f2456497c83a4a318a0212ac5694a2b8a2a2f620e9c1d3154e0e0c1ba8aac83a728c40e98a2aa1930bf41b450bd982629ec98a8bfa91ab1ce446a852e9e273c4c19050b78c46136a85ac539216912fe25f813d0f3942d69d785110a262a02859c37107c542c60408e94a05320bc91f90289ccf399c3aa4d15852a0a4c68a50ad82422cc600293a295fb2cc457e46ab8d563cdc38a8754a14f3a1413d42f7a61a048419a80fd04ae0bdc01550a181be0384015509f9a8a46a46e8509b9bd246a46a75095946a2bdc1c18b22a0f33c3c6a78ca51bd141de0c788c2a0eb0d8441f506d844a0e9a572c37d15c941ae0df8eae95e70dd457947378ea21cda818c22120612cc69648b30a0d305640b4802a94672c4c1c18a329c6331fc2078e30a0bf013c96e4e7d837622ba09dc217027639f41904c098d5e302282dc00f07f141662049168951b22fc5464dd595ea462c58649239246481a6d1c577050d34f648a93649587010c96d8d3d00552afe6d18d851ba617c46ea4a2d95862afc28a8a2ca0af0fcc0fe81ff008a22fa0dec1bd09f5413e45f8e7c87730fcc1dc81fa94970dcc1bf8a4a86cb1b3c827413f86ca04fc17f4e9988324f7c9f48e98818f06f40634dff8f4e23da6fbd30d1581362e9d78d8b1b5a37fc2f88df699e333c46c390551b21413e9f489289a4b2fec8c58baa98133e146924937926e30245fd850d14f541365178513158d291e55c8a47167d410e024930aa07b1adc2dd481d903a15c4336c6b70cd940ee01e92aca06f05dc9385033a7e22ac2815cc01175629d49588bfaa03f3bbc6a34f299e5231aa80eccc51a8e0aec6d2467d87e619f43994817902e3192769c00f00323b4c0764b6d826a04f426145798082168c1428578836f29640db8b6c99ef063440c8350850f0a1c67b4a57a2ca295a546ca8d07353be62a9855f0d35205e15c8c848be317c440b4b7787360c0477c4817816e10ec40b83e094cb3e1410e81a325b5295e92f818d1d39291e1358b5886f72ddc52b8a4706f62992808c3f300553fbe2ff87549fb7235429b4d75995639e46ba8f6f8ace397a5bacddd18d20a1c6c249ef93de2dd47b74a49949237ba7eccd451bba0a246344fd39a9e31cc70785671be93f2e0c886bb27dd295e1b9838114ad2e065c58b6f06f62eda5bbc37f070a0de45bb4b6d97022e9c1bd8b6c8dcb1b949024b8187020dcc5c045439c220b1c6a742bfa1a6150c16282be9f8f383c2048de89f77222c6a28cc30592377a7dccda5198a0b0c6f74faf807e338a1cfc175073d3eae66082c91b9d3ea62c090c88efb04643be4ecf80863d5476746138c2606a2767c8451d9d252625289489cc319747304fa589a61d527c9c6030ae10dbe1b7839a818b031415a4f8da61e06a223ec47d0a653e2e9f491829f0f480c7844f77811a40a27b6d26921193dae4548fc89afb1d84364477d822e04d43f545878b06161c3be8d7c9ed3197433384c29ecb4fa430e4f598b12464482287250e3640fa67ac58919e93d4e1808311028936662d68d989e730c4c2634e3b82ba00aa416c82d226934f640c8d3c9157045c08c80431156037c71d4ed99db24cf279bc6ab0db53c969f4861a9187037c4614f2387120aba78ec043017e233c311813d09b53c4e8a684c49df31bd49304ee19ee617e4967892c9d9f010c92c892a9c5b00647164ec392762d1275dc90f07ed3ae62a8841e9d4f3a1413b41f9846e07e272cc71d1cb13a7e10a92cf0aba4a2a5dec019177930c60708c309d3b0c0419a4e9992521b6a084c06302113a563b686b09cd741dc887436f86020dba5dec00f1779399e82f86b70ae1398e2528cde8cdb0fac2dd44798cda04f423c81929cc3199c2624e5d809a48c272dc6671c7d396639387549caf12942518e469c8716c41fa46b98b2a11c235ac6b90d6a15c271dc819043938067008e4a9c7315548ef4e358d9e1b543aa4e2f8bf215c2716c0210325388638d87250ea937ee40d85551e2d37ae1f986e71ab5379e040930681971fac45480ca9b7f08d40fb4dbb9e7205426d0cc611b76)) (q (ReplayFast.packedGroup 6 0x37646648e111c1e384c6a786090c8a1c0c2a442638162098c8988e7122b118667aa80a100be481212fccc91c22383c6fa931704be353a1e0c8110782331468181cd0f250ea66ec8cc91bd237247098d07039a2622131c3a90162098c02383151e420c0c7a583f3083201940508f47241a4c341208cfd245647ac5608db311510ea630c83510162098c0238599062a3c8418180ed1246154c1fd91a5005a384420c932100ca028408183a88d5735541d88dee8c330d441fd80b1005a098c0238599062a3c841818e110f2a4694046810107530fcc0028645228a29f45d9837f1bb1098e1fd80b1005a3eec6a440b184c602c402480a91dfe0d8445491650bca0c441808313061e33f41a88323207502c613180a90222497c2f2861906220c04189830f005a3c3c05886ab1e460d42058ccbb0161098e4a6896b261a410c898861906220c04189830f005a25bc1c483a9267a098a4b7c94d22621864180830f06e200b403983511246384487d895d0c8a383a4b5c94d0092410c898831106020c4c187802d1eaa0284031805f12d60e24902826292d72534188830106260c3c1a891310646458a4a0c02d12811866188830106260c3c30c80a91fca0d444b580490d5525ae1b0925f226a23143a98a5692d344fc5e9495d95fe2ccc4fc90371659186630c8fe506a20c8c188830106260c3c0168e111a0e37246a78e1319922e4c90c494187f625024a6c3fb061e00b44a0461987f60c3c0168619071204240508049128343ec6a443c586220c4c787830f188a0c041e247a3a1fe2ada30cc30106a21e5402486188f2b3e247aa80a1118a1d4c92e4619861e18623b9c55f12b91aae1918e4e8ce7086417343c5a62e0f122e6c4931cdd02c66b985cd198a3694058896887ff37746e88dd307fe0b1206cd1a91972355c01d83c91026203c3ca886901b244b40e68d43060a338a2e6d1a91972355c69f8ce3007625bc8b3454d97f627642328bfc88a7384c6f4849f1c190b6616c802a858b37446f08d01244e370a142c2851972355c4b58d46850b0ec4662894d1be102562c485e10aba460a016c0e3005a02a404a868d012a0cf401680a90342187c2a6808102224d5c9f5931708a500b604a802d0d1a3d5430f87730a8e0854345925326ae4e64920913d0d5a1abc933844d264100b604a861f0eda0cf42a6802d011a02049e8828504aa17e49eb88ef0dd63d343aa86ab0d5a164c74c4285812a187c19e854d005a04440d093171dad00b604a861f0d160cf42a6876d0df20fec0d086bf08823d5401685f91dc246cc857838f050a164c79b4285a11e311414292cb058a32e46ab93dd1f8a203c6718869060a450c339402d8882025430f868b067a15343b683fb03421afc01685cd0b26012479b80a10bee331c89145cd812a1afc01684188a9b1db40318d611f064fa42a9861c878b0f142a685cd10ba20441e08cc52752351a142c2851bd90b1616283b0878b354c6f68e1d1b9a19444a0402d87f6019482180a1156a00b40228f31057e452c678817d0f460f1465c8d3f19c6204c05881cd23193cc6189830105763c3c74f87a322863cc28d2d1a51bb936ce878807f231d179e1fd8d48812b025495c85e68577355c6d98cd11be20aec1d84ab5999a354c55a8ab6a34b333468581cd234737b46e68e1d1312342a8d0c8b3089d3dce44282e8997b32f466280371a0532f61d8803b197129566a28ce71ba10b161628cbc8bcf025419b8a550342025495d8f4b012a3d542f34771959a269c2328aca8bcf17e47b991b30c3e460c1c486eb0ee222848579133211e179c9658ccd058a354a52ac095034246822f3c5e7211e29542e28bf108b6303a8d0c61f072a3d2c8cbc2bf218d464e55c8bd70b8a2f528c7ca7d14e6116453d518994fa2ecc60792b1182d45e653e85c514fd45d617a836b0e9e4fba8a5cd45076237427b2c3ad26b64ef442f92989bcb164438f8f6492d333146818d47006e25a26c3d1b3057d17c649683b11bc637946c385f11b490a166c382851a8d43264c48d429f3f2ffc56385c517f9346603f82bf14692ade6f683b11aa50f465d58bff142640dc5fb42f780c644ac08088a4812b0254071ca2923050256864835101c6090c04a8593229201240468ff127ce1d2c3b78101156e0bdc2ae8d18812b0684071835121920254800925f07a2044430c916b1c1e33246f48dfd1a9e00ec05989688c330d44191831306020c447274095848602347f8874b27ce040404a40e3a1923d5405483fb03423e7c2c980e3009244bc050925300c6452c30c85f922353e7e6a48f9f0c3d025604a84190ae60bda8b9ca7d182e0e0c5d94f8980263e2252ac9df0b8a27820e9ce0f199237646d58d071b92074c5298355039a171452a4aab97122bc42e28aaaa2e3384c7068de9093e426a727cc451c9d45ae6a78cc9058a376281dd3171a9e384c6e4903b1a0d393e6a78e131b92341c6f48f0f007a486472783c8a2c702a41fd8d4f1c2637246838585007a04b490c91ad0fc64c5c4088063078a02840248de8a2bb020471051438ca2350a864c1a106a2187c86481110102450c8accd4f1c1e33246ec82c5228b2c7c54a85c51641450e1c78e2106624c5c9eb8ed6a19306847aa90c8a27311c415f50c98c3e3e7c863cb1f136e119458e4f9f9992353c1fe82c52366) (q (ReplayFast.packedGroup 6 0x45c021800504ae0fcc1898311207511e6005886300860234129811706a204641f0c32f16610a1608b8119114e1e8a123cbf30fbd074e123800b03a6045c08c808d00860c54188830506320fcc14283511fca439c1d588a7026a44ac3a587490e9a428401588cf02e24d2c71684790c3e19b42ce8f92850b091c18883f3060a0c540a3800b03a6045c08c808d07f6010c0398337000a229c09a8171005602ec9a5836703220a1430f808124a64b4c1f04793807e3f42372cbc91c220b046d5424783a6002c1fd808d048e3f94873833711823d2c08c861f0dca0c0c18b83f3022e1e4c09e8b79038e25348d1479380160464046804300e6428401593a31c5a25142618e0b16be284c5ff8bfb1f3e261a372d12b0016045c08c8073129600845bc92930dca2ee43c9494b87e6002c02190a1005602f44a548c183a6091c7f2833700160464021830f06260e241c9913b118225724b3cda7156d257607593a31c5a25ac6d38945129b382c2618f9e928b135420c48c1848e4ae40e946ab9bca187a2dbc5b71c424112123c3fb03a60234460800b0232091c4a2428597722adc3558645050925161a8800b008601cc07593a3017602f4195819106660d9c1b189451fae2aac70d82c11b5d2516747894492972ee44b543639f2a187c6f28320848f0c041a8800b0086046408b8909240e0c3c1b888c100e603ac9d180bd06660d8c4b58da7128a2924322824719ce35524a2cc151766286c81b8c0492830a4430f490984a623ee19790ac9183002c08b804300e6071c1a8800504a6095c1f9920706e20c4c8d187a71206230447d88f10c924b32473cd071bd238346a784a11949074e005804303a5218e87e800a83f306e429081f8902b2a4c58885c5161d186e2c893e90e2a186a3e4cde91a0e128470647a385ee48ea3cad19326822b342e18ace88b732ec1af8fba8093116c024479195722b3422f8aca8d631ac4684478f95ae2b6423289a88f0f117c5e646b189d6382a22dc9d713be116c5f84687958a2b3422e89a68c9b3a244b44639979a2fec22f8bfc87c34d6c9de92990ed61da460742e18c7201ac17041998d62239a0a1cdfd1b12383c6a78df508060f847558198826f04dc0a14619a62e469a23ec47d098518562ff85fb1c69182658d91828a9f267450d84651431152630f876d1bca1b6a233c52727190ffe5198af4878b07344ca43c18eda1cd21d4d37907690d8e8ae861e85774fe486a429181024fca142d0eb12b9098e2ae85550bc1097e6f487c91a0d074e98180a08163392469784a51cf5017e6668d0b1c3a37346f681cd0e062652024c9dd17de1174607402d960a0b6480093ba8017017c00580491ce2410c898802d016106de3a880d981020dba058d16504bd002e02f80a902220d8492f8eff01621afc01681b723da1b5c62281d31f76002c0228305057612442298171046e078441f400b83a63eec6228f0f213e03646f78cc51a8e340c005896683a7311418083111e1e074c3c791a9197235546ab8d4322de3d720e9cc45222231248898ecd101e21a48968fab1a8506de02f836124be3bfc05480b106920cf435f802d03a60a140238599062a0c0c79d8291115201941ff81b704c50b6658f845f163906de4f78ed3240a2ef4857875101020dac0db894b059625fa15dd09f01b233146a38dc50f0e37c2142c1d3005a3eec02f80b1067a2c1454a863d1d424c5a131c63d1609002e005846683a700b4187831306223c3c064d0fb2135017e058802d00be03248219131009239c49e9806304bd042670d8d0d1aaa25146c740c98162017c3468f5507f60d2419e802d019247b42e785d5064a28ec0848fbb1bd642548a541098dae1a3422083fb0d7e0c041888f0f03a60d8c79985fb268e2424857864d0c2e0a14884911120aa3122064c0b100be1a341fd8349067a1afc0168a3b0832019475080a1021201140238fbb0f461a1c8a586ab0c8a098c57f8a3d0d162cd202fc0b1067a00b402f83f30576410c89880491ce20b6412f8cc91c22353c2a480632256205433f868f0d220c1c18c80a1020222141738dfd261a032216cc6af010a442c9868f548577017c1fd89410b320c5418183a884c73c3c65e83c1050a1f0c431854f04c23cf46ab40c987e6032416c8f7080bf00b4187894d208644c402f825e848f191430a8d5480bf253482180b100be4c34189913124824cac906808d00920c3c1a4833d005a094c6b0912b05ee4d5c0808121046e0e6c155802b1ea6185c878879080bf0c4c4a69043226202c49208049061e0d240168f551f120284462805f089e44cc050805f00c6018465d86191db20e3412341d399763a7c15d82850762450a084c3fb082a0f12058c2630162042473885e522b1042613180a906c202c41f9802d00e6042419b8f4b0c12011c7dd87928213098c05480b107e62a9c986920d0bca00b41a881090f2a011c18a83031e7603b48b2925d1da645d48dc81d28f2b02a41f98aa7241a0d8492f85e51f761e54121883f12d745144fa8a351ae6052468547959f7602a41f98aa70bca01cc3ca410986a2098c054930d241a02c44b580471e7645948ba810892d7098c054810127ce02c41f98aa70bca00b40398fbb0f2b451459089f5163a28d46b9885f20c51e4e8a28b2113ea2c744c38ae28c1322a467e45499f76) (ReplayFast.packedGroup 6 0xffe52c83fe8a17168c28547ada6f214b2380cde11bbe1c046ed43ef831e0fba3d1cc4b094a32b23bace63196d0b0e6868cf9058632d21f7c10b07dd1b3e7f791de885f0fa421788b68d1f2e04917467f88fe3a8a33dcab323162b5a33ac87f0d8119b6397900c8c33130c26a84848c071ca430f45798b8e2cca2b2cb1f08ba2c522accf9720ba3dc22a8ca1b133a1174508454b9f02429a2a4c76f0c3d13fe9018f62897f0ae46a744bd8b5a3aea259c167213112269018570821b18ec08682ea890b130c26384d3272911e68b48c52886b1d542d886bc88670e247f2913a87c337bc6e882cb19890f2e63c8c53059230aa1e1d26517650eae33d854b0ce905be0b78e3a86d322cc7a643658e86411a1b0c5ad0bc10cce08092ce858b490c56642ab91661122142c36906d60aac541424796ae0e9c42f8c268287050c5f141d3825a04bc71241bb9ee23ac20a1d18b173904fe85e8a188277274422e8ba8826b4fa413641318d5e02043b688b90ea904266b68ce9093a35da050ca5f16562bec1c18a38811b2fb44ec845d17f9018e1da8eb08047085c4ac400b800a02a400592db004604644688f848047001401192e30016001496d8065004644c4046402380c60014054868d000a02a4005811925b63e1401180630eea3db41d540238016001496d806500c2018c04280a913ee04647c2811706c2497c021810901421664076830f060649041018f0f0aaa3764462802313da206c1b441098dae3c3c8718023804618e2050c00b000a4b6c032808d808645940464063800a018a046ce0f1bea4c5c2018ab880c717943ca8e0e804707940dc84be802b0fec83c40058212002c20b85bd008601cc09a8023000a00749e980150dae3c3c1a4833d00c500561f981ef0029018e22b893f11ee25f44768924800b002c0a18109026a1b5c09a8063011a002c0e9810920fe008c2e785d5082a105c1fd8043000a2de49d180eb2662233c10b80bd01423c3c09888bd010220c474a8c08826314dc6c540a180860c940988296800b04d4031808d0016074c084907f0046173c2ea8f19082a105c02180df117e230c85080050aa2087409d8f0f03ea02842b291a11a0902862b884850b4e3412031c00b03a6010c7aa80a121864244030806321ba4814084813500163d54861911f223a3c6420b8ecf0baa0fec19083330da21b6419e8f25027e1cd2011c00b028604d434881090016105c02181bb00460fcc0759185249106ee0058863022e023409a81bb02123c6420a841700862db401588cf214202f4893844b20fe173c2ea85bd07f60d244f482850d5e43bc418861f0a66091c2f8893b1ec23b0c73f8125121a2ec2142c33d0af106ee08484170016010c1298063052e074c0508b6d00561eb405d90d8826b002c09a8143823243f209ac00b0212074c244877316363c6420a841707f6460c09a858b1f3a3dcc8d0881b1e16050a09ac135001643f404681091636074c20a80430376206c58d848907f60a141a8911b017e10d4075927b112d0a1600280eb017e446a0e9c219022e24aa0ddc1350212002c2448b1b1e32010c7ea912724620ad4075808d022e156486e838d118604ea0a1c5f106262ee209ac109001612240218063064a0a5c0508131820223ea084c1d306920424821800b10c6045c08c808d03a6010c098833d06220fcc09a90a102e212cc4208578826304240e9833d2086218c346800b022e046404681bb00860a14920820302624e8c90580eb141e15e410b80bd0d5e15249ab860309fe0f0c1e5881c826304c43d388f48263037c1429241265639c435f90a1117e4a4c09e832103ea10cc0a1410987c2042418883f30632074c19e800b10c60464021857904061a3408b8119011a010c3579357026a3c74015817101764d2c8178945026104260e98863001606ec08485990d7e0c0c1fd830f058a3e549208f0f27a237ec37241098016074c19e83e110c604640dd804308f215e436786d5097a0c1c18984190d7e0fec1f583651252042430a8eb312ce2ee48a5864521d511e600581d3067a0f844318119008611e42bcc0eb1c5a4e8a23cc11900861abc9ab86af1e1e080c07593a30a9202ec05e894506de130c5dc8b1687c3074c431868d0016045c08c808d0086037c23c82510b3242842a8830f07c24ff4281813d1c16349223cc00b0086218c04680df08f215468c28159202111e6005804303a6218c08c8117011a06ec06f83e10d7e0fec23c86cf0d1e19fc18983070a920fcc45f8f731ad22ee46a44479838e3c3c6ff90a125260c848d183990c3e0424322857887c31a440b684c70832130c0f281f507e615421c9cf0f0dc90a16347828486c707ac0f1821c86672ee447342858d2244ba0ddc00b0086018c0508333083239c408b811904a6242489582f71f060a1405e855d00560ad494981bb01d60e341f04333822e046403180431d420cbc2b98253269608749da802a83a70d8c0e983330016218c08b8119011a410c021847907e60e4c50744799ce23cbc23c920b0896186223cd0a1072622fc0ac929307c3474419043638666002c43181170232023402183631fca44aa1b1c25307c10cce23c81d32086002c43181170232023402180731ce219b4905844b24160d449d1832b066648244a0861f270a45741b181471ec919b61a883230016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1224d6c135069a0c5c187800492b30e04823494d88a624e66f491691a9d11e623c8c6a885f10bc6a38d0323e23712217d1691272355a09ac94d085e110436886d9026a22f42c492f91e6510be4a6834f085d25364d6861f0e521cac4a6859912b2002a4d6c94d00160694787861f128a15344b38f2693571a3c52a4979834a002a332c6650d7a357a4acc08f034a069c2c8895908e2415c68c49678e5e00124acc1a7166110d630c84c7086a130a49cd1692192338a0aec00f0036057248fd0bb1831239e04786ec8b771d2c2dd48379496051226bc4d7127629ea23ec47d0a6d04fe85a813f176110d629984ed08691e364a8841a89bf26b4499425b8e06096a15cc2b909bd135e49c84d68e771cec55947358ede4e2a373d1351ee51ade160891e8217042c84143eb8d6e0faa33fc5210cfd0e2e1c591c285b7086416d42df8bf60b7a359c33911cd19f612a8e2e8c5308dc618462787f6365a065c093019518264658a30877308dc1dc45b984ae3262259c58b12f1096e2be825a883b1db433e43e98c4e18a43db43df8d663e3a0fec5890ba615c20d0c8370aae3df20b4c5d3083a16e4150415d87d22a9a0adc373149d014645f81fc808b05ac0ad802a800b187c49a8005069601142c98e7108e212cc4a2832106762e0a022c00506961824211878d0342187c4a2893506420cec5c1804905763b82002d177126a187c2208005008a182456c859300a2426430e86e702b901160028315000a45dc30f844102d203a41ef876f24a6151c39a821112b2259c0228b670845259e9928b6914de361a4acc61f07be00143b7844122ee1cd444bc28107f629120aec15d0bee2ad402443df82d203a41ef4169800a187c7f6816902da426444b8017218e0c145c092eb27ae0afc93680e70172283a44bc0050c3e3fb40f883dfa2d6431a1e2c8971fad0cb62fc9311209100160028f4b000a187c3b783df0c120d4400584230b2639c430e832d064100161ef861f000a0c0c7388f950df20f12217c00b0845001619083df0c1200142108f1b15550f7e8bb861f088210bc1ef859505360a643738f9108450f7e30f842f0ede0ce48bb893508820f7c2c984710dce3f84562938f140d0f7e190861f085e3fb407483df255619ac705916b162d10be0248b9305320a6c1a289590b264be4238861d0bee0c0c4d58421085e11348cc8967218e2f0e44b8dd8972725642c984710672187c49a8b83064125664ac829b0532108a4accb8112b242bc02449598c3e24d419c8321170611c42c48419209223bc78782fb009215341f28e8112b12e0e1c8919697030a54149842287234664074839105fd2db67058b1680c7018c0864b6ba6f627425b3c58922711cd62c98fbf0e690f7e3b7851b07bd2cd69f288ee85bf0b7c9674b318346025c6774b2d8bc622141734b2b812e2bf6047802a95b3106421180651e9d2b5e50382fe92bf257c211499f8462267a333c2ff020a09fa257c4af0ccd2b4e65b8cdf093a335a26bd35118250fae1f584d6827704ec5d94ac5802601449cd432d865a4fa2560c44d089618dc1fb4ab79a0e384c2518e0c88a33a8439d845092fb3ac42b9897c956b041c459844c956711242258067269d2aae5a9877089a31a8c0bb91cd09a1289655584ab14492aae26b84d90e964a22373c76f0dce4e2a444cd4f1a0e384c4448e02906f349c0dc8836904336ac6ec8dfd1b92208470149458ede3fd21f8c94507e2359c2bb8d6287c72ffc5098bab07c62d7a486c34d12192a9e083844e918312444604a898d4a05d49484a839bda342c70e916d1b9929865f285c517cd233e08388cf0895297e04e809b001529663b78ff294af4584171cfe905c642fc2a99274949712b48a8417180960d2c0b84a479aae36441418c7a947b0f940244a39868a1792519c7150e3e3e1a44fc7150e3e40fa2c2c585113d283e226804893f34a2c15049599e26402c4ac49f782d2413a4a0ca470f2a3632333c6671281275e29384c69353401c2a347d98fb2124e70184931bd100d601a803f187926666a38ded051231aa4c3cde9172e353a4bfccfb0ae525f6225844902163bd241bcf7d1a4e157c569410f9d0a0cbc08742e39fd242fc41b8d0f05c525be13782a092d709fc1a1827a92d330fc6358c67131231ea4b3c219042a07da475cd511c2a0a2463a43c59bb2341c6e48cc91c260f146f4436186c247da228c57304ee49f4033845090ab18b442a4107820e23aa4aec62f1d162f5200bc74d002d16fe18285be92b33b2419045bb8e9a16ea102c74b040925565b38b6b0d5230920f4c1e903510d862c48360929b108c7bf841a8b5716ac9f94941a5fe13b47d28940929716148a9826091830c844608e0a8e6b1b9c39a494587e216142bd8e529283199c7be48c5a6523bb22e6c5cd28051ad635a89548b9b173424f88c48b9b1734726493f98022eac1bb8b829253283455e807713a923ee0c384db0e9623ea492c283051213de7398f9d1b3d05060a084f6921b0d3c0054909945209b247dc74f0ea6399a47bd0d51d420432473c33b0015231624a8e40918326648a6448d8cd62f1c24648b981d205a40f38cee912f292c91e8a5a90c72bf44318bc3070a2982431c38106fe2a2242fc81b1771210637387329063243c10e8973020e00aa40ecaf713ea28d45919315162d) (ReplayFast.packedGroup 6 0x29940df913b20be22249c285871b4e16c217bc0010cb208f4090816787b21e220abc0c703460cec0ab82d30202265c22b81bd05ee1ef40abc0c702ae059c9064157832a00040638099013606941a783470b320cec0d1823d043a055c1838313097637620abc1170132026c04880730002213c83d815721163c3a427c84f160a0f6478745998b3239c4181872685ef0bdc95e48899e1e417c55b4475813648942a9809b1a3e4894485855d0abe11d447d484f957a2e745a0858717c623b45ad4157957a2e745a08a6b0b0e2fa45ad822515b9031e42783f3023e031c02581571ed5213e11e83111f1920563228cda8f4f026c92a46d58ede1cca30ac5970daa185468e478983a6383a393ca831e1e161a336d20721ca0fe22e4c5cf171e3cca2dfcdaf1c3a37346f68e1b1a16129435b45878b0e2b6a2d8cb07164e117c59443d99f820f6465d8555259d161e2e48a60837706ec47b4475800208f4458928486eb0fcc5dc88a91ad20bec89d41818b0e3caa037c25300de00aa09bcaf9146e0dd4575405f95ce2c1c5708b0908ea2c2a000c0010346017c09b8163822e0d8c1f988aa826f00040d1809b00be08f486f920d026d000611e805f02c61e2407080df0dda435c0c080012232238c2b68313091d15e649183f882cf068c048816682d305a463c4431886215e4729857d1ca115e62ba85771ca913ee6348d8500b2374463493751bb913de75984fa897727b46b783fe895b34046a28dd1131e370a0b3c23d2745017e0b3805f095a045c10d884e895b017c11e8fc9034602449d14257854242bc698881a83a7074c40a8a9b0af104de8f5864c80bf1e2409b82570002024404c809b24aa3de4181834f062e06943ca805e84af0c3c09bc34706761e2412b84bb026e0c1c1f981a509ee12b49c244f7812208f46fb44bb847a1e247da809b0132024404481a3034a00041a7833b24aa0c4c26384c30a3211ac27b8a8d132e3a9c7e3894084af1e2404d925506761e2425d81370d2e026c0008fc707fe376209bc3f30122068c0d28001047a0c8426185bf026e0bfc12b88a9037a3aba25dc7890136495419d8789034a000425d866d0c3d12ee3c481a3034a000418984c7098616c429984bb073516c60d280010626130c2638301069e026c04c8089034608f40ca8081071e1c9c38e88a11cb24f4499e8cbb0f4e18f42d884d307ed1e9e40a8a828f13059c8ca478599122ae23c0c1cf1a811bc62c187848c371d3c3a4861a8ddf1b8c868400180021bbc04d86f11d82156c45546f18dde0244044800102c608f446483010dde024411e800102c6022404d91490ab623e42558df68ddf00040b180c68003059c00046919f524bec6aa42b98bde0ae227cd1171ee20ad437884f889f71bbc2b8447b8c3e24d42388ad683a72a7454d8a9280030004063d0211f91000604d92e3018e026c0e984ab00024ba404881a3047a4e8c0ca8fbb1111031e04d81d30956024404481a3047a11ec7af93ff0e961d3c72191eb229215542ad80c712f511ee19d834f0136074c23d872701021c748a485530aae3b1a23dc47b06020d1c0e984ab03460e6c04d80990122022411e81bf1bed11ee2ad878083a7026c04881a3000208f4260833b03a60fcc348847b115222bc27d906b22991a4600084c10136095c27dd2e3064113de3d388d311e223f4470890483a70c04187809b24aa0cec0d192c103a60e3c248819505ee05ee0bd8e0e85ef026417b417b9b12353c6e4817b1a0d0bde8958f8305ee265c2ae80c483a7026c92a80991c1a074c3d3890311fe117c51641d3834600042608e0d03a6135a25dc02903a5095e12b877f03a708f423f8fad115d06fe08b934b158506f60df8e7c8003000425d85971d8245248ca4001896a12ec04d8f5b037a12d425d823d013606a47ad83cd0962000427d831307e61bb405f9246800312d496086970002135c18983470c3e04944318e36837b0c4c9df4001837a14e425d809b1eb60c1c1fd84b50962165c24881950d2e1a44189834b062e249c48f8111194e35c44928000837b12ec04d83cd07f612d425885970d2e0d1c29c8f5b037a0c4c4939188837b14e411e8f5b03520c1c0c1866f09220654189834b062e249c1f986ed03a6135c51381bd046610b449891a683a71afc0888ca71ae2000414185c509ed00066968ca71ae2074c3c48000978f37bc70f8dcf131234325c9cdef22d23552562cdf11b4a371435b8dee956b086c0a28106955b360c6c78d910d6e35fa02fce1b00be377251ec47d0ae1043e220818d021e0cd24f7cf11187d22ee1b98381155910d64e8918b13b9106645d89ee85573da421a416998b631a463d86b718cd04d655a813502d20a7c155834d22fa45ec20c8ac514792e0e14083fb127105f60be8d470af637b25b4cd791aa52d9e010847b216d2cc66a991691bd92b666a78ce71bd12b163b7853f12cf1ca44b349ad865a0afa332c0e903da33ba155c135069a187c09a83390cca1a0c1554665826a187c0b4829905020fec4b3894c8be709bc85742aba2ee1af46f241fd9b3646020b4c61f156a1ca438f853f088204d44d68ab50b22187c38f87150d0607f42f98169263e0c64189834d0672199402483e5055507f60fe85711f020a8255ac9ad026a0d34002831115670a04555c3fb149f3c3c49c4a31a156)) (q (ReplayFast.packedGroup 6 0x2de41dc852b212e2304682408984ce01bc0fe85d901220a5414d8281068a022439c82eb27a2423498780a102ce08dc07083751509059e1fd8167177223bc7a6935b14aa0dfc8c741678fbe4f3c0b340a1809e10447f0932b0a5603ac05e8478811301bc14d8091068a0ce413381fd0bb20a5414081110ef2423498784df05fe0284044823701c212ea044c18107f60fcc0448491037a1214155847d11662542050d08d07f6342452a93bf098e028217fd30f211a0c842e985d907e6013c17f8483046e12ee542923506eb4cb41ba87de8907013c7f085332416182217fc04f20ea4efc8a692df01d602f43794267a63a01bc04881fd04863ddc7a585d30bb20fec1f9829b0502099c17f80e1077242842938fe106420bec4d542ff80de07f4121930f2746013c14d8ab284cf0fcc3b7884084af384c6a78c730b0a36220fec06f04ce07f4048829505364234987825705360c8419c93cb0906040c5428b7905fe245c5038532890734c48c1829b08f32ee43ef44758ece2cca133c06f24020a6c698918304da3c2c1218091052a099c814881b177247dc2f841fd812201bc9c2829505360ce40fe825784ae19320fed08d277e2de49e5832105fe34c48c193851772245c1b68f050ea23d343ef41b7a3162f02048c11f00de0a540db808107320d3419c829b0502438c0fe8aab20f60a040888f5903023c3c94181bd0b5a0fdc0488bcc83fb02049e8838f073248041fd920b082244ec88d41bd88f2366c0fe901e836f01bc0db83fb052a0a6c088861f03790f66241853484db090c81341b7823e01bc1a68d3104da0c041a2829505360a049008181211a4c3c26f83d9036e206c12b8f350c990f66987908d038e08dc0fa91eb205234248fb842e836f4234900826d16ee06dc7828f4d105e47dc4c2892d04ff339c6f742718c3a17dc1b4421f94fa051622f8a7a828738a41eb4099817a4212037c14506720d1404c830100de087c11b8d6b04e214ac291866b0a063fb413f8a870846050a13fc52b046e3a0c2a9923507b109c69fe87ed0e7224d417f421f843e047a0a1ce0b0285087e037814501020a0408882a1043e47fc027859884cb0dfc9ad416784ca2c82037c14506720d341a28099060201bc150897f1a2a09fa037c61f1e6a0a8408f908d246a1de4139827108ea01bc29b8ab7275e02846ed406fa46a047c5bc930f02ce108421183cd00de0fe448a866682cf42fc0b344759d623fa431d920b0b3a156213fc61f0222326c4c28d7484cb000458e8b1f13ea2bdc2728b1880db01b40c940998132051419082a112fe4c3c846811f0672137c9a7827f0b6e4cac2ae8f0b103609940888da7140a2ce423a86450ace474c6a54265823e0a8419c827f12fe154c1348371068a0d340008d151d82322425d409981320514150827104e648d408f913506420d14140811116f214a402783f104ca0e3c8558b8107ea161a132cf35023e099491a908d226a187c1cd836f0b3a0ab451e4099828a0c8408f85bf013111d623a8d5481330514150827104e609a479a9235023e44d4080832106e20d141a68339050200045bc8529009e167404c838f010242ac7ff86170c4e34245988b93075a19149de935b1a6e2d8a04cc11f04ca3cd491a908d226a00041cd836f0ef20ab416e85711cc202622dfc5bf0c3d16de9a785b704fd16fe1c780811f9e3ffa2d8cc190c1a3052048c6190986024426345999e1e2a1c49c45879e1e32245988479170a45a42b38de28a53493c850802b23fe02f40db44bb96222b8457a8d3713e5101e6f984071c0d11d67b78c7884cb1d443198ffe843f25fc7e94091812239620b3c1111fa505161408259051e047c066804d028a18142ca8345061e0c0c6f393d1211a4c3c0e2816707263fe41328f4d237e0fec30f93a324a6087c1e281111b0a31a46f08ddd1a021f7c9ad80311b4619247fe4393a77e14ac30f4265a7a242340e28264826f116409b8393149a0dcc52e439386f20dfc5b8426589220444543826509f5059e08f8145061e0c0c14785951bce0d14846930f0502425c0b38237277e47ac30f85290b0d059e84b93d1211a0714543816704cb108c4f64145823e0134147825105020c3c1a28265060642349878599038a0e4c25d814502220f5c1fd83c508e905169df8c9d0956051485044bb892242346b48111150e12ec23a4393823e0c3c181908d0b3235a41c94599851e04049e892bd0ea2487a2c3c4230c990e4e18783031f220a04147839302cf424c0b344bb958a16fc556937f02d111d66c28c691bc237746808e8f047b00c46d14167822213ea0b1c70519b2387a0abce170e063862063cae51605026e2be85751c39026609f8e0c8123134c2da86630d7902267ed852e8003022492a80008113026c0634001818e055c0d18163018e0694048808902ae08f4464834f06260c3c180809b01320244000823d032a048408081671f8e1c9a1ecd08d13f10bde97587ac85d71d343a88732837f2bec8c58b2682af055c3d380c6837b31cc6a78d8914c638420ddc7410d85055e063809b0132000411e81a50346055c19d8347037e0b4c080899708ae06f40dd84750c7a19647d385530aaa155c2cb8f83018a0bac9ce8bbf064106fe1a78157018e068c0d2809b013202440448001047a3f1c32c8fa71f82156c2cb82f7022e) (ReplayFast.packedGroup 6 0x4aa437883d7026a2572378c3170de21ccc7ca46f189f601cc18783151ad513ee1eb859511f623fc27d9313026913ee47d88ff09f60f5c039836089f723ec1eb80730b2a0c3c18b83150d724be430f9177012a3de400786f1022204747ff8a6d04f6424c5ba84fa8de30c3c35c88fb0b2a0c0c12884f713a6330c65f88f919810036378800c86c30d8454348ff87ae0c5c14d873311fb04d416c48fb9f2a0c5c39980e887af39c4187831700a70d3439980530b2a00141eb488f8aee223a47cc35511f113de6ae904509ed23e64e589ed15520d1c4ff488f8e0a127c44748f7808e25c2478d1770bbd23b62be86791f863d72471c29b1e31235e72e87331e2d234e0268ff8911f19e47e1888e91a30c5468348cf98fa0b0462f47e7a29e108a39ec2a3189d08363eb87e7041906ee39e81ba91872ef405242b98b020ae2460c0bd1dcd19ae29585230cd51f3609686510f990eae38183aa917b1ef47ef47198b121c6204ec729013922ee11583a69163004c5b348138ede204a457c199246122ae24c91f48c5308cc29c89e90002267a129c2530c51091e77d82469143010c467489b846e230a028c3f300a10a161f9828490271ba49be47c5a54e0aca387c81318821f146a18dcf113633020ccd31d0332297c000861f00160a4c59a80811e9a19320ccc5f9230611c42c98a870b2a1c6430f88a10002423408f930f00de43347e784df1e1a1bac38788ab0eda49040cc48ab96a62ae2450c59108e1227e2e78c108b6b2f642838bd089b329242048da687eb136c26c85b507e9223611a88f88b0b00042c2488991121d8c3b28ba291132fac3b58ba48ebf103c63947018e021da43af8c168e032ecc3ad8bb68b5716249ac85dd0b5641120b1ca9f02af1c040b1815690a707c439c484fa12e04d2420cd5119960b2470b482f825a20660e884a10fdb00fc0a88f5107911f3e2c8889e89db090c2768ff28f7b04042ac40c5a3be03140fb4723846a00042208dbf21e62cac7ad41b3846a000422081fb03fe3d6c05d81b300862bf2269c04f24d90b7e22482df089513262c383f987f20c441fc87bd07322de404e8935079a493c46f8ff7083e45742648a5f0982134c21043f994be01bc7ca930f211a494c7a3809d040a107c000917709be1c8c3e783f90846136c8ee891906a20d6c5a991a68f9f297c210472394be24d41f9841f04e21c662c98422883f297c03780e28523160c33c409d813a107c38c8723052a13fc3688290883f027438c852b14be01bc20f92411d2a147e7508420883f0a44100c0010662358413c835121c6080204ec09d01c6147c52f8111083e39c47e9451f8102027428f852514be1ef4208811f1f2a457c5a98f4d234d1ef604e8a5f01c6108a3d6c9f725e11d3e45d923684f31d3c3a58f8104f11e9e03e822b0ed2171c4894621843622e46778043204112fe6d584bf1bb117d62fa86208f1b12944c640a78526002a052c0a50002029a39dd1bd212d1cde27583b48e670a6403745d7a2820d543e787f7070d17461f9876d0ba2175c42047278e96262a387d2a506a11b6639087170d16480c2ef46bd87e622f46ad44898e421c5c32e84888ccf08640d988d68cc71104009801b233223e2324cbfd179a189e23189d88c3327442318bb2885f3424217461787e641dc74b4039807200cc61545ff857e01fa2e9c4911ef61732012ca0d17ca00945ce407f83fe01fc51a45bf8b7e174a239cd4308e6360a158c2b1197513b627693448bef19440968dba8be308ac92245e7801631ca04ec09d00dd178e1ee85bd084117660bb8c228ba70f9477b906f089d11b635186df08da443c41c88528b7f0f943a689a88b6f17dc9e145998002022c0054587800240d42c2c00b023d1566000800b024514de116888d033514a63c6842289df000400544bb94be1932257c75f0e1d12660008485853e002a241c72f14b107760ee93d088fb1d3439b447b848211e652f902687630ec423d847d262e3f1c52243b187620a7c4bc43b188f237a46a782811bf2120c709917123520ec424c83fb23ee380c27784af0db21792241c58b0dae179c939447d852625e223dd381150e291223cd2831489097601c825c88eb095440c82b50566178c9fb42d985b22572203cb0f136a119458642d98c3e3fb47e382d88773004c00d80a48513373463382891a850dd610c8ab485ff338c6858289187d0b664e98cc884f30cc413c42c580f6074c63b42ab8ca2252a133ce851ac1046e923811b02024cf212bc2c5152907f62038c70837b013c8ff41378ec611d2050caf1026e1682048c2b3055e17fc74840898eaa0cc49a1406f823e02241f9806f014206f498e8091046e16246f382951e063d34182908d27a243341b3834517861f7a0dec0a1052a01bc18a808907e6012c0888091048608dc07580bd17720b6412b416785b22c12050c06f01120fcc050823701210286037804b0672028430f8081062a45dc15091ff266d0286050806f11a20c54182808907e6012c000930f0542024426f8237266203ac5bc80bd017e0d9c0b392971a2a10847ff8b2d215634f20b3cbb905420ce452b873b0fbd0286037808907e6090c048c04b261e048c6ca93a281130c44037c34d023e0244037829b03fa176413380891e06423498784df211a0fcc49a83690c3e11c419c832108f6))) (q (q (ReplayFast.packedGroup 6 0x234407288f300ae011c18b831511c615f401b8cd2808f01d446880af11e60394328805700b61c0c05280f7006202b40598053061e0c0c18b83151c8e03b42488e0b008e071c0f280651cba03d417b8e93038a487c080875109d901966da806506b9011e69a88d300ca011a076c7030afa1adc2fb8db5038e34d2052c07500ae23cc02d870301660394328801b11a2029425283ff132a1adc0e38d351b4102b6381857d094607442fb40a59bda01d602b80b300a60c0c18b859b11ae3e4424886e480b702cc02b80e500a60c5c02d859b11ae01d41aa8dbc80eb016c7c88491062e02cc2cd88d701ca23cc328805711a202bc018812d00a648843f187dd0f3e21cc0a881c71cf215dc33c83851b7a1f349058e6480b702cc02688f301ca014c46883170862036c02d80ad00ea48843f1879f278d01d605980e511e6194402b80af00a623441a9835501ea370420680f706fa262202dc8f311a2129402b80af00620394096824f00a6016c052805900ea1f7490c922106460d54076835301e903b66db83d71b0101d625280310f3220240a780750f1902961d7812d049e1dec3c1879910e61f84052405b875e016c20090e881b7014c72540b380a602cc46880e5015e015c47980ed062e10c472580db039a04b425287ec81b71944018812d19c23354252840d111e1e4c1e380f70396202437f889901b502ce029831701da10c407288f30ca2015c00d88d1062a1c0c01b8d9d07fe334a01bc703039a0b2c01b85d7016626540938e0b1c7a1cdc6da40f7881a0ffa076c8d101ca23cc076857d1f22124402b8703006e3322076c0531c2102d61d48f7080af0c3c6ec400d8afa1944018800d0f1a415437e86fb1012015c40540af91a20394096801b00a60c3c18b816925c603b405a8c87034e31f425280f7054602bc6168d35038e1fb2057c4a5007e0ebc328812d11da3d744a487ed0dfa1bec404880f044207243ee886924324884896817520961a943f887f30fde1fa41078867064e02bc2f5824a81ef006c0b492e3061e02d463e80ed062e321c468803f01ca194448d84a5075e014c0d3812d049e31742f78ecd12921fb4404880f101a08843e587dd0f6e21a44309219244219e4896817506b20d5c37e825103b2093476d82a701ee0fa47ab42518d4e1ebc3d587e90f72169419340b580360c5c18a830f11a203940b480ed04a232b497186510e0602d401f84a5052221e44088882816b1c0c328812d18be233c35b83550f9a12442518b7f11220f846458c9109d630bc0e380b50a5d0946076816925c62344072812d00360c3c18b831504a20b0438182d5132a0baa16ac1c71a6a3202160cc97195e15fc40c425180360c5c65680ed02d24b8c072801b11a219442be870304a221cc33c84a5191d0946076816925c6039400d88d10fba20a4910835301ea0944617885908323232128c7030ca2129414888ed132a21d41bc88611d6e30cc1da873709c2193c61a40ed82d24b8c072801b00a6234418783171966321464a80ed18ca094442186d3101e3b32076c31700a6006c65988d102d24b8c64a84a501ca19441878c8506aa03b49108c3b0fc61f74026879f10e6210c14881c7070a1f347fc8c9e84a3071c0e68d35187505a6029801b1956006c1878c7f07f6039400d805311a20c3c18b831505820b54328857d0e060ffc0b48251185e073416580370bae128c62f8c9108331cdc0598c8a84a31c0c9378739190207fc540416991a20fec16a80e50ca21c0c1ff82c100360c3c0b481c703a234d41288f9124de124435b8c6287ff00fc252800c84a334d462f88cf0f9a234c645416985aa1c0c16083fb01ca006c468830f131205a4175825118be233c1aec35507c10946026801b062e094447188d7017a397469a855525ba07b41998eb885d71c0c2be80e50036234464884a305d505a600d8053061e0c0c18b859b1f22235c248816885ab006c18b8cac81eb0c5c07a42c181ca006c4688317195a328424e885915321adc61b887318c21f7446b80bd244215546144037806e07342fb40f59c72235a072c3031b9102d60268f15017e09b40724057931245b411087dd244206b490c8651025a093c252803f075e03d41ae85ef0f6e015c160859f1ead015e02b80b50ef503d63528175025a093c01f83af0fe21fcc3f787e91102083c433879b01ba03d42cf863f0bd60b5431843e1a33e488206dc7dd244102ce16585ed01663cf443280da87af0a3c75040a5894a0292175c9950bee00c463542c18f6a221c06e41a78afa160c71541279a2e395c2508e7681db073401b812d0ca20d5461c8150814b160c09686512361011e7118e4d1c7a1f346da401b8532002c00082991ce247b4023801b07f63a3431e401b834e068c000819500a60c5c8f682991ce210c402388d1061e0c5412880a51e1e33bc20c83e1003603047cd808f024e00aa052c2991ce247b41818317062a0d3c0ca91451505019672582c11b69006e0238299014a019400d801901da155473891ed00a60c3c18b800b08320d1c31e84751da637641ff82eb1185014e47b830f062e0f5c0298e7087af0f5c2ca88d1061e0c0c18b825109f60d1414d86b90e6604d427b8c6b18f631a46338a871312071c4f644fb87ae1654468830f06060c5c18a8f95262604d41b08c2b18d207344b443d789f6) (ReplayFast.packedGroup 6 0x1ecc0c28f5b026208d4293851d021a007c2818fed00360d2c0aa815f208240649b0800921c22b4c0848e6d0592017a0afce0b1df2094475d806b16a61e120aac00117d227545f08b07045e1b7c4c189588263058411a85270a3a04347ad815502623d6c0aa91f682633d6c11a84bd150d007e28e85271fda08d41a38161272e1ecc7ad810d030a007c098815587a63f9c00485531d7607f2098cfed0a4e14741a38161272e1ecc0c2801f046a04341a78f5b0262382c5d541319df212cc75d8c88803f2e745cf8ba717422d5400f86a9106a21fc1a792f5174904364c8902122fd01a60c38001088208d43d981e902aa057c0f08069020e20c41fa855f25fd029e52d85271761018e0538ac7162e04341378bfb00c600041638457162e04345fe826f04961da41238803109a06341298131044e2d42129cb17021a09bc682418d962e04341378d0500c62ff40868a5f162e0b1c22b8103031a48cc520418d8002091c137824b0ed204c6098815d0319091e3b488bb1e8a288a0c6d0d507ba3ac4867810114be1ffc4018839109a14f49d7850517ee08dc83990a1085a40b407090a9031a2d7a098c63b1a09018e0988063048e0b1c58b810d17fa09bc5a1839d14ea2a446828bf7200a43543ff83dd107240b419e8b5e8263091c22b81310219018e11b82470eda115c0538b17021a09bc52f811f01be2d0c68282dd020218ec86a815d07ce396c1298ea500c5091e37c8001058e2c5c0868bfd04de092c1ce82470ffe2004440886d17fe0a3c16ecb43219e3412147c5c504961da44988d7d0e8a1a8c34f86a10c9625d44bb860b0c0e3c7a137d07b14be090c08f861f02b70194091410d97fa0004163815b021a092e119822b144104360ad8001021a288422f8a0c821b2f3416380a716ae1ffc44087a502b62c5c000807d0f4e117c22a85d904d22d2c60d8c1d021a04040cc826f1842002c125426f821a0fb47588f710c023f2c375838f05be107460f424b8b8e183465890d501ae23720adc0a70002056c5a68b41001609b422a8b4882b7090c3de40a7858e115c5a182ed05ba0b8c053828f1705029e171828f04de09cc05381010002165c17b824b110a15c430a82ad1d06486c0ad82ea85ef165c171828f04e60b74976839d0cc20bdc7ff86150cba1de4189831927110bde171828f05ba4bb431d8a8b0626379c5dc8b2485c7029c08093d10ea20c1c08f908d257a0c4c1b542dd814e0bdc16e82e327a24bf4181c01b05410b8e14a9361150d0b7636b8c9b150e0b8c32c82a104e60b7430a42f7814e19bc0008be5141a1da486287ff0fd2220419c834d16b628345f3801b22064c8c88240a782020004053808b14be391417b8a5f226e126431e42f794be2f32176c06f1686077417690af09750bb600080a683bb000479a80a703b9056e1ce907106fe056a175c39d07c50b7e5f1856f16c90b6e61f8d0d1e22095a16ac49900de1792165c60d0c3e3842163c2cb058e0b361a48baa85972eac7f2834515462d342e287610482000400590e716a20b2c5a58f4b04da0cdc1c48b49166e2cec315925685972d3422c8b4902061562163cbbb1fca2d3a160c6291f45093e139824e844728d4112822313650abe4bf82a0855315944db42a7934229cc14dc45d14f90a468608477230d098e0ef906903ce243a128d3c526d1093e93f86e6818f0dec063424d8456419a063ca3515e6031a125c8851ffd09262aa858f0b12217c7dd41d18efa13ba0e5c221253d0726116822114f506ee547824505da19bc07641a784460894501800113a101561e6805482d308d46754151877a09b2093c8b107b2136a07ec76d0d12494424c806e80ff3eec03f40f780364c5a07ac2351191000e1aa85810e0e17bc1c387f50fee1f2c3e082a900060982076c01b0641039686a88ef05bd036e15e861081af16342d684110bc102ce24c811e815f101c94789c0815b297c2098134814b143c36f81af044a200c3fe87b10ff221dc0eb81d909d2139c257812f0c1a035a03ac1bb0e15019600d81170206040407e82f306664fb4032807500de0c1c03282f30666040408b810301fa4fb403a806f055e086418981c481070c4c03740758aaa157413185c90bbd0196179810101fe045c07e8219019a020c0328d551aa6191403a93e1014a0ca416d40a5822e346a03ac0fd020203fc04182a302060dc405682cd05421f445528b9515a9019617983330aba045c081806507f64d2464d406580ea092407e8101022e03fc1798083066617a447782af0546040c088806518f231dc63782c70c8a0ecc634835f015a319c1508c59154a2b542d185cb1dd610f442b885d10b61f6c3db882710c2195c32984690c1e1d743a340758b0215ec70d406585e60ccc2ae821500ea02bc0328059014a363a032c06500e902be08b864501fa040407f80831a3602b6199855d042a029203ac0fd0202045c07f82f301060ccc2ae821500ea01646c680a5917a0ce416d408385020f3c5a9407582223bba032c11115dd016e84391e880af160404140538d2e1322023c76920d900de083844a8037011c48e801b006e036a00dc037008e163c14d88f300ae2344057803101ca006c02983bf00b612942c18d2080b70fec2f085ad250100de46880e5015e23cc02b87030ca2016c01b840b07fd016e48e8046806f)) (q (ReplayFast.packedGroup 6 0x2dec2568b9d06e62c1a001c017060e4bac19d88e902c208d40ca81870d2e0e640af80af038e04bc390940914e24ff49a5848d0006477c902855d1f061eca097c017060e4bac4748161046a06540c386970732057c0e3818d08fa418453893450d9e000e5dc81bb025e35346eb8e091b8e000c6d4412f977207a40978ce31a8a34fc0f08d4283d334346ef8dcf1b62078624b835515d904be2c0812f19fe344c0018cf8825f04bc02f41bb9aa2381470b8dad1bb60ae46e5418d830e048419d80af046a3fb41cb815f0732005c34b8161060e4bac281914f03ca1c5c7e688e92332123431092bd22762ee412f81be830f005c1cc81870e520c640ff4187873206320c1c27901ed057e18b8016815f006c05781e081cf04d403040af802e02bc395872901ce07fc15f830d015e005c2c8872b0e2a1c7c090844125d60cb40af87550d0622120afc5f90b221d4c32d824f0cf9039e00b80e7015e04847f6804b24da22e4355821b0ea6283a073c017015e1644395872902423fb453892f90b6e283a057c1e1015e0e6400b815f02423fb4183801b06324bac5dc8a711ee2283a057c0170e5a063405780170d2a1a2c390815f02424664499914f0e2e1cb41408fed25a622dc0738043030e478c0728eb1055e40fc1fd8ad882bf005c0908441015e1a0c34a88b282ab4db47d78d46815f04847f68048802f0e6400b4061815e101c2308463165d005e00b806103fe03b4335815517f2341a0aac01700c207fc29581fb024200142d5901905b1005e030839901da005c19c812102be013c0aa8183282d057e00b801b00c20a045279283053e3f1a0aac04f24623b2c1c8406180c20e6418a81211fda05540af4061802e0d340fe81e90036048409a801719ea0a840d2812103d204d400d801703fa33d415081bb00c242e20fec1e90036048409a801705020a4c14a82d912da2a1c4a641fb869a005a0f4c16d213106ee1a68135117233d416c419b864a184a00bc399003606ec0cd8121002e0c149758fed218e28c44d641e182423fb486341bb873203b400b81ff003604847f6819b01c601243b890c701ee0afc19491e308a1066e1cc8017031b006c0908fed02bf3eec86340178732048400b815f001e010c027804b01da0634951866b0242382c1038fed0a9906368bb813501c62a1c13e80f71571057e1cc815f01da006c00b81211fda060c91881879772431a0c1c8af126a0e420afc017073204841cb81f102b205b40aa816112f249b484b813506a216cc3b6865f06c21734087c92918e5013610d8664802f013400b80b9042a08641cc81210882057c0f88159060a19541028107021d057e02680170436085410c8399024219940fd404d802e085410c8399072e3fb4021804f00960134076835b03f619ac281852b1bf2382c33d401782be0e6409084411fda060c0f881550e7641a400b8135030b4b4c3264183867a0e64076832b150a4a8c0908fed000a25720afc121126505560f78852824308dc7f6812102aa040c2ac8123265a25940c181e303ea022c08180df01c208dc3f5882b027a2b0475a815e8307022c08180df01c208dc1f9877d116a20ac9df8ac10a46057e78285a70aba45520aacfed046e048407084bb0fbe048c846806507320fcc454815927fa0e4c3948fb71a0a03b43358e0a8243047c0908103097501663b1899b045a05d402c815510962274281815f138a0e5c51a8fdd0a1226e44de86e9120d057e44e85030d4a310c1138507137228d44de81b91279055602c86a502ea1d8c3d287e9110243dc19393b3068a268a02cc6a502ea1d8c11689b302aa057c0c187a50fd22204126819b151e0c9c12280dd276601640188651094615dc33c8879081e1e2a0c1c05d1365057e0ba8f991f6214dc1b8884b028e057a0aac6a5045a310c95889b9146a05b40aa89bd0a0e3e647d883711096057e3f48881037505569588a35045a1a9462189b9037214840af84fd23fa055423589bb1cd63ec20afc6a502ea1d8c11686dd0dea26c41bb8ffb20723d9c8d78d370ffe1fec20787a50f72066c321823c82ab4ac451a8521037213f48fe846b13763bcc8878705272620f20a5c363073504c62c592f922ee186c3669190821b16fc5fb403b80763cfa07ac75109e21132034c00f0032239a02fc03d02960982004c1610012017c07a831300d103d602f821700120d3c7f6823506960c4c0d181b323a2149c77c8f090845017e19d80091fda187c1a5805f01ea06cc03485270306008c74185530b1a09f407b810881eb017c1a5833b00363fb41c6830101ea437c0c1821b021a01ac45285530aba4b9c15a410d8346187c6fc810984ae384207ac05f00020d2c004833b08821ecc04780972262104c0b488bf202a437c984912f0e96154c2ab827d1daa03dc55a868680bf0d2c004833b00363fb430f81c703023c3c07a806913ae017a07ac61f07f606540c181a311460b6c4a78def1e52095a034c23500021ecc047809719de03d202fc0091e1e3fb430f83fb038e0c0483e8bc6803f36fc0da87228013017c954801b000208d47f68009003e149c28e81a506760d3c1a5806914d20ee400d848d1f762db477c8251238203dc54a4069808607947f5405f8012437c84540098012007e11a85408013149c28e8009030e01a426e93ff07be4e5a004c34f02c2) (ReplayFast.packedGroup 6 0x1e941a287ff1df62bd2125c3fb11563f1a11fc4c30efe03b211ec0011411089e3f58117252500fe0448048806b010401a403d807e00f462a421f9406287c4708a16841b1bdc90142058eda1c420c9c6191731030e21b84f109ea13e4061408991be35ec224400592d6022438f87250009052e0a585490a7d052e98e813511be164c2208193040a3b7c210861f0c06052c8bb8d7b0bea1cd498c891120b63f82103c0030c3d081689e81fda4a6187a0f0c76f0e5214fa0c9c5490a7e15247f88f8b0da2052e4b3861e803b1634741801b0296013c0c99201082e4c3c9d18243249602f400e81e101c60bcc3ef41e18296480420b806e8327052c00e920121be000c30f8417046e048c03287de82971634741801d0092437c0744029803a03a40fa8027a3f6012200ec01d08824804208804f09a6466401b401da402104499585a90b1a105c9b185a71fc61d4c877801d00de177a00ec081020600041a4833d03c2007401383f30052064c0a541e19fc622cc31a920a83871d3c914923682c71ce40b14197905a0bc20c8cdef1a0637146a38e9b198905ae1a9815508b6444c8888c490e1e0f220a8c07b18d1043e005810e82271c7c3aa402f809e2302003c1130b02097477887c3000e00ba0a2c1772569014611b906507e642840ff816b00a105063b68689039e0fe4398413f8df2187c4fa860d00b604fc4ce80e91db904fe02d8a03027e4144401884d02823ec450c414193ea183402d81a714060e1409f8c4d142e41443fe887707761be430f82431c2e1464509867120fe287209fc5030a2a4e1450c4115870640da03ec07704421ffc40187a50f2e083c08a819680b704fc35f805b145e45e453e807d14ee1a8c6be8887100a050452d814513423afc1a389ea828b29f409f807d14ee1a8c35f805b145e45e46be8887100a050452d814514be3ba48c781031df9051609f86bf00b628bc8bc800113d6072453341418e1a43140a0405b80fa29dc09f834514b6016c53d8a7d08ca13940a0c24f1341016e1a28a5b027e1d9402d89eb0002268411783a70ffe220403e8a7714fa1c4c5338341013e290c03e8a77027e1d9402d89eb0002268411783a70ffe220453e871314ce20e435186c90bc640b202dc13f0eca01f453b822b247205dc2f883a714ea016c33787ff028e20e4887846b0982140c28c852514f22a0453e86df049501f60a08a67043e081c0a08a67028a290c53e8463134233cc1218151027e05045338a7d0b86070c52d89eb028a290c35d81910d7e28bc2f2807d0f4e09a474e93ef00160f1464141c3828a290c0a08a67027e1afc0e189a1000229f44f585c3067e28bc0e4c5e500fa07820e1c141038505160a0814503fa27aa0e1c25114cd0516533813f028a29ec53e86a50b8635f44438805218a296c3bb823f1fe226820a2c539043d050653e814514f605041024145828216fc1534141827e000453e89eb02821d349e7918f20f63cbc9c28a8114b6140c862824b146a1ffc3a0823d11024bd453a4141827e29f43b0800113d63fc48c793cf028228bc9638a5b010205120a0cff1231e433c51f93cf0ea21894081900907ca04fc00089eb14f6072453e876114be1afc8bc8141113a140c23d8a5b028a24c433788710c0a1cc20a0c10314fa04fc4238851041a20145218efb032243e452d82411e5a08742d381c3028104fe11389a1027e093e00089ea827f089c4d08a7d049e14e453f825314b6431422f87ff14ce463c41c8a5f027e28bc1a185db148610841ee83e504bd04fe11389a1049e29f422f8a6714be29fc09f86d7062e4e0209fc24f0a72094c52d918f14fa117c533918b044e268453f88db027e29dc357924d1dee1b6c04085d504de42d209fc24f04a6296c53e90c50ffe20e43d2918b0a0629fc0ce8147027e1304235892f067a290a09fc24f0a72094c52d918f032a089c4d08a7d027e29d2113c227049d09be28184d7052211dc1f588ca84bf40b453b413f8ece14e445d87ff2316133409f83dd01024caa129c34914fd093e53f8a7b029a27ac53e8f2f14b61da4115824f11761ffc3d2868d134201dc1298a67054e16fc80b8a7684a72684128c46314f9093e53f834d145d092e1158a35048f18344ac423d94fa16fc539824b14b608f412389ea849716fc5398ee908ba2682123c60d04560e0422e89a1270a140c28c8c4d14f105161158b571006213453d814508b214f449d84e514ce29cc85a8a7707ca11dc9af42458eb601d6122888100ea1b0c44a8745274d09163ad886b11264eaa11ec00113420a6c53985bf14f6089e2328a7c840f29f400089a1040e16fc2318a66840f0004153420588ca26820feca6714fa000423189a083f72f444708a6683d306647ff41e1801631da0ddc14d0bc9063645280f6830f20dc0764059938626bc02c89be806700cc811415f950a3fe2097c8cb09fa1204466412d9a8a37446898c691bae126c205916882430b4c22b8884815f42ac15b40178b0204b402f400382be02bc00b812107321a2c34b8187000604bc84b818d060e04d49758fcf001612fc162418d8e2a1c7c27f412f802e0e64057868b0006002c0c386970d2a057c0908c731d06002c2a1895f00f5000e4748161046a06540c380170d2e1a2c1cc815f02420e5c18392eb00061ca484b813527fa1f3c2468fc70fb2)))) (q (q (q (ReplayFast.packedGroup 6 0x4acc08187510c6e3a8c8098087027a10b4072856d01f242842cc91f717b214445e640f9846e240483940e5846e1934081813d2566021c71f818f046e193408181670c3e03942ac88b705e503ce02d90db0a261e1a068c53912b9033e06780f308be034460540f397a203462848252819f14e42da845f1ec102962d88b20813b3a14834407580ea286404e80a521da033c5018a1f255e016a052c0750a9e08dc05240cf80ea153c12080a580ea286450d845f01f211e45044075813a287c079807514120294346814b1436033c4fa80e90c1a333a067c0f300b60294346899d01a627d2052cf2f01e6016c04e80a5143e2874338851714060e0c06787411e81029650e80f300b601d4504809d143e3cbc50190510ffe200c41c87f9014a054c50885bf142a034429f85410e921d341088215089a113c21283dd201e285c27e846b0995034603a8a0901e6016c5098f2f014a054c50885bf142a267404e8a1f1406414440187f90f620e0c0d385030a32285c10f873f035e13a462681d708de034421387a1029d0296079805b013a287c5098f2f14060e0c8288a1b02224e140528519142d054e21c855081e703cc86f8a1281e728ec0a98f2f027e27c450d8a1d0b8a03cc4fa4153813a287c3388a3b143904fe09f8345140504fe03a8a091436027450f89f5027e2674254845d0ffe284444085bf1476437c50a8a1d14261a8c97a413f813a27d430f823b00ea282452f80a382b6047a03ac3fb013a287c50d89f50c3e183403a89f10b8e028c2f28e7881e7287404e8a1f1436183450183810489028e50d807513e2171c04e8a1f13ea18340518a131476016c1c285170692280c0d393270e86091a03ac345013a287c50d89f50c1a028c509875b140604fc1c08a3b143a19c42e1807481470fec50d8463133a046c50180a321be016a051ca1b08c626741218491013a287c8288383014a285c28c8540813b286c04e8a090146054c23180f31339054e04e8a091436117c50c40a393ea028c5018a13035a286c04e8a0920f6118c4ce409d82a641ec4fa80a31406286c0a98fed00b6484c40187b10ffe220441c837f034e027450e8769133a034c2a885bf24a6285450986a302fe1b040ae842903b6082424e84ce82bb128c24a81d50412133a0a9ca1b1432081404e8a1d0006016c50c89f50146280c50d9213100621343348a1306fe06ac7cc8a170a0603e437489f50146280c50d800300b6484c3ff8839013a28740a988c7010242949e7815d265610b450a83dd02de132c23584c082a727d40518a030d2e284c0a981ad94323ecc129415381463fb402d8a0313ea0dfc3b78ff10626092a051c3951e8e3d2c2a7409d80061a2c051868d14be231c04e8935277a1c64138409d81461a3404e8a01118e0e3c13740a3813a2804375805b0eda286c4ce868b0a9e052c40987310716285c2818a0313ea06bc3b48428813b06b4001868b00b6286404e8a130a2627d41bc83491f32280a04ec1ad1432231c0e78153014602744038311098d027650d809d040b11944ce4153840a285c37188c7035a09bc1a98a1b072a27d4501815313f642ac9de41ad8eda231c0a5868b035a14940e78730835b052c3458813142e016c346899d035a286c509850d0692280c3b4842913e909be3b6878111a9092e02d899d13ea03a4472417f822227d423186450a9e28240bf805b01d2034c0a58cce82ff04442a78645140627d451d8fed143a187c50f817f07023b44500838d1bbd05fe50d85c513e2118c50481110a9e15442df8a1513f617cc3518a03045e27f4125919d02fe09a42a2424b93f604448578550843327245b0846516c507f6326932b12b9028e051811103fa187c001805b0222187c00180e9043107f62c983d303fa257210cc14b1242431a08acb2116322c5c57b923913e902ee4be80f68147028c2c98e710c3e11c446f8053000626dc07489a7057e1cbc392853f009225f404480d701ed028e2c9861f08e2000c02989b701d2028c84c89d91f220afc397872b156d028e029861f0006016c2c9861d0ad2237c97c917724a62774024844d043218244ed8509068a10d2029c5930c3e269452f811f00a63a0a021c0431ff203a405184991c1d028e2de80a31f8e03a4051826f0232297c12f828100860a4c08d827f0332187c0759177017602045038f4d13da25cc1258483157d028e08a80a301d209be52f8b7c8147010c1fd826f2186456c68880a284df045413784031be909be1fd8ec10aa648947a6874d1fe2046c32280812311045608a8413237e384208ac26f01d2297c9b191bf1cbe100c0218a5f07aa046c52f800100e6092c21d8cf317361a3483d8a2514162f745ef811517b509be13780e914be46fc732426f8086441c12f82811b720af42f786451dc5097e27780e88197047c90680ca8027243401c8ead18ad003e009800f06962d7212ec49127822ada00cc019001e211493542538006016a128c7650ec22bfa107d0df1fc1046e00d811a81df03bc107411b869228e41a2878904a206642a18251086600041a2800b04a206641208fbb0712046a128d2b905e5093e2b9927d089d092e25d8e86844f22fc11b922b01be089a0e9c5ad0bb9044e38a8112826f002c140801b15b1039e359890d00e6092c0738a5f13e62c345708b11045a04dc75e908903a6) (ReplayFast.packedGroup 6 0xfc30183191c2a37b46ee8dcd1a1605f4417403f9c1e04c436b80a700a6052c01f40a78822029a068c053026902161408b1b0305014e0428a5f00a6108a042c0850626107a042c58914be0fcc042806f1452039406888f081cb297c042806f1211021630f8319060e1b5c337801b0b7a0fec0cc808100061ca451986971aba044c1a28a5905021a7404285ff212e2952042cb890b42021416040bf8fbe09948c740a78b5a464204ecff10e96047494a924712e61372042c50314b224dc62783c480d7187c0844069996a33442528cc480bb0a040c6401f82c2007a017d05f005e0dba020cb1b0d6900de210864c804b05b401b802503de19da012c0371aca07bc0f881df03ce012c18c80690da2009402e801d08a61532012c0690632079c0ef8161014e010401b81f1028e01ac0b98133067a0074036841b23ee258c2e9802480d70c6405381e72696077c10e8161008235940f783f3009605641318107115200a47434069863200dc025816103de0fcc0ef81e700d6154c2ae8f3700d202149a5826303ce077c0f783f3013a16ea042c21b02660cf43d6806d1d0a16ea034c6ad1aca07bc0f881df03ce012c02e806904360fb4024406983de0fcc0f38069010901761f9805d18a101ae0ef81ef02c20c1401b8319040607c41e081e7014e01ac00d861f0f7a01048538d6916a62ee40b1406b83ce077c0b080a7008200dc35f8d65062a01ac85380f723e6353c6c48c731c1e0fec285406b863200dc92081e703be029c0f783f30caa087403582e8814f0d3401bc04b1aca07bc1f981f103ce039409c80a701be02fc9a581a109aa00dc02440a781ca0c6400d81391aca07bc1f981df03ce41a4131883f1d0a00a40a18345014e179407a414383ce077c0b0804b01ca07bc1f990691d0a0c140a1835119ee0be49038f7c828735940f380e5027207bc1f981df107e0c64131802920d23a14037814307de3a1a0a1c1e701ca04e40f783f303be20fc18c8263005241a4742801b1efa4f2c15040e581ca07bc1f981df00960c640ac814301be074403790a119ee137a0a1c159063207bc1f981df03ce050c0ad8263107e00a20adc01b0286213c18281ef017e02f41798820828735944ae40e5814e3594072895c81eb2d4c8f940e5814e079c0ef8161068a010419b8319009635940f783f30052098c48780b9017e1eb48048048814f079c0ef8161068a010418c81ef07e6037c08d8263005101a69a582628053106c00e8420801b00042208055046a01a44468cef03460004220823500d20154446833b20421bb41a580bd114a06cc000844100aa08d4034888d062622fc8f7801b06e2071c0ca8ab7001a00a40bd400d87f604d44b4800d01c9015611a8069067600240e383fb0002025c9cb81a91eb6006c0078055204a06cc8f7804f06e20c4c09a88a31a12131c3c78969001b2f1c5238f2908e600347884055812e029c6998054814f025c1a39397046a06a4007801b00d20cec00481f5009e228c05380030a5a03d46ec8df9038503d66278b350915029e11a8097272e01a4027805503ea0d1c00d834f1eb640840088009038e0fec0ca84910a4214ac11f866f060e029c29480f506d62e2c25640a78a06029c1188143175a2ed40a9d0f51f42227202ac347000227442818097046a006c1a78f5b001200040ad918b13ca1d940ae90e100aa07dc4e7815313c60e643fe89e710ee15aa0aec1f5009e04d42a1406980021104034415b86960cec1a78009000226fc77d87ff1102270c4d789a30ac217144e041578b7207120a9cefb07420dcc4e7414f88124f620a1c76b0a0104be39c80fd82ae2c8a07ccb1f136e118c58240cf84ce033a06dc58101b5021e10b808680bb084c02e404189de24aa019c041006503ce11081a681cb311421740dd80160b12068c5d5113d033e170854a8187162c2444087836a199a02ec21b0c2d011606885390a06033c072808700ba0114533811b17822f5411e864d008e1ffc41c80810d2e4cac1ee80c3028e1304235847714a22f3a061c0cf0a720344072804500ba08f4533811b17822f5402387ff0f4a06740e58bcf213a2d6202ec0cf010e1ba407285390a0601744838bc080bb0174068845f019e039404380c316c6000450d853b0a721e9441c888123f21e44126840f080a03748168c1501fa3012061c45f0dd2030c84e8c048187000422f8a1b19da42c460a4087808a021c22f8ca8810f01145158a66808b034404380e50a72193408180cf0a0606e411b80f3085a011499587510cfe03e42cc8122810f14e44b24045819e14e4326850301a2040c079842d03724acc11b80e5121e01143748ea50cfe021c2b180f8808b14e43268503019e034408180f301ca08dc0dc890f00a210b40618961008a053c07c81f91d520fdc25e81430cfe11fc3199045098a059c18e84d88187140c29c864d019e034408180f301ca14ec4a180c281e711343a8901281872f5411b81b9121e0f7432692b3085a10ac222814f01f2311c5e7867f03121b745ac80c3205a1aa459f883b10a9039606880cf0a72193428180f3037208dc072932b1e9a10b40978965046e243c28182a50206053c71f84bd09263f1c5e640f9a14203e20a7d2b30206062c44d80f8825f157c2ab856d025e3aea072c5390a06033c06880f3000606e411b82a50c9a)) (q (ReplayFast.packedGroup 6 0x3c0488a851772111c410404d80060d1414f828106320c1c00d83130dae001402490df202a466c74980c517722bdc5c5812c804f021c001834506720a5414f828106260fcc18c830700361b5c2c580510836009c0f281ed1496243c0368529009a4c3c0c390a0809b01340f681e500060fcc4159127038a1a3c096406d83da0fcc1f28375265a2a148cc806c804f000c14083fb07e629c46c9926d004e042c22688bf0ea222cc1b5868514aa1f2449f4051852a0a7c18983f30632162c2089147041e453c342940914e2468403880510091021e18c830706261b5c2c5802b0bbe257c027914f010e0fcca04823900820d4201ec03d19c902262ac930f211a2aea03ec4c7005d014e0518b1e807f270c4cd92391375001602980d1007e006c46f85930882023403e80490c3e45dc6bd85f50112042c7588411015a00141504053811a257401fc09500fa01bc01f805300360a842c88199011a0ce46f38a5703f9025604a808d00fa024c1038ff909763d34040861e812b01f408f82990166014c0cc8001011a2694073813716d2102480e408d811a187c7f6931d01d2164c2c488fc811b4c7430f808d1fda03a4238814b01f2006c15f408d8c3e1dbc397853e80fb033c03e808d013e187c060925320323fb40748935012a02a40f09399150e4c6424389d310f6043a067c08d0c3e494c04f807d012a023430f8fed01d240647e389d30f2a3332060c08d128a187a05dc15507e20c8c4c080f713320ca41e4828910121f7490c82fe813f052c046c0e3011a03442c9807d1e02012405d8770811b257403ec08d0036014c08d8001001606643028585211a03348df820700fa0d8404f875106da27b47ec8acd155e2a4c55487d515423cd47f49370813f014c08d8001001616148df8361003601f40be8207011a044404f8b5322ae31a46a2933b1b09027e0f4800100161614987908d22ee137c13d408d8c3e161476f8053237e0234000800b14b21c9438d8e21013e423400d80530002002c067807d06c24c3c5a991eb26e1027e02991bf003600040058199042a01f4173827916a61e42046c2070002002c846805302361d440cc80d880fb034404a406580360ff2023c58d0822074a017c02f13b22ff4023834b068a0d3400d833900ea2eac5ff8b5f045243143b487ff21660eda017c0f100fa2f34017907d01024f3c83d8d04805f03c45fe8b17013e016c023807d179a014c060806521962eac909880110da1ff43e987fb0fae02345ff8a91019a018c3168a5f02224e9416882cf0b7a1704151842107ca2fb468280fb1fe221bc83d938508461d24017881681e32ff458b809f00b6011c03e8bcd00a6030403290cb1756484c3fe87d30ffe22040008075011a2ffc54880cd0ec204445fb83d125aa03d4322856705a1030603e85871799027e03e8bcd00a6297c58b8237014502361a6804680fb2ff4313807d1756000403a822b17fa1da41d387ff1102011c1a6833917fe15bc5af407d87f6027c08d89d8808f011c0608047158e01d404683490d1a2eac4ec8a3b00b60cf45af817517fa431422e807d17da03c415d8b42811b0234023810717562fec77d87ff0f4a01d419e824d16bd041e1a48046811b011c1668047011a2b1c083807500ee27643468bfb00a601cc4ab810d01ee173c2ea8d05261e4234959805b2562462c60085030d16328a086cac7020e01d403b89d917fa43143fd87d700c60b4c023868d17f601cc134857301f62fb4995930f211a4acc02d92b101023002083c04701830534000854c811b18e45e6808d0016027c4ec826d2771027e2318bfc811b0534023cbff17fa3e7c3b080470a9a3414060810309de4c3c846855925660904040902a808f027c7fa8f9f17fa027c5ff8ac7001601d4023810d011a041c58b410d84da27642318ebf021a2f32023cbff17fa1d845d580470ffe220496a8bf702262fb413685bf0c91044e22e8ff113b1027e7cf8bfd0e9a1d5c5ff8ac701821ddc3b78bab013e011c03a87ff1002220443692d517ee044c0e48bcc82272ff42df8bed0c5641f49d240c197fa2fec2a68d0508be00049958bcd00ea0f741f2819f17ed027e000809f18021dbc2a6409f97fa2eac00089d91f3e11745f6874b17fe1d9411783a7100221b43ff8881100a1be43bc800900b60e0c23192c1179a140c8518bf70d461b0c04f83650c95027e32086fb0e8d019e13b8067049d00fe2de803e80570a7c005809f0056002412f4047a18a011c03a800900b500ae098809f1e5e105408e8499226201cc2de81130016002404b808f1fea05343ab87490e9a2c6c060801b034a1acc192802b0566016c65d80f315ee2b7c5718a9504d6244a015c44100564354172805b01e61a1c09d83a70ffe1f1c14682b5032a0bec142831303023c3c0b591a90321030604f81310226002c7fa874d0eae025c0048f2f082a047424c844100e616f40108aa70182096402d868702760a3407984f28183030465d82a8822704c41fd9131022504c604f829f037622aa08ec29f013e052c04a409f8932257408e809f0ee21acc10c8049082a4354098826b052e3622098cb45168e11944e3411d893218bc898800b02270a0414e8ad8820f0904000800b0236014c05140f5845623148ce40e5801204fa053c00b02a100fe01f80d10c3e04c439583070036) (ReplayFast.packedGroup 6 0x234029807f00e2090c0058a87229e013c76093c9208201bc2ad84ab06020222029c243000a002c02940718016021c08f80cd00e2146402d8bb3182e1cfc6054071810e022c346809314a60254566801b0016047c066850304860264003807107b64454380805b178a2e1a04cc00b00363f6204ac00b00362f549768027055e1082049c08701162f54005811f012601bc01387e681271a34005800106a20bd47f88749211a0daa045c08707f602348b98090810f021c0454091801638c2046c0070d1a0b52043c503010e016c828838310061ec400d800b023e0334002800100ea4b0c7198e8f0c1a001c00e909e8117016c043875b0016047c066808b0a3203cc57b88ad175d022e02d8087000a000440e860d070a38ca043c05b176e021c0008074810f021c1bf8b22810f002c08f80cd044a140c80188030ff61ec43eb90532586076410581af010e146460640878a6a018c5c6862d0e7a0b5a03fc0870116261403f408b810e2f6203fc07f001609b403f808b0d1a000403a822b00162f2c3158871160a0e043ca806f0cde44943f28d388117046c5cc4087a0f601fe5e9811b008a324a039d30f211a028c8f587de80e316bc45e406da3be17ec36740678206002c77e40618206469a021c15f1e9900fe0c280ea806f002c01b402d823e002e52f8005003600b4036800b062601fc41180668017297c016912114be010c25d800100160a4c85781030132006c0028499007e13640b3403f94be010c25d800100160a4c8578103013200fc016811b0036001403986b3121a0c4c5dc8060808700b418c80710086019a038c02d14be208c9c24043805a297c0f991210932001400d800100160a4c1408155008601c2036c319005900fe01f800100160a0400d84991f8e2b6201fca5f005a1a5c89b402d807e297c00d800522921554036802d048643ec0b3402da61a00147a487c5197600b2036c49914be001400d803f2116353c8a4855b09221a44000800b01160a0408c811700da341c02181c71a524282036c005096e0c4445393851772059a01fca5f0002002c045801b000a126401f831100da046408b88a717723f1c582406d800a01b201fc49914be001400d800100160a4c140815500e2022c049803f07e603b4113804300db3eec016403f94be1264002801b0002002c149828102aa01c4036811b06e2023401f8b35010d02360fa8042810f05543488ee5010e369c0588d72810f021c6f78e0120b1021e3df88610f862044322922301b63692038cd531a7635546a38645029d01b600d800500da01c403ec3111a1201f2038c739177203f2036c067022e0464000800b0116095445380bd1a121fac09e84c5005d019e52f8005023600040058293003600b4032888b166a00fa030c88913e62bd45888b0d16262b84116918b15121c141cf4057863e4442028c0070039013686a806680831e8c647403f807e2e64026804117a5013601f8b99000201d41158bd520061fec3eb894320022f2c9f3821b02022cfc77582a3009a01cc2c280cb0d1a2f5c81b8bcf1fe24e1483d81f30e96049a026c03f1732000403a822b17aa400c3ff8881009a2f3c3468b9917aa1da4000807517ae4b542f887950cde01ba026c03f20022f2c5cc800100ea08ac5ea90030ff61f5c9f38101167e03ec1348eeb01fe086c0598803104a1ffc419868d17ae2f2c121800100ea04447f8938520f60fd404e874d0a062f642358553207a292c1ee8431088602dc026802f087e19c425380d519bd013686f851903f501060228f98807f02cc7e34027800e01ba011c76904a22c0200fc03304c1004603b8a94800f00442c586d7000e0d2c36c87730d3612d424885df068e0c6418383130046006c0008005003e03a4004805509c607943bc820d24620d9a00fc19507f612b400f8fbb032228d46528ce3039a32e2011d255000d004600392550632006c0038001000a0c4c03f81b301d1003e1178233137d001e00d8313000a150c011858b0dae001c00785df0b5a009a007c007112e008a003c02307f600148988011050238446a78c73000e003c6644011807e3cbc18983f30dae162c3b98351060e010410985470a821dbc008400f807e003c8a785fc807f1b5c0078313000a008c00d85430b1634ac01f8485146a37e4002854307f60c646838e111a9e31cc6c489870292015a01fc313001e001400d8023082244c42a1803f023e482c9b187de807f150c8634027890a106a011c3130046006c002854317e9008e36b858b0bba16a42d6932b004e1b5c2c59273215e006c6988313000a008c40d8bb900c1009e455826d001e03a4011c31900361b5c2c585dd0b5234c418983f3000a01fc0618ef9092212d4064400f8dae003c00184b30bca162c2ee85a90b5a22ac18c8313004648040fe823b2742149c9fe94091b321e72011c3450632006c189800503fe3eec2338503096a47dc6ea400f8632006c18986d7000a162c00781ff0046009c14f83451ad6000c7dd8a4b218e2bdc86f90150e9634cc26d803f1371009e1898319001e07fc36b858b00561dcc36c895f002312d434d400f810e0a5414083fb060e006c1898005004e0044070804f001e47ec02490af218e29540488e7e801f021c14f8027009e106c070801100060a54183801b06261b5c002858b03da292c02683e5215e))) (q (q (ReplayFast.packedGroup 6 0xd3c486801b00863eec0228c7280db1a2c9ab80050e4d01560b2805480c7001435e405d804a05c2029c207008501462f2807c809f1d64236402181260d2c001833b001a0014084851f01ed00361a7804f0696006c04980070056058458d877300a23c3c006850300aa00240028235272e012c010848f037e257c124838d03ea0ac2028c00902c2105c023858d2042018c024404f846a0cec0b0819b215e0024024403d80b62c840698036806b0d6c7ba401180ea00440134033806a00cc01e404d8006010a00cc019008607d40128f39000a010c0fa8019004a1f2400193ac80330144187804303ea00940f58095009a00642098541009201fc037404d808607d4012804f04ba000c00293ad0086437c029804303d6013c0369387009a0a8404a842122c23fa402440538086000c00281090086078c0f580f71d0a03dc0278053009a01b405c832f00b90256000804303d607d42a0409380120002048cf0f172e37a2000c00112b901660008058801f0004007408d800248b2045c001014d022600080f8810f000492d40858002064a041c0010445020600082a88017002c0b4407f8002198a03ec00101b901ee00090c680e700045b54071800204ea037c00b114101b60008cee80cf0004055406380164682024c00100910186000877080a70004691404d800248c2025c00b0dd90116000807a80870004074403f801615c201bc00113c100c600089de805b00044e6402980022742013c001136d007600089da80171104000c027270a00040138ff10e96007401683f300523fb411b800b023e038406f81e50c46442c4878f351bb2055c3474001804e0074293868d005208dc002800b0002028c08a402d805a007401381f5270900a67748027803a08dc039401d805200dc00e8027258e046a013c037092200c4005801d004e01bc140802d00a6001400d80830d321a5c34283f306d2218c092920b012235648b48e2a806f007419c800b261e0074013802d00a600dc326806f007e3ef48b08423009e165c48a812123fd00fe005801d004e0c0a018c00100ea014c018811b008a06da018c03f006200a4005801d00de4b1c02d8043176a4ac434b8c18807f016c3b1822d0062002c00e806f0cde014c01f889d02a6212c424888110ee1b1c362804b009a046c0db404d8016009c8eb404b8d7e012c3a0876300160074037866f009a19143848c06809b0ce44aa404b8052002c00e869700dd00fe018802900160074037866f004e011428a850908420f9c1f283dd007e301c601895b0d261a042b8842b06d100c6014800b003a01bc0188697010d00c6005801d00de19bc0298001277a009c016803707ba010c1d6803f005201fc258881f229e463c1108e89092200140888d2d1ce639d46538e69113a00c4322857510960a1c3f49103060e065c7134043869a007201fc76309a100a6005801d004e01bc01691c900fd007600d806100164e0402685e507f62c6c003800100ce00b400e803f0052006c1a8800510362ee48a5804305ea0f12021c03f00164234987802900ce00b400281c501da012c063808901021ce40818042807f002c846802907e60004033804d00360d44016805305a600fc194827500da29bc9bc92f7020a01c4003801d18da05bc7c785310b9a018a038c0290002019c0268351007e0ca4036800b211a0d9c00d806100e200a40338053016a3ac405f406d8002019c0268351007e09d400d8061005a002c036808b270101b60008067009a0d4401f83310052006c030802d00a6001400587792156031c0368fd91772001c00e92c5229501c60058fd8807f0404005908d261e00a40008067009a0d440169175257900a60008067009a0c4c188801b06a201840168053001601c437c8081071e438c03e83311cb2021404588eb126e124405d804f037a00fc2b9802881172c6c80d91df11b10216038800100ce01340408351005a018400d86f900fa0cc472c800b211a438c1c7831306223fdc9058f710d62236480d80ba80fb0c4c1888301001603dc52384730bca007432883fb1e520ffc4f740718626014c042853300e201f2042c0670736014c026877900020d44016800b16ee1bd405e930f010a4fbc96c8754810b0134030802d00161d4c10093d1010a206a03ec31300f901c600d8061005a002c00e9380809b0184016800b00360cf40268007003a01c47508df88113014c0504071801647dc20d8070809b018419e805301ee3a84026803680e70014005807280cf002c12080050146019c02987de810f014c8c78515221901860168053010e469c3c888f50112140c5688acb209a05040308acf000201d45668ab109ca02049e78ac88113014c8d3843901160904044408b80a62b2c8c58ab080c3014c0058060810f014c005808700c3018477e4089800a002c987908d014647ac54b40878df2014c819407f8016108c543807080a741ec7978053270901c603f8bd480a701c4029868d0626021c04480010016020c1a8830104863fc4014874b0b5a002c98788bd0669022600080530d1a002c038808306a20c0400d8243000a1084045929712be12ac76280888117002c029808b0841022604481228117021c00080530d1a002c038808306a20c0412184231d0607742a9826d1eee15e2044c21b020603fc7de866c810f161c029c00b023e) (ReplayFast.packedGroup 5 0x6540e3809b003600846a98097011e068c02f800b025604a4077402f814a171412b402d80020142009c005000200b498d80310d1625142928fed146a00bc03a8b2100223cbc0a4801304a24a62016d31b273200c44a28fed0a4a140c3b78345005a0c1c9c78a6e805b1a2c0164031928a3fb498d85250a0600c436a838f072a00047088b1f146a2ba457b802f00ea191c0d84031928a3fb498d85250a064e6438e86eb00c63cbc016c02f00ea016c0a4805d078a10fc60a8037172201ba014c0010d962c7a00ec07b0003000400e861f0052006c2a14029803200a2000c0290032006c0028fbb008600b400d80051f762ee405e8031046a00240258055000100c600d800517723eec05e808c805b006c0b0802d0062012402982be8093058403380288063006c7dd8067177100b604380298036001487d401d805200747c8804e803b00a400e8005009a006c7dd8841222600bc24f84a100ae3122014d253000a007493c838f0006010c03280af0091007600e80050006010c024801b1f7632ec1c780ae803b140c00185250a36010c03a805b005e013c00e80631e9601741bf843f007a330a00ec02f00ea000c02d814900e6010c002872d063601b403482a301a60e541c78031005200b4377801c809f0014001804e80e7000c02180051f223eec1889110808f011c00283fb00e5011e9418079008e4a0c03c834d01ad01e66fa840518e501ce7088e0f0c8a1d7c5ea40719e1e00ba012c025008501be3b483a480bb01bc00980750012001400d8af7009f010c87d40138052004c5588077032a179a009c06f009e3fb402d8071175a01740bb8013107a1ea49299031005d004e0098bb500e22eb402e806f009e1a8c887846b00e607045d7814524a600ba039c06f009e08440398fb5005d01ce1088071175a01740098bb500de013c351814513262eba02ec06f009e251403a404f80f201bc039805b01ca004c038823b17662ed45db8759175a1a8c03e802f009e2ebc28e807f010a4e8484093fd00b902165db8371071a2bdc5b783c30dc244a493b407f80de03945d98013176a01c45d6862b0c5a2ea459e90d507ba1342027c7590d46051402784b91e8620d431f867480fb437c037407980de01cc02d801321be4452039c61f038e00a457b804307863b72009c0131732176c5d98af700de00140148a3b00b6010c069881519b9004e0148bb300262edc1658af680e3021403785bf00e101be0398bb080270d3c03a800300c6010c03c868b0d7e1be4002801b121a0c040098c5318ce31ec1e582aa80db3ee416184a52799018e34580050e4e018c2e891dc80c7001403680630006)) (q (ReplayFast.packedGroup 4 0x7c010800106260a0400f8013000a102c00e401f802637a200ac01718e5003600680138002001458f800b0d9500360008027002e09640098281000a0c141838181003e1f044348f0f005600540028e110b7a000492a85e5008a022c35f83ab0019004e0138305060e00140008f0f002500ae0158305060e00b2015c02b004e005c12c896f05420014182830704e61674017914d098601c2017c2fd007e048415686730de500ae0028027002e096418383050302000400f87c110d200ac787802d006a00bc6528f29012100be0028e11002e09641fd8dd90bca003c35f83ab148d00b67878017150e000400b8259194a2664007402b80020c1c18282810122005c023402786120c2c00c8026803b00745cb4029800209648694027800a37a412c8f070191008600b8041128d00763ba89531c01005e01580050051004e4a382591c2237c412d909e801f01ac0098060801b31dc0038c7a8017007400080270016000458f8f2f08ba003c00690df1476405458a8ef70229003e89880431a65002e0008088801300ec43e8c2a8007000403d800321be00b400081150b7e0202001c00d00022c7c0028e11000600bc0028e1102c206540e380011a16002418383171b9a005c6a9400982c2342c0498001163e008c02e8009001e0e9c40180051c22) (q (ReplayFast.packedGroup 3 0x16f4000801304d200441454003803a0064003800b000200340768025025e140c0a3800f002617941fd801500063d2c1a3833700ea01dc02c4003802a0a0c0008b1f00260174001808300462d5c51a83a30ffe1fa40008e110b02005c01c82610f8620443dd87dd001200346e28df1198a0bbc9ed803d02f2440200cc019001d00761898311001e006400580288033005c12c9380801f003c009c0051c220004009825907620a0412c8017002600cc5b987c31022007400f8019000e2a1c9074019801a0064076401d802e31cc00f800d003a03b4003828104b2005c009803316e61f0c40891bb1c1d007618980130502) (ReplayFast.packedGroup 1 0x1b1a9e00140008b1f001e005c12c801900060d241a7805d00ea43143ff87c71bf2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29616 : (runProg 6 (evenMask 217) (s29616,get4 s29616 0) p29616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h40 h44 h86 h88 h90 h92 h102 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u104 := (R u40 Z2030 40)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have good : Claims4 f s29616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z723,(R (R Z4993 u38 38) u102 102),Z723,Z723⟩,⟨Z1822,(R (R Z5801 u38 38) u102 102),Z1822,Z1822⟩,⟨(R u113 Z2745 113),(R (R Z7543 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z164,Z3860,Z164,Z164⟩,⟨Z970,(R (R Z5164 u38 38) u102 102),Z970,Z970⟩,⟨Z2121,Z6835,Z2121,Z2121⟩,Z2997⟩,⟨⟨(R u79 Z334 79),Z4240,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z5371 u86 86),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R Z2347 u111 111),(R (R Z7084 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3194⟩,⟨⟨(R u79 Z539 79),Z4668,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1515,Z5671,Z1515,Z1515⟩,⟨(R u49 Z2548 49),Z7305,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),Z5038,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5849,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7583 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z188,Z3883,Z188,Z188⟩,⟨(R Z1019 u88 88),Z5212,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2154,(R (R Z6869 u44 44) u108 108),Z2154,Z2154⟩,(R u63 Z3023 63)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4432,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1339 90),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2381,Z7143,Z2381,Z2381⟩,Z3215⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4759 u38 38) u102 102),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u31 31),Z5712,(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R (R Z1628 u24 24) u28 28) u31 31)⟩,⟨(R u49 Z2597 49),(R (R Z7391 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z792 79),Z5095,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1996,Z6735,Z1996,Z1996⟩,⟨(R u40 Z2862 40),(R (R Z7754 u44 44) u108 108),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u65 Z232 65),Z4054,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1085,(R Z5274 u120 120),Z1085,Z1085⟩,⟨(R Z2185 u108 108),(R (R Z6946 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3092 u44 44)⟩,⟨⟨(R u65 Z450 65),(R Z4544 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u92 Z1428 92),Z5466,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R Z7197 u44 44) u108 108),(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z4796 u86 86) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1733 u38 38),Z5748,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2658,Z7486,Z2658,Z2658⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z889 u26 26),Z5144,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u40 Z2048 40),(R (R Z6788 u44 44) u108 108),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u113 Z2947 113),(R (R Z7790 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z284,Z4164,Z284,Z284⟩,⟨Z1174,(R Z5342 u86 86),Z1174,Z1174⟩,⟨Z2295,Z7034,Z2295,Z2295⟩,(R u63 Z3128 63)⟩,⟨⟨(R u90 Z497 90),(R (R Z4606 u38 38) u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1481,(R (R Z5621 u38 38) u102 102),Z1481,Z1481⟩,⟨(R u113 Z2532 113),Z7253,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3269 63)⟩,⟨⟨Z704,(R (R Z4874 u38 38) u102 102),Z704,Z704⟩,⟨Z1788,Z5769,Z1788,Z1788⟩,⟨(R Z2696 u120 120),(R (R Z7521 u24 24) u88 88),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z731 15),(R (R Z5012 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1830 40),(R (R Z5807 u38 38) u102 102),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2762,(R (R Z7555 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z172,Z3866,Z172,Z172⟩,⟨Z986,Z5189,Z986,Z986⟩,⟨Z2131,Z6839,Z2131,Z2131⟩,Z3003⟩,⟨⟨(R u79 Z343 79),(R Z4274 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1320 90),(R Z5376 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2352,(R (R Z7091 u24 24) u88 88),Z2352,Z2352⟩,Z3198⟩,⟨⟨(R u79 Z550 79),Z4688,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1527 90),(R (R Z5678 u38 38) u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2568 113),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),Z5061,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1896 u38 38),Z6713,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2811 63),(R (R Z7692 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z192,Z3980,Z192,Z192⟩,⟨Z1048,Z5248,Z1048,Z1048⟩,⟨(R Z2159 u44 44),(R (R Z6875 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u1 Z408 1),Z4452,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 Z1369 92),(R (R Z5400 u86 86) u120 120),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2390,Z7151,Z2390,Z2390⟩,Z3220⟩,⟨⟨(R Z613 u108 108),Z4777,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u92 Z1644 92),(R (R Z5717 u38 38) u102 102),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u113 Z2621 113),(R (R Z7405 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5128,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6742,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u40 Z2876 40),(R (R Z7760 u44 44) u108 108),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4088 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1095,(R (R Z5279 u38 38) u102 102),Z1095,Z1095⟩,⟨Z2189,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z2189,Z2189⟩,(R (R Z3096 u28 28) u44 44)⟩,⟨⟨Z472,Z4564,Z472,Z472⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5481,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u49 Z2510 49),(R (R Z7206 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3248 127)⟩,⟨⟨Z676,(R (R Z4829 u38 38) u102 102),Z676,Z676⟩,⟨(R Z1737 u38 38),Z5752,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2667,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),Z2667,Z2667⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z917,Z5149,Z917,Z917⟩,⟨(R u40 (R Z2056 u38 38) 40),(R (R Z6795 u24 24) u88 88),(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨(R u113 Z2956 113),(R (R Z7833 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4180 u120 120),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R (R Z5354 u38 38) u86 86) u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2319 u47 47),(R (R Z7048 u44 44) u108 108),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u90 Z502 90),(R (R Z4616 u38 38) u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1495 u95 95),(R Z5647 u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2536 113),(R (R Z7260 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 Z3273 63)⟩,⟨⟨Z710,Z4910,Z710,Z710⟩,⟨Z1798,Z5773,Z1798,Z1798⟩,⟨Z2700,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),Z2700,Z2700⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z742 79),(R (R Z5021 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1847,(R (R Z5812 u38 38) u102 102),Z1847,Z1847⟩,⟨(R Z2776 u38 38),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z178,Z3875,Z178,Z178⟩,⟨Z999,(R Z5197 u86 86),Z999,Z999⟩,⟨Z2136,Z6844,Z2136,Z2136⟩,(R u90 Z3007 90)⟩,⟨⟨Z353,(R Z4296 u86 86),Z353,Z353⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5380 u86 86),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2360,(R (R Z7102 u44 44) u108 108),Z2360,Z2360⟩,Z3202⟩,⟨⟨(R u79 Z557 79),(R Z4710 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1536,Z5700,Z1536,Z1536⟩,⟨(R u113 Z2572 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),Z5072,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1918 u102 102),Z6722,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2829,(R (R Z7724 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z200 1),Z4018,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1071 u86 86),(R (R Z5259 u38 38) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2170,Z6881,Z2170,Z2170⟩,(R u127 Z3051 127)⟩,⟨⟨(R u1 Z426 1),Z4474,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u92 Z1376 92),(R Z5414 u86 86),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2397,(R (R Z7165 u44 44) u108 108),Z2397,Z2397⟩,Z3224⟩,⟨⟨(R u15 Z634 15),(R Z4787 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5721 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5134,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2029 u111 111),Z6747,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u49 Z2921 49),Z7766,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z258,Z4120,Z258,Z258⟩,⟨(R Z1102 u24 24),(R (R Z5284 u38 38) u102 102),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z6958 u24 24) u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u92 Z3106 92)⟩,⟨⟨(R Z484 u26 26),Z4584,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u92 Z1445 92),Z5493,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u49 Z2524 49),(R (R Z7211 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3254 127)⟩,⟨⟨Z690,(R (R Z4850 u38 38) u102 102),Z690,Z690⟩,⟨Z1758,(R (R Z5756 u38 38) u102 102),Z1758,Z1758⟩,⟨Z2682,(R (R Z7512 u24 24) u88 88),Z2682,Z2682⟩,Z3527⟩⟩,⟨⟨⟨Z139,Z3832,Z139,Z139⟩,⟨Z949,Z5156,Z949,Z949⟩,⟨Z2107,(R (R Z6800 u24 24) u88 88),Z2107,Z2107⟩,⟨Z2977,Z7839,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z308 15),Z4210,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1259 u26 26),(R (R Z5360 u86 86) u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2329,(R (R Z7054 u24 24) u88 88),Z2329,Z2329⟩,(R u127 Z3164 127)⟩,⟨⟨Z507,(R Z4638 u120 120),Z507,Z507⟩,⟨Z1500,Z5655,Z1500,Z1500⟩,⟨(R u113 Z2540 113),(R (R Z7283 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3294 127)⟩,⟨⟨Z715,(R (R Z4928 u38 38) u102 102),Z715,Z715⟩,⟨Z1812,(R (R (R Z5793 u38 38) u102 102) u120 120),Z1812,Z1812⟩,⟨(R u49 Z2719 49),(R (R Z7530 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z748 79),(R (R Z5025 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5816 u38 38) u102 102),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7563 u24 24) u88 88),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z184,Z3879,Z184,Z184⟩,⟨(R u92 Z1010 92),(R Z5204 u86 86),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2144,Z6850,Z2144,Z2144⟩,(R u90 Z3011 90)⟩,⟨⟨Z390,(R (R Z4334 u38 38) u102 102),Z390,Z390⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2375,Z7133,Z2375,Z2375⟩,Z3211⟩,⟨⟨(R Z587 u44 44),Z4732,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u90 Z1545 90),(R (R Z5708 u38 38) u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2576 113),Z7361,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z787 79),(R Z5081 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,Z6727,Z1977,Z1977⟩,⟨(R u127 Z2850 127),Z7735,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4038 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1081,(R (R Z5268 u38 38) u102 102),Z1081,Z1081⟩,⟨Z2181,(R (R Z6903 u24 24) u88 88),Z2181,Z2181⟩,(R u127 Z3062 127)⟩,⟨⟨(R u65 Z441 65),Z4500,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5444,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2454,Z7172,Z2454,Z2454⟩,Z3228⟩,⟨⟨(R u79 Z648 79),(R Z4792 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5735 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z7463 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z864,Z5138,Z864,Z864⟩,⟨(R u40 Z2038 40),(R (R Z6765 u24 24) u88 88),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u49 Z2932 49),Z7783,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z271 u38 38),Z4152,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5295 u120 120),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7023,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u92 Z3115 92)⟩,⟨⟨(R u90 Z491 90),(R (R Z4596 u38 38) u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1465,(R (R Z5608 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2528 113),Z7246,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3265 63)⟩,⟨⟨Z695,(R (R Z4869 u38 38) u102 102),Z695,Z695⟩,⟨Z1762,(R (R Z5760 u38 38) u102 102),Z1762,Z1762⟩,⟨Z2689,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),Z2689,Z2689⟩,Z3538⟩⟩,⟨⟨⟨Z159,Z3848,Z159,Z159⟩,⟨Z965,(R (R Z5160 u38 38) u102 102),Z965,Z965⟩,⟨Z2112,(R (R Z6804 u24 24) u88 88),Z2112,Z2112⟩,⟨(R Z2990 u26 26),(R (R Z7846 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z318 15),Z4228,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1265 90),(R Z5365 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2342 u111 111),(R (R Z7068 u24 24) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3177⟩,⟨⟨(R u15 Z524 15),Z4652,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1508,(R (R Z5663 u38 38) u102 102),Z1508,Z1508⟩,⟨(R u49 Z2544 49),Z7290,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R Z3316 u120 120)⟩,⟨⟨Z719,(R (R Z4949 u86 86) u120 120),Z719,Z719⟩,⟨Z1817,(R (R Z5797 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2733 113),(R (R Z7536 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z726 15),(R (R Z5003 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z1824 40),(R (R Z5802 u38 38) u102 102),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2750,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z2750,Z2750⟩⟩,⟨⟨Z165,Z3861,Z165,Z165⟩,⟨Z973,(R Z5169 u120 120),Z973,Z973⟩,⟨Z2122,Z6836,Z2122,Z2122⟩,(R u90 Z2998 90)⟩,⟨⟨(R u79 Z335 79),(R Z4242 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z5372 u86 86),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2348,(R (R Z7085 u24 24) u88 88),Z2348,Z2348⟩,Z3195⟩,⟨⟨(R u79 Z543 79),Z4672,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1516,(R (R Z5673 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u49 Z2549 49),(R (R Z7307 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z760 15),Z5041,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5850 u120 120),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z7592 u44 44) u108 108),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z189,Z3885,Z189,Z189⟩,⟨Z1023,Z5215,Z1023,Z1023⟩,⟨Z2155,Z6870,Z2155,Z2155⟩,(R u63 Z3024 63)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4436 u38 38) u102 102),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1341,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1341,Z1341⟩,⟨Z2384,Z7146,Z2384,Z2384⟩,Z3217⟩,⟨⟨(R u92 Z599 92),(R Z4768 u86 86),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R (R Z1629 u28 28) u31 31),Z5713,(R (R Z1629 u28 28) u31 31),(R (R Z1629 u28 28) u31 31)⟩,⟨(R u49 Z2598 49),(R (R Z7400 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z793 79),(R (R Z5118 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2003 u47 47),Z6737,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u40 Z2865 40),Z7755,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u65 Z233 65),Z4076,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1086,Z5276,Z1086,Z1086⟩,⟨(R Z2186 u108 108),(R (R Z6948 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3093 u28 28)⟩,⟨⟨(R u65 Z452 65),(R (R Z4554 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 Z1429 92),(R (R Z5474 u38 38) u102 102),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R Z7202 u24 24) u88 88),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z660 79),(R Z4797 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1734 u38 38),Z5749,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2664,(R (R Z7490 u24 24) u88 88),Z2664,Z2664⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z904 90),(R Z5145 u120 120),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u40 Z2049 40),Z6789,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2952 113),(R (R Z7803 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4168,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R (R Z5343 u38 38) u86 86) u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2300,(R (R Z7039 u24 24) u88 88),Z2300,Z2300⟩,(R u63 Z3140 63)⟩,⟨⟨Z498,(R (R Z4608 u38 38) u102 102),Z498,Z498⟩,⟨Z1482,(R (R (R Z5622 u38 38) u102 102) u120 120),Z1482,Z1482⟩,⟨(R u113 Z2533 113),Z7254,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3270 63)⟩,⟨⟨Z705,Z4885,Z705,Z705⟩,⟨Z1789,Z5770,Z1789,Z1789⟩,⟨Z2697,(R (R Z7522 u24 24) u88 88),Z2697,Z2697⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z732 15),Z5013,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1831 40),(R (R (R Z5808 u38 38) u102 102) u120 120),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2766,(R (R Z7556 u24 24) u88 88),Z2766,Z2766⟩⟩,⟨⟨Z173,Z3868,Z173,Z173⟩,⟨(R (R Z995 u24 24) u28 28),(R Z5190 u120 120),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2133,Z6840,Z2133,Z2133⟩,(R u90 Z3004 90)⟩,⟨⟨(R u79 Z344 79),(R Z4276 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1321 90),(R Z5377 u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2354,(R (R Z7092 u24 24) u88 88),Z2354,Z2354⟩,Z3199⟩,⟨⟨(R u79 Z551 79),Z4692,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1530,(R (R Z5679 u38 38) u102 102),Z1530,Z1530⟩,⟨(R u113 Z2569 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3701,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z764 15),Z5062,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,(R (R Z6717 u24 24) u88 88),Z1911,Z1911⟩,⟨(R u63 Z2814 63),Z7695,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z193,(R Z3988 u86 86),Z193,Z193⟩,⟨Z1063,(R (R Z5249 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2167,(R (R Z6876 u44 44) u108 108),Z2167,Z2167⟩,(R u127 Z3045 127)⟩,⟨⟨(R u1 Z411 1),Z4456,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 Z1370 92),(R Z5402 u86 86),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2393,(R (R Z7158 u44 44) u108 108),Z2393,Z2393⟩,Z3221⟩,⟨⟨Z618,Z4780,Z618,Z618⟩,⟨(R (R Z1656 u88 88) u95 95),(R (R Z5718 u38 38) u102 102),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u113 Z2622 113),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5129 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z6743 u44 44) u108 108),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2881 u24 24),(R (R Z7761 u44 44) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z244,Z4096,Z244,Z244⟩,⟨Z1096,(R (R Z5281 u38 38) u102 102),Z1096,Z1096⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z6955 u24 24) u88 88),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R (R Z3097 u28 28) u44 44)⟩,⟨⟨(R Z480 u26 26),Z4574,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5490,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u49 Z2511 49),(R (R Z7207 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3249 127)⟩,⟨⟨Z683,Z4839,Z683,Z683⟩,⟨Z1752,(R (R Z5753 u38 38) u102 102),Z1752,Z1752⟩,⟨Z2670,(R (R Z7497 u24 24) u88 88),Z2670,Z2670⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z922,Z5150,Z922,Z922⟩,⟨Z2083,(R (R Z6796 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R (R Z7834 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4184,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1181 u95 95),(R Z5355 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2326,Z7049,Z2326,Z2326⟩,(R u127 Z3154 127)⟩,⟨⟨Z503,(R (R Z4620 u38 38) u102 102),Z503,Z503⟩,⟨(R Z1496 u95 95),(R Z5650 u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2537 113),(R (R Z7267 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3274 63)⟩,⟨⟨Z711,(R (R Z4912 u38 38) u102 102),Z711,Z711⟩,⟨Z1799,Z5784,Z1799,Z1799⟩,⟨(R u49 Z2701 49),(R (R Z7527 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z743 79),(R (R Z5022 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1848,(R (R Z5813 u38 38) u102 102),Z1848,Z1848⟩,⟨(R Z2777 u38 38),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z179,Z3876,Z179,Z179⟩,⟨(R u92 Z1004 92),(R Z5198 u86 86),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2141,Z6845,Z2141,Z2141⟩,Z3008⟩,⟨⟨(R u40 Z366 40),(R (R Z4304 u86 86) u120 120),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5381 u86 86),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2361,(R (R Z7123 u44 44) u108 108),Z2361,Z2361⟩,Z3203⟩,⟨⟨Z562,(R Z4712 u120 120),Z562,Z562⟩,⟨(R u90 Z1538 90),(R Z5702 u120 120),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2573 113),Z7352,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z768 15),(R Z5078 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1919 u102 102),Z6723,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),(R (R Z7725 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4020,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1072 u86 86),Z5261,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2171,Z6883,Z2171,Z2171⟩,(R u127 Z3056 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z4480 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1377 92),(R (R Z5415 u86 86) u120 120),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R Z2398 u102 102),Z7167,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3225⟩,⟨⟨(R u79 Z645 79),(R Z4788 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5722 u38 38) u102 102) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5135 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z2035 40),(R (R Z6750 u24 24) u88 88),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u49 Z2927 49),Z7767,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z261,Z4122,Z261,Z261⟩,⟨Z1129,Z5288,Z1129,Z1129⟩,⟨Z2229,(R (R Z6996 u44 44) u108 108),Z2229,Z2229⟩,Z3108⟩,⟨⟨(R Z485 u26 26),Z4588,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1447,Z5588,Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R (R Z7212 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3257 127)⟩,⟨⟨Z691,(R (R Z4859 u38 38) u102 102),Z691,Z691⟩,⟨(R Z1759 u102 102),(R (R Z5757 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2683,(R (R Z7513 u24 24) u88 88),Z2683,Z2683⟩,Z3528⟩⟩,⟨⟨⟨Z141,Z3842,Z141,Z141⟩,⟨Z950,(R (R Z5157 u38 38) u102 102),Z950,Z950⟩,⟨Z2108,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z2108,Z2108⟩,⟨(R Z2987 u26 26),(R (R Z7843 u44 44) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),Z4216,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1260 u26 26),(R Z5362 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2331,Z7058,Z2331,Z2331⟩,(R u127 Z3165 127)⟩,⟨⟨Z512,Z4648,Z512,Z512⟩,⟨Z1502,Z5659,Z1502,Z1502⟩,⟨Z2541,(R (R Z7284 u44 44) u108 108),Z2541,Z2541⟩,(R u127 Z3296 127)⟩,⟨⟨Z716,(R Z4942 u86 86),Z716,Z716⟩,⟨Z1813,(R (R Z5794 u38 38) u102 102),Z1813,Z1813⟩,⟨(R u113 Z2727 113),(R (R Z7533 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z751 79),(R (R (R Z5026 u38 38) u102 102) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5819,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z7564 u24 24) u88 88),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z185,Z3880,Z185,Z185⟩,⟨(R u92 Z1011 92),(R (R Z5205 u86 86) u120 120),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2145,(R (R Z6851 u44 44) u108 108),Z2145,Z2145⟩,Z3012⟩,⟨⟨(R Z400 u88 88),(R (R Z4336 u38 38) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1331 90),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2377,Z7134,Z2377,Z2377⟩,Z3212⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4735 u86 86),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1550 u86 86),Z5709,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2577 113),(R (R Z7365 u44 44) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z788 79),(R Z5084 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 Z1978 40),Z6729,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2852 127),(R (R Z7736 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4040 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1082,Z5269,Z1082,Z1082⟩,⟨Z2182,(R (R Z6912 u44 44) u108 108),Z2182,Z2182⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z4520 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z5447,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u40 Z2468 40),(R (R Z7174 u24 24) u88 88),(R u40 Z2468 40),(R u40 Z2468 40)⟩,Z3229⟩,⟨⟨(R u79 Z656 79),(R Z4793 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5736,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R (R Z7480 u44 44) u108 108),Z2645,Z2645⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3795,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z886 u26 26),(R (R Z5139 u38 38) u102 102),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u40 Z2039 40),(R (R Z6779 u24 24) u88 88),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2940 113),Z7784,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4154 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1167,Z5296,Z1167,Z1167⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7028 u44 44) u108 108),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R Z3118 u108 108)⟩,⟨⟨Z492,(R (R Z4598 u38 38) u102 102),Z492,Z492⟩,⟨(R Z1470 u31 31),Z5610,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2529 113),Z7247,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3266 63)⟩,⟨⟨Z696,(R (R Z4871 u38 38) u102 102),Z696,Z696⟩,⟨(R Z1763 u102 102),Z5762,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2693,(R (R Z7518 u24 24) u88 88),Z2693,Z2693⟩,Z3543⟩⟩,⟨⟨⟨Z160,Z3849,Z160,Z160⟩,⟨Z966,(R (R Z5161 u38 38) u102 102),Z966,Z966⟩,⟨Z2113,(R (R Z6805 u24 24) u88 88),Z2113,Z2113⟩,⟨(R Z2991 u26 26),(R (R Z7847 u44 44) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4230,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1267 90),(R Z5366 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2343 u111 111),(R (R Z7077 u44 44) u108 108),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3182⟩,⟨⟨(R u15 Z525 15),Z4656,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1509,Z5665,Z1509,Z1509⟩,⟨(R u49 Z2545 49),Z7291,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3317⟩,⟨⟨Z720,(R (R Z4957 u38 38) u102 102),Z720,Z720⟩,⟨Z1818,(R (R Z5798 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u113 Z2739 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z727 15),Z5008,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z1825 40),(R (R (R Z5804 u38 38) u102 102) u120 120),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2753,(R (R Z7553 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z166,Z3863,Z166,Z166⟩,⟨Z974,Z5177,Z974,Z974⟩,⟨Z2128,Z6837,Z2128,Z2128⟩,(R u90 Z3001 90)⟩,⟨⟨(R u79 Z340 79),Z4250,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R (R Z5373 u38 38) u86 86) u102 102),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2349,(R (R Z7087 u24 24) u88 88),Z2349,Z2349⟩,Z3196⟩,⟨⟨(R u79 Z544 79),Z4676,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1520,(R (R Z5676 u38 38) u102 102),Z1520,Z1520⟩,⟨(R u49 Z2550 49),(R (R Z7309 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z761 15),(R Z5051 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,(R Z5860 u120 120),Z1871,Z1871⟩,⟨Z2806,(R (R Z7618 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z190,Z3886,Z190,Z190⟩,⟨Z1025,(R Z5219 u120 120),Z1025,Z1025⟩,⟨Z2156,Z6873,Z2156,Z2156⟩,(R u63 Z3025 63)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4442,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5390 u86 86),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2386,(R (R Z7147 u44 44) u108 108),Z2386,Z2386⟩,Z3218⟩,⟨⟨(R u92 Z605 92),Z4774,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R Z1630 u24 24) u31 31),Z5715,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u49 Z2607 49),(R (R Z7401 u24 24) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z794 79),Z5123,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2015,Z6738,Z2015,Z2015⟩,⟨(R u40 Z2871 40),Z7756,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z237 65),Z4084,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1093,(R (R Z5277 u38 38) u102 102),Z1093,Z1093⟩,⟨Z2187,(R (R Z6949 u24 24) u88 88),Z2187,Z2187⟩,(R (R Z3094 u28 28) u44 44)⟩,⟨⟨Z455,(R (R Z4556 u38 38) u102 102),Z455,Z455⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z5477 u38 38) u102 102),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R (R Z2504 u104 104) u111 111),(R (R Z7204 u24 24) u88 88),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,(R u63 Z3241 63)⟩,⟨⟨Z669,(R Z4798 u86 86),Z669,Z669⟩,⟨(R Z1735 u38 38),(R Z5750 u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2665,(R (R Z7491 u24 24) u88 88),Z2665,Z2665⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z905 90),Z5147,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u40 Z2050 40),Z6791,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2953 113),(R (R Z7810 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4172,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5352 u86 86),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2301,Z7043,Z2301,Z2301⟩,(R u127 Z3151 127)⟩,⟨⟨(R u90 Z499 90),(R (R (R Z4610 u38 38) u102 102) u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1492,Z5634,Z1492,Z1492⟩,⟨(R u113 Z2534 113),Z7255,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3271 63)⟩,⟨⟨Z706,Z4899,Z706,Z706⟩,⟨Z1796,(R Z5771 u120 120),Z1796,Z1796⟩,⟨(R Z2698 u120 120),(R (R Z7523 u24 24) u88 88),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z735 15),Z5014,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1834,(R (R Z5810 u38 38) u102 102),Z1834,Z1834⟩,⟨Z2768,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z174,Z3873,Z174,Z174⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5191 u120 120),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2134,Z6842,Z2134,Z2134⟩,Z3005⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1324 90),(R Z5378 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2355,(R (R Z7093 u24 24) u88 88),Z2355,Z2355⟩,Z3200⟩,⟨⟨(R u79 Z555 79),Z4696,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1532 90),Z5692,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2570 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3359⟩⟩,⟨⟨⟨Z35,Z3703,Z35,Z35⟩,⟨(R u15 Z765 15),Z5063,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1912,Z6720,Z1912,Z1912⟩,⟨(R u63 Z2815 63),(R (R Z7718 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,Z4008,Z194,Z194⟩,⟨Z1064,Z5257,Z1064,Z1064⟩,⟨Z2168,(R (R Z6877 u44 44) u108 108),Z2168,Z2168⟩,(R u127 Z3049 127)⟩,⟨⟨(R u1 Z414 1),Z4464,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1371 92),(R (R Z5405 u86 86) u120 120),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R Z2395 u102 102),(R (R Z7163 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3222⟩,⟨⟨(R u15 Z621 15),(R Z4781 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,(R (R Z5719 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2623 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5130,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6744,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2912,(R (R Z7762 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z247,Z4104,Z247,Z247⟩,⟨(R Z1097 u24 24),(R (R (R Z5282 u38 38) u102 102) u120 120),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z6956 u24 24) u88 88),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3099⟩,⟨⟨(R Z482 u26 26),Z4576,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z5491 u120 120),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u49 Z2515 49),(R (R Z7209 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3250 127)⟩,⟨⟨Z688,(R (R Z4840 u38 38) u102 102),Z688,Z688⟩,⟨Z1753,(R (R Z5754 u38 38) u102 102),Z1753,Z1753⟩,⟨Z2671,(R (R Z7498 u24 24) u88 88),Z2671,Z2671⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z937,Z5153,Z937,Z937⟩,⟨Z2084,(R (R Z6797 u24 24) u88 88),Z2084,Z2084⟩,⟨Z2961,(R (R Z7835 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4192 u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1235,(R Z5356 u86 86),Z1235,Z1235⟩,⟨Z2327,Z7051,Z2327,Z2327⟩,(R u127 Z3162 127)⟩,⟨⟨(R u90 Z504 90),Z4634,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1497 u95 95),Z5653,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2538 113),(R (R Z7278 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3291 127)⟩,⟨⟨Z712,Z4917,Z712,Z712⟩,⟨Z1808,(R (R Z5789 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u49 Z2706 49),(R (R Z7528 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z744 79),(R (R Z5023 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1854,(R (R (R Z5814 u38 38) u102 102) u120 120),Z1854,Z1854⟩,⟨(R Z2778 u38 38),(R (R Z7561 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z180,Z3877,Z180,Z180⟩,⟨(R u92 Z1005 92),(R (R (R Z5199 u38 38) u86 86) u102 102),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2142,Z6846,Z2142,Z2142⟩,(R u90 Z3009 90)⟩,⟨⟨(R Z374 u24 24),(R Z4308 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2364,Z7124,Z2364,Z2364⟩,Z3208⟩,⟨⟨Z565,Z4716,Z565,Z565⟩,⟨(R u90 Z1539 90),Z5703,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2574 113),Z7356,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z785 79),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1920 u102 102),Z6725,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),(R (R Z7726 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4034,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1074 u86 86),(R Z5265 u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2179,(R (R Z6887 u24 24) u88 88),Z2179,Z2179⟩,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z437 65),Z4484,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1393 u95 95),(R (R Z5416 u86 86) u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2399 u102 102),Z7169,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3226⟩,⟨⟨(R u79 Z646 79),(R Z4789 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5723 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z7448 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3460⟩⟩,⟨⟨⟨Z87,Z3771,Z87,Z87⟩,⟨(R u113 (R u65 Z856 65) 113),Z5136,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2036 40),Z6754,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u49 Z2929 49),Z7768,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z269 u38 38),Z4140,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1148,(R Z5289 u120 120),Z1148,Z1148⟩,⟨Z2230,Z6999,Z2230,Z2230⟩,(R u92 Z3110 92)⟩,⟨⟨Z486,(R (R Z4592 u38 38) u102 102),Z486,Z486⟩,⟨Z1452,Z5598,Z1452,Z1452⟩,⟨(R u113 Z2526 113),(R (R Z7213 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨Z692,Z4861,Z692,Z692⟩,⟨(R Z1760 u102 102),(R (R (R Z5758 u38 38) u102 102) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2687,(R (R Z7514 u24 24) u88 88),Z2687,Z2687⟩,Z3531⟩⟩,⟨⟨⟨Z150,Z3845,Z150,Z150⟩,⟨Z960,(R (R Z5158 u38 38) u102 102),Z960,Z960⟩,⟨Z2109,(R (R Z6802 u24 24) u88 88),Z2109,Z2109⟩,⟨(R Z2988 u26 26),(R (R Z7844 u44 44) u108 108),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4218 u38 38) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1262 90),(R Z5363 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2338,Z7062,Z2338,Z2338⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z518 15),Z4649,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,(R Z5660 u120 120),Z1503,Z1503⟩,⟨(R u49 Z2542 49),(R (R Z7285 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3297 127)⟩,⟨⟨Z717,(R (R (R Z4943 u38 38) u86 86) u102 102),Z717,Z717⟩,⟨Z1814,(R (R Z5795 u38 38) u102 102),Z1814,Z1814⟩,⟨(R u113 Z2731 113),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5027 u38 38) u102 102),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1867 u104 104),Z5839,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z7565 u24 24) u88 88),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z186,Z3881,Z186,Z186⟩,⟨Z1012,(R Z5206 u86 86),Z1012,Z1012⟩,⟨Z2146,Z6853,Z2146,Z2146⟩,Z3018⟩,⟨⟨(R Z401 u104 104),Z4356,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1332 90),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2378,Z7139,Z2378,Z2378⟩,Z3213⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4742 u38 38) u102 102),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1606,Z5710,Z1606,Z1606⟩,⟨Z2593,Z7387,Z2593,Z2593⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z789 79),(R (R Z5085 u86 86) u120 120),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u40 Z1980 40),Z6731,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R Z2855 u120 120),(R (R Z7743 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4048,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1083,Z5270,Z1083,Z1083⟩,⟨(R Z2183 u108 108),(R (R Z6918 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3068⟩,⟨⟨(R u65 Z447 65),Z4524,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z5455 u38 38) u102 102),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R (R Z2477 u44 44) u47 47),(R (R Z7183 u44 44) u108 108),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z657 79),(R Z4794 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5737,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R (R Z7481 u44 44) u108 108),Z2647,Z2647⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z887,Z5140,Z887,Z887⟩,⟨(R u40 Z2040 40),Z6782,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2943 113),(R (R Z7788 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4156 u38 38) u102 102),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1168,(R Z5307 u120 120),Z1168,Z1168⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7029 u44 44) u108 108),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3124⟩,⟨⟨(R u90 Z495 90),(R (R Z4600 u38 38) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1471 u31 31),Z5613,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2530 113),Z7251,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3267 63)⟩,⟨⟨Z697,(R (R Z4872 u38 38) u102 102),Z697,Z697⟩,⟨Z1765,Z5766,Z1765,Z1765⟩,⟨(R Z2694 u120 120),(R (R Z7519 u24 24) u88 88),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3553⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,⟨Z967,(R (R (R Z5162 u38 38) u102 102) u120 120),Z967,Z967⟩,⟨Z2115,Z6829,Z2115,Z2115⟩,⟨Z2992,Z7852,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z328 79),Z4234,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1268 90),(R Z5369 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2344 u111 111),Z7078,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3188⟩,⟨⟨(R u15 Z530 15),Z4658,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1510,Z5668,Z1510,Z1510⟩,⟨(R u49 Z2546 49),Z7292,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3318⟩,⟨⟨Z721,(R (R Z4982 u38 38) u102 102),Z721,Z721⟩,⟨(R u40 Z1819 40),(R (R (R Z5799 u38 38) u102 102) u120 120),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2743 113),(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z728 15),(R Z5009 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1828,(R (R Z5806 u38 38) u102 102),Z1828,Z1828⟩,⟨Z2757,(R (R Z7554 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z167,Z3864,Z167,Z167⟩,⟨Z980,(R Z5187 u120 120),Z980,Z980⟩,⟨Z2130,Z6838,Z2130,Z2130⟩,Z3002⟩,⟨⟨(R u79 Z341 79),(R Z4268 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z5375 u86 86),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2351,(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),Z2351,Z2351⟩,Z3197⟩,⟨⟨(R u79 Z545 79),Z4680,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1525 u26 26),(R (R (R Z5677 u38 38) u102 102) u120 120),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2551 49),(R (R Z7310 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3694,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z762 15),(R Z5057 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),(R Z5869 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2808 63),(R (R Z7623 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z191,(R (R Z3938 u38 38) u102 102),Z191,Z191⟩,⟨Z1046,Z5247,Z1046,Z1046⟩,⟨(R Z2157 u44 44),(R (R Z6874 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u63 Z3036 63)⟩,⟨⟨Z406,Z4444,Z406,Z406⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5399 u86 86),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2387,Z7150,Z2387,Z2387⟩,Z3219⟩,⟨⟨(R u92 Z608 92),(R (R Z4775 u38 38) u102 102),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),Z5716,(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,⟨(R u49 Z2610 49),(R (R Z7402 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z810,Z5127,Z810,Z810⟩,⟨Z2016,Z6740,Z2016,Z2016⟩,⟨(R u40 Z2873 40),(R (R Z7759 u44 44) u108 108),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4086 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1094,(R (R Z5278 u38 38) u102 102),Z1094,Z1094⟩,⟨(R Z2188 u108 108),(R (R Z6950 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R Z3095 u28 28) u44 44)⟩,⟨⟨Z459,Z4560,Z459,Z459⟩,⟨(R u92 (R u90 Z1432 90) 92),(R (R (R Z5478 u38 38) u102 102) u120 120),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R Z7205 u24 24) u88 88),(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z671,(R (R Z4804 u38 38) u102 102),Z671,Z671⟩,⟨Z1736,(R Z5751 u120 120),Z1736,Z1736⟩,⟨Z2666,(R (R Z7495 u24 24) u88 88),Z2666,Z2666⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z913 u86 86),(R (R Z5148 u38 38) u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u40 (R Z2053 u38 38) 40),(R (R Z6793 u24 24) u88 88),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u113 Z2955 113),(R (R Z7811 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4176,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5353 u86 86),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2318 u47 47),Z7047,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u90 Z501 90),(R (R (R Z4612 u38 38) u102 102) u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1494 u95 95),(R Z5640 u120 120),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2535 113),Z7256,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3272 63)⟩,⟨⟨Z708,Z4900,Z708,Z708⟩,⟨Z1797,Z5772,Z1797,Z1797⟩,⟨(R Z2699 u120 120),(R (R Z7525 u24 24) u88 88),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z5017,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R u40 Z1837 40),(R (R (R Z5811 u38 38) u102 102) u120 120),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2774 u38 38),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z176,Z3874,Z176,Z176⟩,⟨(R u92 Z998 92),(R Z5196 u86 86),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2135,(R (R Z6843 u44 44) u108 108),Z2135,Z2135⟩,(R u90 Z3006 90)⟩,⟨⟨Z349,(R (R (R Z4280 u38 38) u86 86) u102 102),Z349,Z349⟩,⟨(R u92 (R u90 Z1325 90) 92),(R (R Z5379 u86 86) u120 120),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2358,(R (R Z7094 u24 24) u88 88),Z2358,Z2358⟩,Z3201⟩,⟨⟨(R u79 Z556 79),Z4704,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1533 90),Z5694,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2571 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3704,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),(R (R Z5064 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1913,Z6721,Z1913,Z1913⟩,⟨(R u63 Z2826 63),Z7719,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4016 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1070 u86 86),Z5258,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2169,Z6880,Z2169,Z2169⟩,(R u127 Z3050 127)⟩,⟨⟨(R u1 Z415 1),Z4468,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 Z1375 92),(R (R Z5412 u86 86) u120 120),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2396 u102 102),(R (R Z7164 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3223⟩,⟨⟨(R u15 Z622 15),(R Z4786 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5720 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5131,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6746,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u49 Z2920 49),Z7765,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z249,Z4108,Z249,Z249⟩,⟨(R Z1100 u24 24),(R (R Z5283 u38 38) u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6957 u24 24) u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u92 Z3101 92)⟩,⟨⟨(R Z483 u26 26),(R Z4580 u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5492,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u49 Z2518 49),(R (R (R (R Z7210 u24 24) u44 44) u88 88) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3253 127)⟩,⟨⟨Z689,Z4845,Z689,Z689⟩,⟨Z1754,(R (R Z5755 u38 38) u102 102),Z1754,Z1754⟩,⟨Z2681,(R (R Z7499 u24 24) u88 88),Z2681,Z2681⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z948,(R Z5154 u120 120),Z948,Z948⟩,⟨Z2096,(R (R Z6798 u24 24) u88 88),Z2096,Z2096⟩,⟨Z2965,(R (R Z7836 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z300,Z4208,Z300,Z300⟩,⟨(R Z1257 u26 26),(R Z5359 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2328,Z7052,Z2328,Z2328⟩,(R u127 Z3163 127)⟩,⟨⟨(R u90 Z505 90),Z4636,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1499 u95 95),(R (R Z5654 u38 38) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2539 113),Z7279,(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R u127 Z3293 127)⟩,⟨⟨Z714,(R Z4921 u86 86),Z714,Z714⟩,⟨Z1809,(R (R Z5792 u38 38) u102 102),Z1809,Z1809⟩,⟨(R u49 Z2707 49),(R (R Z7529 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z747 79),(R (R Z5024 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1860,(R (R (R Z5815 u38 38) u102 102) u120 120),Z1860,Z1860⟩,⟨(R Z2779 u38 38),(R (R Z7562 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z182,Z3878,Z182,Z182⟩,⟨Z1006,(R Z5200 u86 86),Z1006,Z1006⟩,⟨Z2143,Z6847,Z2143,Z2143⟩,(R u90 Z3010 90)⟩,⟨⟨Z380,Z4324,Z380,Z380⟩,⟨(R u92 (R u90 Z1329 90) 92),(R (R (R Z5383 u38 38) u86 86) u102 102),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2367,(R (R Z7132 u44 44) u108 108),Z2367,Z2367⟩,Z3209⟩,⟨⟨(R Z586 u28 28),(R Z4724 u120 120),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1542,(R Z5706 u120 120),Z1542,Z1542⟩,⟨(R u113 Z2575 113),(R (R Z7357 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),(R Z5080 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1922 u102 102),(R (R Z6726 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),Z7728,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4036,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1075,Z5267,Z1075,Z1075⟩,⟨Z2180,(R (R Z6896 u44 44) u108 108),Z2180,Z2180⟩,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z440 65),Z4496,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5436,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R Z2400 u102 102),Z7171,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3227⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5724 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z7459,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5137,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2037 40),(R (R Z6759 u44 44) u108 108),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u49 Z2930 49),(R (R Z7782 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z270 u38 38),Z4144,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5294,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7022 u44 44) u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u92 Z3112 92)⟩,⟨⟨(R u90 Z488 90),(R (R Z4594 u38 38) u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1464,(R (R Z5599 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2527 113),(R (R Z7214 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3264⟩,⟨⟨Z694,(R (R Z4868 u38 38) u102 102),Z694,Z694⟩,⟨(R Z1761 u102 102),(R (R Z5759 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2688,(R (R Z7516 u24 24) u88 88),Z2688,Z2688⟩,Z3536⟩⟩,⟨⟨⟨Z158,Z3847,Z158,Z158⟩,⟨Z964,(R (R Z5159 u38 38) u102 102),Z964,Z964⟩,⟨Z2110,(R (R Z6803 u24 24) u88 88),Z2110,Z2110⟩,⟨(R Z2989 u26 26),(R (R Z7845 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z317 15),Z4226,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1264 90),(R (R (R Z5364 u38 38) u86 86) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2339,Z7067,Z2339,Z2339⟩,Z3175⟩,⟨⟨(R u15 Z519 15),Z4651,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1504,Z5662,Z1504,Z1504⟩,⟨(R u49 Z2543 49),(R (R Z7286 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3300 127)⟩,⟨⟨Z718,(R Z4948 u86 86),Z718,Z718⟩,⟨Z1815,(R (R Z5796 u38 38) u102 102),Z1815,Z1815⟩,⟨(R u113 Z2732 113),(R (R Z7535 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z758,(R (R Z5028 u38 38) u102 102),Z758,Z758⟩,⟨(R Z1868 u108 108),Z5848,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R Z7566 u24 24) u88 88),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z187,Z3882,Z187,Z187⟩,⟨(R u92 Z1016 92),(R Z5207 u86 86),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2153,Z6861,Z2153,Z2153⟩,(R u63 Z3019 63)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4424,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1333 90),(R (R (R (R Z5387 u38 38) u86 86) u102 102) u120 120),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2380,(R (R Z7140 u44 44) u108 108),Z2380,Z2380⟩,Z3214⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4757,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u31 31),Z5711,(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R (R Z1627 u24 24) u28 28) u31 31)⟩,⟨(R u49 Z2595 49),(R (R Z7388 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z791 79),(R (R Z5093 u38 38) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u40 Z1983 40),(R (R Z6734 u24 24) u88 88),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2860,Z7746,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z227 65),Z4052,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1084,Z5273,Z1084,Z1084⟩,⟨(R Z2184 u108 108),(R (R Z6932 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3071⟩,⟨⟨(R u65 Z449 65),Z4526,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1425 92),(R (R Z5464 u38 38) u102 102),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R Z7188 u24 24) u88 88),(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R (R Z2501 u104 104) u108 108) u111 111)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z658 79),(R Z4795 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,(R Z5747 u120 120),Z1712,Z1712⟩,⟨Z2656,(R (R Z7482 u44 44) u108 108),Z2656,Z2656⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z888 u26 26),Z5141,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u40 Z2047 40),Z6783,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u113 Z2946 113),(R (R Z7789 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z275,Z4160,Z275,Z275⟩,⟨Z1171,(R (R (R Z5318 u38 38) u86 86) u102 102),Z1171,Z1171⟩,⟨(R Z2241 u111 111),(R (R Z7030 u44 44) u108 108),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u63 Z3127 63)⟩,⟨⟨Z496,(R (R Z4604 u38 38) u102 102),Z496,Z496⟩,⟨Z1478,(R (R Z5618 u38 38) u102 102),Z1478,Z1478⟩,⟨(R u113 Z2531 113),(R (R Z7252 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3268 63)⟩,⟨⟨Z702,(R (R (R Z4873 u38 38) u102 102) u120 120),Z702,Z702⟩,⟨Z1770,Z5767,Z1770,Z1770⟩,⟨(R Z2695 u120 120),(R (R Z7520 u24 24) u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3557⟩⟩,⟨⟨⟨Z163,Z3858,Z163,Z163⟩,⟨Z969,(R (R Z5163 u38 38) u102 102),Z969,Z969⟩,⟨Z2116,(R (R Z6834 u44 44) u108 108),Z2116,Z2116⟩,(R u90 Z2995 90)⟩,⟨⟨(R u79 Z331 79),Z4238,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,(R (R Z5370 u86 86) u120 120),Z1287,Z1287⟩,⟨(R Z2345 u111 111),(R (R Z7082 u24 24) u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3190⟩,⟨⟨(R u15 Z531 15),Z4660,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1514,(R Z5669 u120 120),Z1514,Z1514⟩,⟨(R u49 Z2547 49),(R (R Z7293 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3320⟩,⟨⟨Z722,Z4992,Z722,Z722⟩,⟨Z1821,(R (R Z5800 u38 38) u102 102),Z1821,Z1821⟩,⟨(R u113 Z2744 113),(R (R Z7542 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29616 ok29616)
