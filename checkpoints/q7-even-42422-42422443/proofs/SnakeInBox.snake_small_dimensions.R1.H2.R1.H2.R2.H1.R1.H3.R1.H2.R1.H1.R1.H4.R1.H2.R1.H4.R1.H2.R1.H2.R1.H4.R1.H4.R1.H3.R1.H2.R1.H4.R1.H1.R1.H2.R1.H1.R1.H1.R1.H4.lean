import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s11085 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 134702859493557) (lf 141303956283577) (lf 9150395804158429397038)) (node (lf 3154239499) (lf 35738221977629) (lf 3309861) (lf 6936714439023520940044)) (node (lf 1286173) (lf 62127843434573) (lf 89620667662364) (lf 1286173)) (node (lf 57727112241189) (lf 1925291) (lf 8043681219631762702360) (lf 57727112241189))) (node (node (lf 1155205) (lf 1515577) (lf 14020102025499227619420) (lf 9150666023434607001652)) (node (lf 9731956877) (lf 516155) (lf 3375425) (lf 9002812830075578630164)) (node (lf 86441664369572614215221262) (lf 66526426882121) (lf 1116991671687872547) (lf 86441664369572614215221262)) (node (lf 1433647) (lf 16040943823) (lf 927827290380140572) (lf 1433647))) (node (node (lf 84122371432583) (lf 66524279021593) (lf 2023663) (lf 9150548943038434689100)) (node (lf 10268876933) (lf 9445602264933595545760) (lf 3285391) (lf 9002857874867945439268)) (node (lf 2214797329) (lf 14832738461) (lf 7895891089861657165840) (lf 2214797329)) (node (lf 102816619602099) (lf 16577896691) (lf 900805695703154716) (lf 102816619602099))) (node (node (lf 24740957921293) (lf 138001260109979) (lf 3293449) (lf 1098983323579875366)) (node (lf 101715094462613) (lf 13490512009) (lf 3539325) (lf 103361073053756)) (node (lf 1400995) (lf 16040911047) (lf 9150287705672744402968) (lf 1400995)) (node (lf 64324987412501) (lf 16712130791) (lf 900818886352863276) (lf 64324987412501)))) (node (node (node (lf 1335429) (lf 9002857884217955877012) (lf 136905708437688) (lf 7084387492795500675124)) (node (lf 9731956871) (lf 68723839311901) (lf 3522857) (lf 6936804511016068513804)) (node (lf 85837127663780156267462668) (lf 62127843418185) (lf 95668450738220) (lf 85837127663780156267462668)) (node (lf 10920940896786378440712) (lf 1966314) (lf 9150566928849641881624) (lf 10920940896786378440712))) (node (node (lf 2617319431) (lf 31339772715033) (lf 14020102025498824769596) (lf 864793391358541882)) (node (lf 1204243) (lf 1564859) (lf 3506497) (lf 6936723459416915230756)) (node (lf 1564833) (lf 104576584825608357357895706) (lf 100066497888310) (lf 1564833)) (node (lf 11745452175) (lf 16040714415) (lf 1116978477548273692) (lf 11745452175))) (node (node (lf 7379382255801213173892) (lf 864792845495992472) (lf 8658067577) (lf 860278797419986952)) (node (lf 10268893319) (lf 118211393167559) (lf 3506545) (lf 91266445148198)) (node (lf 10805813393) (lf 1802400) (lf 79167790317584) (lf 10805813393)) (node (lf 8929043885775664726162) (lf 16846315699) (lf 109955994976296) (lf 8929043885775664726162))) (node (node (lf 86321394720907) (lf 9224227823600260169882) (lf 3522833) (lf 6936714436824497684488)) (node (lf 720660063086346376) (lf 120410416455883) (lf 837759150552727568) (lf 720660063086346376)) (node (lf 11074289796) (lf 15503777959) (lf 864774695634141208) (lf 11074289796)) (node (lf 31339638464533) (lf 16577781943) (lf 900825483422728236) (lf 31339638464533)))) (node (node (node (lf 729663413244969092) (lf 135802102669491) (lf 8389615731) (lf 864790092823658548)) (node (lf 13892706443) (lf 68723570745373) (lf 3457327) (lf 846753702739410956)) (node (lf 121508719730829) (lf 16443482323) (lf 119857706909740) (lf 121508719730829)) (node (lf 1053944579064422562) (lf 1957999) (lf 918820090991149084) (lf 1053944579064422562))) (node (node (lf 11208351879) (lf 35737953542169) (lf 1007727) (lf 9150548936441364922432)) (node (lf 12013723795) (lf 11806492703664705601592) (lf 3359055) (lf 6936777502612443775012)) (node (lf 1237135) (lf 68725718605853) (lf 102265521143866) (lf 1237135)) (node (lf 12886327440) (lf 1657395039200723024) (lf 9150395794262824747036) (lf 12886327440))) (node (node (lf 900803498022609028) (lf 33539064487979) (lf 8658034753) (lf 860280998456541222)) (node (lf 12282159239) (lf 1035945575865442438) (lf 3449251) (lf 8117414167024857743410)) (node (lf 1319065) (lf 106994141370981130044981282) (lf 9150395787665754980368) (lf 1319065)) (node (lf 31339638579237) (lf 13724936101522781798452) (lf 864786790262095912) (lf 31339638579237))) (node (node (lf 702640716170477700) (lf 35738222026781) (lf 3473689) (lf 828737103596027912)) (node (lf 828750302635262088) (lf 13758980237) (lf 89620667007004) (lf 828750302635262088)) (node (lf 30239724216359) (lf 66528037642281) (lf 963853888912719896) (lf 30239724216359)) (node (lf 64325524299813) (lf 66528306077785) (lf 963880277192015916) (lf 64325524299813)))) (node (node (node (lf 11074084997) (lf 9076653869361651925158) (lf 8255135803) (lf 9150485879449511854132)) (node (lf 1187857) (lf 105565801365660) (lf 3359035) (lf 6789140490831622602772)) (node (lf 270359) (lf 135254360342726) (lf 927837191689322542) (lf 270359)) (node (lf 24741897609229) (lf 16175194347) (lf 837755296490553372) (lf 24741897609229))) (node (node (lf 40133852274697) (lf 66524279119897) (lf 2105583) (lf 8043744296414825070664)) (node (lf 10182836929063844724740) (lf 12953559225) (lf 3514795) (lf 846766895268331556)) (node (lf 1318945) (lf 14832853197) (lf 105564056027200) (lf 1318945)) (node (lf 131954281660560) (lf 1990771) (lf 7379562406379015110684) (lf 131954281660560))) (node (node (lf 13624254603) (lf 103916399583387) (lf 2105585) (lf 945860936248999974)) (node (lf 48932092846101) (lf 57729259986953) (lf 3375485) (lf 9002857885863061717048)) (node (lf 319523) (lf 133056612319394) (lf 702645107706527768) (lf 319523)) (node (lf 33538661834773) (lf 136355885498548) (lf 1116998268757737512) (lf 33538661834773))) (node (node (lf 1171471) (lf 33539064438813) (lf 3490079) (lf 846751502105542664)) (node (lf 10537361555) (lf 14832738445) (lf 864780749122306076) (lf 10537361555)) (node (lf 1035927981531652258) (lf 108807751488355205353373736) (lf 7896071238244798824472) (lf 1035927981531652258)) (node (lf 101716973740181) (lf 113643491687329514818043960) (lf 1117010363385823276) (lf 101716973740181))))) (node (node (node (node (lf 1106053) (lf 134702859460757) (lf 140754200477940) (lf 9150449847353957941294)) (node (lf 3154239495) (lf 68723839311925) (lf 3162407) (lf 738667310608580620)) (node (lf 33537050976269) (lf 44535523155985) (lf 95668450738216) (lf 33537050976269)) (node (lf 57727112241161) (lf 16846250155) (lf 900803496679899160) (lf 57727112241161))) (node (node (lf 11074183301) (lf 35737953558569) (lf 114852675792889672658288700) (lf 1116991671956865076)) (node (lf 9731956873) (lf 516151) (lf 3408193) (lf 6936804515414115024916)) (node (lf 1319067) (lf 48934106505241) (lf 1116991671687995444) (lf 1319067)) (node (lf 11142328850567594852366) (lf 16040943791) (lf 963856087935975452) (lf 11142328850567594852366))) (node (node (lf 84122371432581) (lf 106115288719541) (lf 2023615) (lf 9150566962934502342742)) (node (lf 3691192343) (lf 1679561) (lf 3441009) (lf 90166933520420)) (node (lf 4362346521) (lf 778331) (lf 9150269686876188377104) (lf 4362346521)) (node (lf 133602945179827) (lf 16846332147) (lf 9150548916650155622428) (lf 133602945179827))) (node (node (lf 42333143965709) (lf 7010609527555859234970) (lf 3375377) (lf 6789032397843495747592)) (node (lf 101715094446217) (lf 13490503816) (lf 3383707) (lf 1098981670956761148)) (node (lf 1466531) (lf 16040911015) (lf 702645113075236888) (lf 1466531)) (node (lf 33538930286629) (lf 16712130775) (lf 1116991671687872556) (lf 33538930286629)))) (node (node (node (lf 1138823) (lf 9002857885867424645268) (lf 140754200477880) (lf 837768495059386420)) (node (lf 11745239183) (lf 33538661785629) (lf 3391789) (lf 846753701128798220)) (node (lf 85837127663781805736230924) (lf 44535388905489) (lf 98966985670700) (lf 85837127663781805736230924)) (node (lf 10920940896786378424328) (lf 16108044492) (lf 1116976278794076184) (lf 10920940896786378424328))) (node (node (lf 10134560903) (lf 66524279136297) (lf 1056891) (lf 7896107289032050409536)) (node (lf 3422724115) (lf 1564855) (lf 3522881) (lf 747687704002871332)) (node (lf 1269911) (lf 1126020867820175514) (lf 864793393975787578) (lf 1269911)) (node (lf 8781505959233624260750) (lf 1974385) (lf 85770228826140) (lf 8781505959233624260750))) (node (node (lf 900799099506311300) (lf 1116998273120780468) (lf 8658067569) (lf 860278797688422412)) (node (lf 12282175639) (lf 127008023060679) (lf 3539313) (lf 6936804527508742930474)) (node (lf 12953329821) (lf 17181671584) (lf 918813493921382416) (lf 12953329821)) (node (lf 8929061900174174208146) (lf 16309182643) (lf 112155286667304) (lf 8929061900174174208146))) (node (node (lf 112709673787531) (lf 1548349) (lf 3277077) (lf 738665111585325064)) (node (lf 828750302635278484) (lf 12249052440094493458444) (lf 864780748316999696) (lf 828750302635278484)) (node (lf 98967120789636) (lf 1108016365720617126) (lf 1116976278524985368) (lf 98967120789636)) (node (lf 64325255864357) (lf 16577650871) (lf 1116998268757737516) (lf 64325255864357)))) (node (node (node (lf 2483101701) (lf 101717107859607) (lf 8389615723) (lf 7527172400960118521908)) (node (lf 11745222791) (lf 864795044787683484) (lf 3162419) (lf 76971720179724)) (node (lf 6936696433977169445004) (lf 2007261) (lf 10939760684) (lf 6936696433977169445004)) (node (lf 1053937981793255562) (lf 7584211023) (lf 783712100156801052) (lf 1053937981793255562))) (node (node (lf 11208417415) (lf 66524816023605) (lf 974959) (lf 1116998269026631744)) (node (lf 12013756563) (lf 96718788228421268288241696) (lf 3490127) (lf 9002812838871671652388)) (node (lf 1564823) (lf 68725718491165) (lf 927847087293972544) (lf 1564823)) (node (lf 16107700398) (lf 13577380161132323209296) (lf 810733703155580956) (lf 16107700398))) (node (node (lf 9597722763) (lf 94905178124558541550665754) (lf 8657969217) (lf 860285396503117862)) (node (lf 14429905047) (lf 1646665) (lf 3473785) (lf 9002857882564526833714)) (node (lf 1319057) (lf 1925351) (lf 7527172381168909221904) (lf 1319057)) (node (lf 31339638579221) (lf 16712114419) (lf 864790088797028392) (lf 31339638579221))) (node (node (lf 918820095555379338) (lf 68723839311931) (lf 3490073) (lf 828737104132898824)) (node (lf 3959660571) (lf 1810637) (lf 783715955829489692) (lf 3959660571)) (node (lf 88859811084653856798556166) (lf 62129453998121) (lf 1116976278525018136) (lf 88859811084653856798556166)) (node (lf 64325524299797) (lf 66528306077753) (lf 1080973869248479276) (lf 64325524299797)))) (node (node (node (lf 1122437) (lf 9076653869361651925142) (lf 16846315707) (lf 9150503893848021368884)) (node (lf 10035172900632860393480) (lf 105565801316508) (lf 3391803) (lf 6936714443421567451156)) (node (lf 270351) (lf 118211594469526) (lf 981880387217866798) (lf 270351)) (node (lf 33538124898317) (lf 16175194343) (lf 864776894657429532) (lf 33538124898317))) (node (node (lf 40134926016521) (lf 35737953443865) (lf 2105535) (lf 963880279742267464)) (node (lf 10182836931262867980292) (lf 12953559201) (lf 3260771) (lf 846766895805202468)) (node (lf 2214830105) (lf 1810637) (lf 105561438314560) (lf 2214830105)) (node (lf 16107700368) (lf 7852679251) (lf 864776898684125212) (lf 16107700368))) (node (node (lf 11476787339) (lf 138001394393259) (lf 2105537) (lf 105014501244966)) (node (lf 84628054252196339615170568) (lf 57730333810761) (lf 3391869) (lf 891816085681651772)) (node (lf 417827) (lf 7852597349) (lf 7084252369413516525592) (lf 417827)) (node (lf 64325524299827) (lf 8121147479) (lf 918844280247222312) (lf 64325524299827))) (node (node (lf 1140973575) (lf 68723570860077) (lf 3178789) (lf 846751502642413576)) (node (lf 10537361547) (lf 100949364644900102929465358) (lf 927831143905607708) (lf 10537361547)) (node (lf 1035923583015338118) (lf 1958123) (lf 9150449835259330035736) (lf 1035923583015338118)) (node (lf 134702591025331) (lf 113643749955258445145505848) (lf 1117024657037197356) (lf 134702591025331))))) (node (node (node (node (lf 1138821) (lf 134702322458773) (lf 1153058410315284664) (lf 864786794288775214)) (node (lf 5301985295) (lf 35738221912093) (lf 3424553) (lf 6936723446222775697420)) (node (lf 85837127663781805736280084) (lf 44535523123217) (lf 105564055535656) (lf 85837127663781805736280084)) (node (lf 57728185999397) (lf 16175161549) (lf 8043744270026546003992) (lf 57728185999397))) (node (node (lf 1220741) (lf 35737953558553) (lf 14020102025499227422780) (lf 864791192335286326)) (node (lf 9731940489) (lf 516143) (lf 3440961) (lf 9002839851673342902292)) (node (lf 1319063) (lf 66526426882073) (lf 864791194952532022) (lf 1319063)) (node (lf 11142328850567594819598) (lf 16040911055) (lf 981870486713892892) (lf 11142328850567594819598))) (node (node (lf 110511187435657) (lf 136901614297269) (lf 1153058960071049406) (lf 1117010363654537302)) (node (lf 5838675991) (lf 1646725) (lf 3457393) (lf 6936741474914936373286)) (node (lf 4362346513) (lf 778319) (lf 702640709391581200) (lf 4362346513)) (node (lf 6863008549520194945170) (lf 16443662515) (lf 1116978477817331740) (lf 6863008549520194945170))) (node (node (lf 42334217707533) (lf 9224227824150620029098) (lf 3457297) (lf 630578720528236552)) (node (lf 101715631349897) (lf 1663051) (lf 734172510832263184) (lf 9003002003250161090620)) (node (lf 88255274414891845003001860) (lf 16577781959) (lf 83565836828696) (lf 88255274414891845003001860)) (node (lf 33538930286613) (lf 16712130743) (lf 98964368425004) (lf 33538930286613)))) (node (node (node (lf 1204359) (lf 93696104730989123407757334) (lf 140754200461496) (lf 7379562419573154644020)) (node (lf 13892722831) (lf 68723570810925) (lf 3359023) (lf 846753701665669132)) (node (lf 103914386186381) (lf 62127843385361) (lf 102265520603180) (lf 103914386186381)) (node (lf 32438747504683) (lf 1917132) (lf 85764860084252) (lf 32438747504683))) (node (node (lf 11208302727) (lf 66524279136281) (lf 1056887) (lf 9150485886046581620800)) (node (lf 5570207763) (lf 1564847) (lf 3547567) (lf 6936741473815424745508)) (node (lf 1269903) (lf 1810525) (lf 927843788759089210) (lf 1269903)) (node (lf 12953444497) (lf 13577380161132323209296) (lf 6862999529118679597084) (lf 12953444497))) (node (node (lf 900803497552822404) (lf 1116998273120780440) (lf 8658067521) (lf 860278798225293332)) (node (lf 14429659287) (lf 1035945575865450695) (lf 3277173) (lf 846770194340085802)) (node (lf 1319069) (lf 17181671584) (lf 900799095143497744) (lf 1319069)) (node (lf 8929061901273685835922) (lf 2007157) (lf 131948911886376) (lf 8929061901273685835922))) (node (node (lf 86321394720901) (lf 35738222026805) (lf 3293461) (lf 6936723444023752441864)) (node (lf 828746454143238280) (lf 1679563) (lf 89619862355984) (lf 828746454143238280)) (node (lf 98967120789636) (lf 62129454243881) (lf 864774695634173976) (lf 98967120789636)) (node (lf 64325255864341) (lf 9150697582724241866934) (lf 105561438289964) (lf 64325255864341)))) (node (node (node (lf 2483200005) (lf 135802102669479) (lf 8389615707) (lf 7600959377255090946100)) (node (lf 13892706439) (lf 105565801365684) (lf 3424567) (lf 76972793987084)) (node (lf 8117288054694580748428) (lf 1810581) (lf 864786796906020910) (lf 8117288054694580748428)) (node (lf 1053944578863022218) (lf 7584210991) (lf 810733698323677212) (lf 1053944578863022218))) (node (node (lf 13356032135) (lf 31339638497305) (lf 2105595) (lf 7896125307828606435400)) (node (lf 14161436819) (lf 11806492703664705601568) (lf 3490139) (lf 6936804524210208047140)) (node (lf 1564815) (lf 1810651) (lf 981890282822516800) (lf 1564815)) (node (lf 16107552912) (lf 1974511) (lf 7084387479601361141788) (lf 16107552912))) (node (node (lf 10403029131) (lf 94905178124558541550600218) (lf 17249018097) (lf 860288695038050342)) (node (lf 1253401) (lf 57729796874311) (lf 3506553) (lf 846777890921480248)) (node (lf 1581217) (lf 1990891) (lf 7896107262643771342864) (lf 1581217)) (node (lf 64325255864371) (lf 136905641320629) (lf 1116991671687872552) (lf 64325255864371))) (node (node (lf 918820095354028164) (lf 33539064504349) (lf 3490077) (lf 828737105206640648)) (node (lf 6107144219) (lf 14832738445) (lf 819744752848519196) (lf 6107144219)) (node (lf 127005875364007) (lf 66527500509225) (lf 7084360455804573614104) (lf 127005875364007)) (node (lf 64324987297813) (lf 66528305946681) (lf 1117002666804314156) (lf 64324987297813)))) (node (node (node (lf 10000375941) (lf 9076653869361651826838) (lf 16846250171) (lf 9150512901047276126260)) (node (lf 10035389081661512728588) (lf 1564735) (lf 3473723) (lf 9002749779680795328532)) (node (lf 221199) (lf 135254360342678) (lf 95668451377198) (lf 221199)) (node (lf 33538124849165) (lf 16175194319) (lf 900805692213264412) (lf 33538124849165))) (node (node (lf 40134926082057) (lf 66524816023593) (lf 2056439) (lf 9150566955237920948296)) (node (lf 10268876947) (lf 17248559293) (lf 3178857) (lf 8117414159328276348964)) (node (lf 2214830097) (lf 1810589) (lf 684626311150501904) (lf 2214830097)) (node (lf 92487031301390908245950482) (lf 7852679219) (lf 7527172387765978988572) (lf 92487031301390908245950482))) (node (node (lf 11476885643) (lf 102816351084699) (lf 3219847) (lf 990896932522786854)) (node (lf 84628054252200188107210760) (lf 57729796874249) (lf 3416479) (lf 891816087292264508)) (node (lf 1351843) (lf 7047258149) (lf 7379400274593406222360) (lf 1351843)) (node (lf 29140480991253) (lf 8121147447) (lf 819754091852234796) (lf 29140480991253))) (node (node (lf 3154255887) (lf 68723570860061) (lf 3195173) (lf 846751503716155400)) (node (lf 12550643867) (lf 130855776895118) (lf 981874339434151964) (lf 12550643867)) (node (lf 1035927981061849222) (lf 2056427) (lf 864774699660869656) (lf 1035927981061849222)) (node (lf 134702859460787) (lf 113643749955257345633878072) (lf 136347764326444) (lf 134702859460787))))) (node (node (node (node (lf 1204357) (lf 9002839869819446395028) (lf 1153058410315284664) (lf 6863008549512073887796)) (node (lf 9731956875) (lf 68723839311917) (lf 3457321) (lf 765688908372852748)) (node (lf 85837127663781805736280076) (lf 62127843434513) (lf 10939760680) (lf 85837127663781805736280076)) (node (lf 57727112224777) (lf 16108044492) (lf 963853891463200792) (lf 57727112224777))) (node (node (lf 1351813) (lf 66524816023607) (lf 14020088513050675216444) (lf 9150449853951027707962)) (node (lf 720655664502898824) (lf 1581247) (lf 3473729) (lf 9002857866071852417044)) (node (lf 1319055) (lf 66526426767385) (lf 981884785264377910) (lf 1319055)) (node (lf 11745452199) (lf 16040911023) (lf 1080949679992438812) (lf 11745452199))) (node (node (lf 684626317392527492) (lf 106115288703129) (lf 2105473) (lf 105014501302310)) (node (lf 10268893331) (lf 13691846788) (lf 3482023) (lf 846767996390572070)) (node (lf 10805813401) (lf 2097372) (lf 702640709660016656) (lf 10805813401)) (node (lf 8929061901273753084066) (lf 16577880243) (lf 105557411594280) (lf 8929061901273753084066))) (node (node (lf 42334217805837) (lf 9224227824150619963546) (lf 3490065) (lf 666607517547266056)) (node (lf 6789122479188201341064) (lf 50033081294923) (lf 783715955024183312) (lf 1098981670956892220)) (node (lf 88255274414894044026257412) (lf 16577781927) (lf 810731499300388888) (lf 88255274414894044026257412)) (node (lf 64325524332597) (lf 16577880247) (lf 864793387331960876) (lf 64325524332597)))) (node (node (node (lf 1335435) (lf 101717107957911) (lf 2056315) (lf 9150449850652492824628)) (node (lf 11745222795) (lf 68723570810909) (lf 3408175) (lf 8117414146134136815628)) (node (lf 103914386137229) (lf 1810643) (lf 105564055535660) (lf 103914386137229)) (node (lf 837765199679471754) (lf 1966284) (lf 900805692213231644) (lf 837765199679471754))) (node (node (lf 13355786375) (lf 35737953542185) (lf 1056879) (lf 900825486912454720)) (node (lf 12013707411) (lf 1581121) (lf 3490125) (lf 765702102512386084)) (node (lf 1564827) (lf 68725718605901) (lf 981886984287633466) (lf 1564827)) (node (lf 16174817455) (lf 1657395039200723048) (lf 7084360458003596869660) (lf 16174817455))) (node (node (lf 900803498022609030) (lf 1116998273120764056) (lf 8658034801) (lf 860278799299035172)) (node (lf 12282159251) (lf 1035941177416278150) (lf 3424633) (lf 846770195413827626)) (node (lf 10805780625) (lf 2097312) (lf 7379508356586416799760) (lf 10805780625)) (node (lf 1482805) (lf 13724918087124272316468) (lf 136347495268392) (lf 1482805))) (node (node (lf 112710479126669) (lf 35738222026797) (lf 3424537) (lf 747672310840082440)) (node (lf 828750302635278472) (lf 13758980237) (lf 89620666974236) (lf 828750302635278472)) (node (lf 1368103) (lf 66528037642313) (lf 900803493190008856) (lf 1368103)) (node (lf 33538661720085) (lf 2039929) (lf 918844280247222316) (lf 33538661720085)))) (node (node (node (lf 10000343173) (lf 135801968418983) (lf 8389615675) (lf 8043681235024925491252)) (node (lf 13892968591) (lf 864795044787683484) (lf 3506487) (lf 6567779561946705330196)) (node (lf 270363) (lf 16443482261) (lf 918829992434565166) (lf 270363)) (node (lf 33538124898341) (lf 7449731119) (lf 819740897712635932) (lf 33538124898341))) (node (node (lf 22541666230281) (lf 66524279119913) (lf 2105591) (lf 9150503904843137646664)) (node (lf 1220629) (lf 11806492703664705568800) (lf 3318163) (lf 9002839860469435924516)) (node (lf 855771900466610318) (lf 14832853197) (lf 1080969474624847936) (lf 855771900466610318)) (node (lf 131954281660560) (lf 2105585) (lf 837755300919853084) (lf 131954281660560))) (node (node (lf 11476770955) (lf 138001394393267) (lf 2105593) (lf 860290894061338662)) (node (lf 31337759285257) (lf 44535120453641) (lf 3187075) (lf 846777891995222072)) (node (lf 303139) (lf 1925283) (lf 9150548910053085855760) (lf 303139)) (node (lf 33538661834789) (lf 16712114357) (lf 900825483422728232) (lf 33538661834789))) (node (node (lf 918820095555379332) (lf 68723570860085) (lf 3522845) (lf 7305757404690416893960)) (node (lf 6107389979) (lf 1679501) (lf 837759151358033948) (lf 6107389979)) (node (lf 819750800901554310) (lf 108807456308923179341512744) (lf 7379562404179991855128) (lf 819750800901554310)) (node (lf 103916265447603) (lf 66527500640313) (lf 109959484866604) (lf 103916265447603)))) (node (node (node (lf 11074117765) (lf 9076653868811560468630) (lf 16846119099) (lf 9150566944242804670516)) (node (lf 10035389081661512728584) (lf 532543) (lf 3506491) (lf 6936777493816350752788)) (node (lf 188431) (lf 135254360244374) (lf 837768497676632116) (lf 188431)) (node (lf 1351112876580225036) (lf 16175194287) (lf 918820090991181852) (lf 1351112876580225036))) (node (node (lf 79791760605869320014209028) (lf 66524816023577) (lf 2056431) (lf 1117002667073142856)) (node (lf 10537345173) (lf 12953526433) (lf 3211625) (lf 846766896878944292)) (node (lf 4362346525) (lf 14832738461) (lf 7379382255796850196496) (lf 4362346525)) (node (lf 92487031319405306755432466) (lf 7718199347) (lf 9150485866255372320796) (lf 92487031319405306755432466))) (node (node (lf 1155085) (lf 138001260109995) (lf 3293443) (lf 105014501376038)) (node (lf 84628054252200188107194376) (lf 57730333745161) (lf 3506557) (lf 103361072988220)) (node (lf 1368227) (lf 7047274535) (lf 7895909108658213191704) (lf 1368227)) (node (lf 64324987412517) (lf 16712130803) (lf 864790088797028396) (lf 64324987412517))) (node (node (lf 5301739535) (lf 35738221977645) (lf 3260709) (lf 74773770731528)) (node (lf 14698373275) (lf 130855776862350) (lf 1080953531236483100) (lf 14698373275)) (node (lf 22542605918217) (lf 1925323) (lf 7527172385566955733016) (lf 22542605918217)) (node (lf 103916265447573) (lf 136905775554745) (lf 6715425586424339398702) (lf 103916265447573))))))
set_option maxRecDepth 524288 in
private def p11085 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x71c0e280af078a001c32684650cc207d432743c985560ab40168176878f0f241e344b788b212da18fc437063d033606680e8898b13140df425381e6105c129420582aa081226ec457069d12be148818d0df911de1e68208875b133c25883fb08660eb20b9c22d01860f740b94431889a105419785ee883300e4381434b84de063420c433f84aa0ad424c84a286670e040c940bd817a0304008432b80720372175c383032902be05781c481e311dc083401f81e210c400f40f1867a007e00f80f101f5052e0a9854281e316c4249860f027e188c2268289065a17bc20a814a803f1544249860f0b6203c4311828905d6007c30d8063066601cc347401f8aa20bac00f862105e311641a342e985d20d241a38123086a0caa00fc01f061a0b0c30c42eb8b62124c307813f054212a423a8289065a0cec30d8063020e03d40a5c3350c3d017e0aa845b09c5007e02f801f0292052c37d86208297007c1d58447071d007e2d8814b0c36188c02f80f10bc6019c148868b014a19e436f85d5003e061c35c414b8676017c07dc1530691017e07d85e30aa2188c0a5860f028a1134143834b00be148426e860100fe187437a814d05d60d3422c82f1071d0bae311814b0c1e15440a285e3050e11341a5805f09ba01fc30e85210c021bd417282b5095212bc07d832d067e0bac30d434b8bc6188c0a5860f050e154407d80f10d160194223861a829703ec0a5845b069503ee31185e30aa216c403080f105221a2c03980f10bc6154403082910d1603ec307845b02aa1c1617c834c8dff053437dc459069518de0a6833f0df5104e15a810708ea12a207dc551027a0a84254847508ce0a2437f809d0826180403f83330662187430d86370c3d03e607c80fb00211c0e06180dc88f311e417d439785ce0e5c17d43c7878e1112380c39703450a8614482a08dff01f404e46fd81e6105c12a46fb88b20d3237cc38103211bae22685ef856a109424d84a28a47051403284dc819f033c10e452180fa137615a84c5013911de23b84e0883303dc20c825489b7049c09880e888271be408342a1889a0ad2078c2a108b2170c14d82a108b203c2150c2a10826111e19f8431829a0d22209c4dd08b60a6a208c41506510ebe19683488543175431084dd088e186c22d82a1029a0cf41a442a18c1e188c13585230a4216c419984db0946129c24d84b108521094218841308220a841d744dd871e17bc26e463785d21bd22f7c14d067e0d322dec15309c70cec1a644dd81e20a6a26dc13f099b114c15a44c782a60d3a262c4670951130604684d4897712c41d9405980b201d225cc4ab099512de0a9834c895b105c21243438686027a244c489099511a61d581ba881b0be4039436d826203ba1adc2b905350d1620a8424868711a426542b78016011a150c35b079e0db41a882a0854b051c2de42a385920c7a0d2c2a503490a7e0ab840c841b0f8420141bf853e0ada0d1c2a5034505ce151820c82b305640b9416582ae05920b3c15702cd056e0ad81be85670a7c15942b1853e0ac2194c34306510bee1a282fa895712b42554489895a1222234c4ad08d1048625c812088eb12e423a44af897212ba259c4b9096512d625c84b488cf12e42334001896e0002258c4c7098912462638490890f131c243449b89ba136a24cc4dd0935122e26e848a88f3138c258445f89c612621a8c4c109990a8625d8350824311e4090400188be0002129c2a104a509561508254835305840d4455782be155a2e1c14d069506ae15681aa831f05840c7419382c2064a0c8c161032108661558218843b0aac10e421f8556087a134c2a904d10996154826484c70aa4131417d82be05f20bcc15f02f106560b08194838b058c0e241c982c607220bbc15f02ed086e155821a839b058c0e641c782c6071a0e5c163039513561ce86ea82d705740b544d185561352237c4d108dd16f605f80e8890b1344242449589a212520d4c1a900b6064a049c03506d20b42047c093011e0042082c13f04e203cc0824477895a11da267c4d1099d15860168017008d157e00680468aaf00b40be436386ce0d8c22241bd82b606f2230c4b708c1069603e81a484cf0aa41334555874e0e8c1ac454388b20d3a29fc33b0a7d15062a985bd00c217ba29fc53f0a82155c19386350aaa01942f84541864a0c8c2df85f500ce18da29fc5430a820c842bf853f00ca15ba2abc5c30bf201842ab45418abe150403085708a8715842a180610ae511b6091812b01d1007e0ae801e82d7009c0b5416d896e11b200fc01f02d91bb6013816889af0da437642c1854e116c0aa82c0840b116c1a6402382ba0814011449388b603c2246c4d70925008e011816a81e305541a740ed81da0494078413589c6123203bc129026a029a039c073000a01da0bdc15f02f51bb60af86ec8df3047404e46f5812e1bd220ec2a9083a0e64222434b867a0d2a37bc025058d10361ae81648813103421b840889ab0fac069821a897f02b405d446b898211aa239c021058d01461fd847309721352027c0510006013a241c4bf09051bd61d482fc897f135c25e445d88ba12fa0b4c15d02d11bce26b848288cb05740b640d1898e1192067c0d1019e0042378c0c9018e0042377c07d013d0bae03282ea8ddb00d40be46eb85d20bf2374c49909c6136215ac29f0569) (ReplayFast.packedGroup 6 0xbfa17dc145006e0bde262809e85df050419542e988ae0d1a15ac365088909de0af81aa8373051415a41a3889e09da08ec2af0371046e137818d08a60e5417481a30236047419f42e9891e04d424c84a104aa045c26642df823a0bea024c3eb009104461b4811085670ea41ce81b284e309c413a42a18b8e159411f85ce853f19fc33781810cd50a762eb85c9050a163a138c4b904e10a5e34686bb03321b3214ac2950cfa19a40c0866c852b0a5435f81830d510a560bf81870d8d03be37880ee8527050c11f827484fb0024007807484ef0dbc1d9427588a606fa138c453076109b617c80a684a7049409880a6839b0734104425182a210e41a74173864e05ca102c3350409092e13a82770b7508c61b082d080ab09b414082830b6d014e02a8053026d08ae02e813684530cf425b4227895e1ba425642258642161a042c085096612a210cc231003d080e092831c83ff0dec1c441fb82be058c10c4165874a05920eac36f06ea17320e9c3fd085a0fe20e7c1510a85071e031859c838b034c10f41bd88721104201419386760d1a0c2c12b043d04661ee822d07f5042e19185f88093034c10e400d801a0122084c125069d03c607a80f10689037e08481170215036e06f811901b5044601a817a80a30f74028817280530d7c014848306ed00ae016802b043d01ce08880728017002c0c9417382821062042c085072d05b613e825282d704fc150416982d205ac29882710a0105ae139828909ed05a6295853904fa13e202cc02105de01620b3c3c7039505961d0835882b70cdc174415787ae102209dc311080504ce01081c480530d7c014818302b1048615c81ff0535043e016804c81d70e041c440e7800e157a06cc0990361035e0428700818706fc25d84a6803300640b440bb808a06ea05cc44d082a17ba05ac15309b902be1aa8194815b0e041c640ab834e0cca041c2a9054e080414a4081827e104a03bc37f071900561aa838c8003005417b8001079201dc15682a7036100fe1a9838a802b000415582ad02f2004e1a9838c800310ec094834d00020c5432640018156020432e808308f6123423f83510026073c376864f002a12040b680bb017200fc00080af0cc10006000813f0026073c05683d1079e0a24226823f0cae0acc32a84a503ee12543298173037902be376864f002a02ac00981cf01021974041848102da02e405d847b091a000432d80d90caa08040fd86570ca609c40ad83bf0622196201fc6ed007e193a041c0830dda193c00a8013039e00fc0b340838dda193c15482a701d602bc32b86510332192c088829881030cb421d812906990006376864f0026073c32f835d0102020c00a80ab02ce12040b680010cae02d433082010caa02e406c865a816b02b4376864f0cbe0d7400981cf0102020c00a816708fe0d441e783f10cb5000604082a9054e179c376864f0cbe0d7400981cf0102020c00a8167090205b405580bb016a1984376864f0cbe0d7400981cf0102020c00a8167090209f400040b584d61bb4327865f06ba004c0e78081010600540b3847f06a212040b680b705520a9c1e680ad041202d432c84bf07a209f42f340838c9a004c04181f90ca607fc087865681070204376864f0cbe0a9c32a81850b8d020632f8013055210ec22182ad054e03ac05786570ca2020432681ff04061954330840507e6189c0c6860281031bb432780af0ca2066432582ad054e05ac05586ed0c9e0054057865101d6195c32f835d0026073c15682a70c92061c0b2847b091a020410081f70cc2194c056815b031a1742040c65f0dda193c3248187016e04cc09482a70caa039c06b400182da004c0e786ed0c9e005405580bb017204ec0ab864705520a7415582ad054e0f5c319853b0c521894302817301e6030c24b81210106020400040ad877a071c32940ab815a02ac32c8653016b0aa415580b5079607320e8c01b058d071e15482ab07720eec0e680b50cb1071617b82c6821f03ac15482a7021e179a075c6ed0c9e065c075416b814a06c206bc0d70ad1043e12880eb8ca202be15482ad0df102a6138860a804716bc2d682730b65004e0118653015e004a011c16b0c9e0aa415582ad054e004c0ee81d103ae193432a86570492038c149810f00ee06c2009c2ab055a004c2ff82a90c0e17740c686f90ca1004e011864f002600fe1ae865e80270aac15380eb0492004c071864d007e008c327801501aa074c05c846b08fe059c00980230c9e0aa415682a703620294325819d052a195a01fc2a9055602a405581c50ca5004e324865f0046193c009865b05560a9c075824901aa089c1f781d3055a0d7416f8187053e120423e846108ba00fc1bc8099075606e2075c2270876110c20380eb087604a418b834c81d7074c1538655038e04cc09480ea838f071c11182290ae9071e2b382250ba5008e0e9813302520a9c0ea80230c9a119400c8649038e08ac32a41c7826604a415582a7038d07560ea82268457039c06b8567044615d2113c1d305560a9c00f824b0caa089c11585d283ab10ec221840283a702bc32982a905560a9c0e9864f03a207740eb86550c9a195c12480bf052d074e057865308760aac22182a703a619840ea86550806092a0e9c0af0ca604cc09482ab054e008c326846503a6006432a81c781d20922057c2a90556)) (q (ReplayFast.packedGroup 6 0x4da0a3c14f011604da083c1d7020e1a6a019c07b035500c60198031026d05161b8824103a504fe001817c823703ac0d5411786aa0e2a08ac3d506b1044e093834e81f31bc4074406f829201bc1a080f90229027603f814500ca148c173809d085e11e423141078d8207843584105828e04ac089806900da1bc2080c32f07260ac207fc06b014d03f60a080390686068a07bc361056903d619783930896105415884df084101c60148009034206c415d807081e7068406f40f1829606c206fc2b901b306c40a581b281af01140e840b7825e111204dc2530549023e0a281be80470abc011408d84d60762039c2f900e501ee0d08009011d01561168172805300240d082df0362015419684b7005101560ac809b00aa01ec08082df0012023427c84f7031a105c2268239022e1baa046c0d90136015403d810105be002405b852b031a03cc257849f093a117c23a849109b2041c0bb84eb0a6e023407840b78202002403d816b094204d4251848b08be12bc06b849b095211d406f805500f6061c1e6809b0202057435e81df033202dc28f40df81b20ce41b2408d811a13541b240d781b2026c02a810100120d5c06b852d033e0e241b284c102b5036616f810100f6015404d80d9001213e427e84f7082a06341a580f70236127c24e845f09fe12d424884a10652035c06f82e5043a13ea06cc09b00aa01ec08082df0012036429a852f089a089a06cc09b00aa01ec08082df0012105407a80d90a560634257849f093a117c23a84b509221364083832902ee13ac1728537043a03c606b853281b301540c2807a8137015403d816302c203fc131818101fa026c06c852704ee13d206cc09b00f611340b1816104c6048c1328435081e03f402a80d90dd6109409f84e109de12ac11181dc81b30cb41a6409b85be0604292809b02c6058413180fd04fa048c13284350e09026e02a810105be00240ae815f0a0a05c404d86a880ab01ec08082df02c60584143829101e2015427c407b82020b7c0b181610a7201ec13782850a620154280407b820200240ae81610a0e03640b88529030214c40c6807b0d59036628380d909da04040ae815f02c21aa436281990d0a029414a40d980120b7c0d080d881bf11340dc816b09c902de0b1815d01be061c05b84768203040416f8009034213c40d88009034208a40d941018a260b7c17d810102d200240d0816302ba143c286844d02d6105c25484a1094611d422f849b02da0cc40d884b7065a041421180b703c20f34104850a866300240d081b2860b11640c942fb8a26058c0b0826301fa13c416f82fb0512143a17dc16302c2098c07e80ff05be143c28884f104ef0cc40c2c13f017106060b1815f02c20994131843d0309056e27b806109d101c62a181b480530d5c1c44009801200a4038808b04ee10e42de40f18a1e14e413d852a80e303c4004845b005201c40dd40f1832600a2038c15f02c20e7c22c81ab024e138a014c00902be05841a8839f0356049c2a1400f84760bea004c36500120d5c31b838880130b7c279851d00120a6407f851b05be14541bd833101720b7c28a813f088e13ca004c00f001205640148071030209f2014c2df0a2a0564279813f06f6142419b81b709ce0de41d5806101361a2c1b2851d089a05ac07884a90a36119c014830502b6146219bc15909e60dec284815d0302145c03386810136140a0c0c2df0a2a0564279813f06f60d5c1a9851d071202e425b83370a3505661ab83890c6e0d9204dc15f01361a140c086908137057c0b081990d8a01ee0c086ce805305740af86810d0a1a441af835d06ee00a425e809b0de601ec0ac437b8a120b7c28a82870a39077e0b1815d0dca1af40ef86d086f304040ae800f0012139c03880610d010b7e02f836481ff03fc16f435382a60eba18bc3a303550c4612a840907ca09220c3c4290856109a0c1c183030e1aaa176c3e106d50b7e0b18161083e09a2061c4530185095622a8402822f045c12a4051889e0dbc0284275828609d211ac2350482007a158c4b3096a0c0417382df0821092e1b8831081030a2404041dd889a0ac202ac0fd04c5008e011805483af07740eb41db842a05f2054c1270355008e144802280ab008c02a80a883b307640f881d683b3076434e81db0d2d07660ec81f30d6508e613984ac84570dec1be8444843f08e42e9421d811a025201dc21d0076152401e853c807700ec01c8564843b17242a680370add07161f581c483bb077c0f881f50d3d075e0eb81dd03de1b4a0ebc6a703ae1a82078c33101e1008e0118055049616d203bc2ed00ed070e25384b1062d063e22784a5075a129a040c44d01ea0cc4040417987ce087410f81c3049d05de22584ac801705e40bb83530015016e0c7805b04550dd6121804883f307e4127436986e206221b2c35707190d461ab838684ef058413b434581f2044a013c027058d0cfe1e98358867b0cec07d42a3887210dc1514051845a0142101c4dd07c6080a199c38506b102561ce82fc80230254008402f805e0b840264051864e014208cc32702310cae0a8834885d7096c17542558dd2095218ec57f0aa600dc2ed413d87860f042224107827a0a44030810685df0f841ef8358823f06fc08f84a508de0bba18bc393060e0ec217bc14505ed0c461ed832507f50a8e16482a30262) (ReplayFast.packedGroup 6 0x28c37840a781ae043202bc14f02c20434010805701f1021e1ad824701ae053c07480c909b611b406580cd014e052c17184d7010d029e162814f09b6058407c8057014d03be17981d08147057c05140d7867a035a067c207033902f622b840a80230b8c00882d0816f05840c340b185520602048c30d01f9018e03185ca8047008c304819b0bbd00ce01981b6808f011c04880b102b61a6a058c1e703ca1a72023c04703de1adc0f986988153075c133409183d2078c0f586a6804b001c01281cc802300440b282fc8117022c187814881170c6418d843702110036003800c80f7083c108807b016e04da008c09100210226129814f014e0224074407b826e09840174073831e09d2032c1bd02b20232018c0650062156a032c28502ed01860ae81f880630a1c2b1402b80ca1644030854a803b0074033833d071d00760398459029600ac00e8493039e0d1c2e180bd0076103433886730cc619d416d833b0a9a071c03d402b8926036401581bb01e2022a015c49301b200c401540a186e617ea00ec01d00e701cc204407b8a8202c2039c31305d1019e24981ba803b0074249806701b2022c0dd82f100e600ac22c834f0246170c09280ef076a049c0d582f3058e004c09f402b876a150c01580a880e702b418280ea80630bc417980ac800300040184067803a124c03381bb02a6028407d826d071d019e0a5807305e10076067815100ce0b0400e807b039e033a00ec0290582033c082814b003a0e3a082c1cf037503c60a9814b06920bd41c740e781b2022e04581e0819f033c0a5838f067a033e06782c10dfe06ea067c2c103760edc1a783470246103406783150582039c0e086ed0415039e37682c105e60e341be838104ce077c0cc40cf86260d1a059c2f1037502c618e8662803b053c00e40878166028a033c12706d900ae1db802a803b021c00e406580ce01942a240938752033a015c14b00e20b8c08880b10056024a067c097035502c617182cb09ae05a4268400b834e002a051c0d90376022c0d5407b814e06ea00bc2a7002d011e0b186b4805f02c40e5402b80ee1bd2002c019000a005e15680d8800b0014027814b0366028c00d810f020a046a002c005005e085c0a581b1002e09341cf80e700e20edc09e802b02da08540e48381062e006c03d402b873e052c038838503e207240ba836a802f0ffc00d8047002e0f541e2802a802f011c01680e700f601c42aa818d03560e0c0984005800a093c1888216800b041c017820d042e06c41da80e7000a006c023807b005a02b40d54005876e0ed4126800500e20e1407881c9028e005c0ca80cf005a006c02340cf83560dac067420d848a041c0738071042e115410682550aae006c17781b1070201ec18b4217820e06ea0ecc36906e2121c26981d8820f0b0c10b408d811a041a10cc33d042d02ce1598230816302c4059421782960e3a104c24f0492115c0fdc3e50805042e0fd8209021615ca104c321064e15c20f6c5c90bea0dc42f941c1838207b4104823f0431082610f85d8840f0a441428610805700ac12441fb8be215bc19285f483f3086c2f441478556051a0d0c20b0342081a0cac38305d608240ca41dd887e03b20bcc43d086a100a098c071008e08741ac41158802045200bc561002d033e098817903e1005e0028017008e033c0fc802a813b0c0c04e417b80520d12036c1dd02f501a6034806c820b052c0ff40ff80520412043c08701fd07c6199814b00e100060b7800083df07bc0f886a4800b001415b40bd817a0a82067c1fb019d02ce05981368413097c10441838bca060c2ef417b842e089a018c03102f5089e2cd828f0bd9088e2d482890bf9060e144859482ff0a7c0c186c902fe1b0a10ec02d05d9086e2fb82890b39085e14182810b5502f605e85eb047615ca05ec23d048215b2000c00106c5022604380890179067e1cd819e83c3054c053419d83ba16bc14385b2833709e42d7411587fe04520ccc6890d6a06643654197852e066c34381970d05066e0cd819d0d5d020e04181e0822b08ac08a41e183b60632086c14f04a603a2077c29b0532043407741c1846a070411782370af507060e0801e805f006c01741c1848208f42ba40ef838209a200ec01d01dd077e0ef81e10b6a09ec2dd41ed8ace15a4119856a83c309bc14385b683bf0a1414882790c51077613f828b051a16ea0edc37d071906462c185770aba02042c040ed8536064414c401d803a03b20ecc44f07f5074e0eb82688343070414c417d883a074a02dc17d00b506460fb826880eb0e0c0c8405380a601d20cfc399033d064612d8190828f0724222410d887a095c10d406d83420024086806d028d075e1be81d388360d6207bc0f7059d07261f483e706b106e60d08009074e0e8c0cfc33f037906361ff84010889061e1c08358830b0b0c1c74181888a09a41e383ec82fb096409b4147855a1bc40a34177852215f20b8c17102ee1b9c1fa86e082ef0fcc1fb86e282e705cc33e81770cf105ce0b986dd05ae1b7a0b9c17302ef0b5416e867682e70b6436d41718db21b5c1f886d482db08ac1c6416b86ce076a0b4c16f00020f1c10b822b06b105760b4815d0b7105a614382850b81058e36c81f50d450576148862e82b707b43604159878e0722037c0bf00dd05261a48347024a0c7a065c2ab0196))) (q (q (ReplayFast.packedGroup 5 0xbc40918335002a004c2d585a5086209ac01f827302ae04542cc8179016e099a010c4930b36003c2d1814b0b4e114c2c6823b04ea129426780b5049616a2007c00f0b520f8c22b83470276080a007c0210b4e11640074021892600bc2cd400f898e151c010859d0926166c01785a708a2016401e85a100fe0c142cf8303001e1632017c0590042167401e85a1007200bc2cf403d85920a8c08982fe805f08fc0a1802e8073124c2cd823f04ea113c010859d03260cf4151854703861682017c393060209c2010c021005e169c0a583050a8e0c2c2cf402f861a0c242a3833d0b3d0086010803d0a8e01b42cd815500ae0a9c2a3803908660c9c16980d506de01441ca83930b2e164c2d080970b1a013c12081d90cea05bc121802f012500f6193814b0b4e0dbc1ca8593007a06b42cd403d847e01ca010c0210a8e052c2d381a306de130c2378485099e01ac0a585a7089e0dbc08c8597064e163401e824106d2062c0a280db02de01a2010c039028201b42cd80210b2e014402a85a708e206bc06886ef0b250086036859b08b6055402c82ab004205bc02481c506ea0f1c03d80790122015e2a185a6804301b42cd803905a60fbc02b807d0b2606bc2d3858d0042068c12084890311015e036859b028200e4048809f0b4e118c0d7813500ad01b60a08039064e114411f811f05ed01ae2cd8143047e030a034c1f506ea165202cc2510b56156402c85a10872131c2a381930b3e0c0c034806d0b4e113c1c883b10992132c08084ab0b4a0a4c035406d80d2156402c85a10872052c1cf85470b26064c17884930b3e16ac19a859b060611242d2823f010a023a034c4f10b52067c2d480690b4e16a42ac80b50a8e01642d08307028206f41e68441017a088421c83910326167c2d580f504e21694035c2050b3501a600481b90369016621c8059098e151a02cc39d0752026408e84930b35015e0d2859280a7124c06c404585720012021c5bf0c5a18f4040863e805f0714069802f026d008e14d8022805300a4054404183fa074a017c05d04ba02bc017402384c6023401181730bc100fe03680cf0305008604381ed03aa0282004c0d700120072008c223050e0a142e240098042029401080430022010402281d1029e02fc0bd806f01e60022010c011004202fc0a780e901fe01a406f40218136004600880e3004200a4060803f05860224070814f002e014a01fc0110042038c0148133011100860908011814e053c02b802901ae008407c806b00b203a406480c7019a052c0998117007e0042043c5cf03aa172202bc14b06b6021c123814f01ae03a42368057014e00840ee847300d6) (ReplayFast.packedGroup 4 0x684014402f867600ae10c84930165005e10c82e309260614178854308b20bcc0938017003a02b4008803502d5005600a83d88053052c03880290161005e00b816c805310f40be400780820a62000c017034e01d406c82bb057a001c00040278cf6040c3324025800a03941a74007825a001a011c02b001e018c2a4400b802e06a40d380ab0016036402e8213005d00460dd80d9073e06aa003c12b025e016a001c003061e116424985c3069e048c09381290626080c19a840903f606f40bc8013002a052c1c680b706fe03b404a8029059a009c37b82c703a2001c0128167007e01940118173006e184a001c01108b20d3c0948127058e01dc04581db0006025407b401188b20d3c09c85c3039e124c196814b066a042c29f803d008600c41938323002218c2021c049064e0c8c02186408093012402580b9044a162a025c579064215ea024c58506421622021c3270646190c31884310c8900f6030804303220c9431a86390c7610c431540398096002402640378c2a18342a7809d0c2d00be15f8136804300fc0b8400f801e156400484930376003c0e78558801f014c01085470b1a00dc249859b0476050c00785a3018a00bc06e846f094a06fc22685aa805f0084249859b02860ab400785a309e20c942d484570326167c23485a70a86)) (q (ReplayFast.packedGroup 3 0xec01383150ccd0026376830508b2001c0028025068e170c001840d02fe008c00b868d0d2a199416e829c800b124c00480050031005610080830029005e00380170d25006607880e680170e04005401780060bc2006c007002e0744077801b003200e4016800c8033005c0ff400d80be0cac19e80eb001a00ca00bc007060a0742003c185039e005c2a18155000a0534178800700320c4c18a8409008e082c010801e800f005c00380450572073c05d4007843201c4249802f071e004c2a18123029a0a6c01480ad000d00a60158493005e0e3c2a1814d05320a6c09183b508b2004c00b801908120b8418a80ad0116) (q (ReplayFast.packedGroup 1 0x170c1a78209024607dc0098299000e00040e9400788b20d3c09380ad0021000e004830508b2001c00286ed004a0d1c0e785c3000610340058197001e) (ReplayFast.packedGroup 0 0x800d003900060028067092611640e78003060a0ed400a800500e2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11085 : (runProg 5 (evenMask 217) (s11085,get4 s11085 0) p11085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  intro h48 h84 h86 h88 h98 h104 h106 h108 h112 h116 h118 h126
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u98 Z2573 98) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s11085 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z1327,Z3110,Z5429⟩,⟨(R u15 Z314 15),Z1512,Z3495,Z6906⟩,⟨Z671,Z2033,(R Z4186 u126 126),Z671⟩,⟨Z974,(R u118 (R u113 Z2733 113) 118),Z5016,Z974⟩⟩,⟨⟨(R u98 (R u65 Z68 65) 98),Z1394,(R Z3198 u54 54),Z5584⟩,⟨(R u88 Z382 88),(R u63 (R u15 Z1569 15) 63),Z3614,Z7106⟩,⟨(R u15 Z741 15),Z2250,Z4413,(R u15 Z741 15)⟩,⟨Z1129,(R u127 Z2846 127),(R Z5080 u86 86),Z1129⟩⟩,⟨⟨Z172,Z1414,(R u127 Z3257 127),Z5805⟩,⟨(R u106 Z500 106),Z1655,Z3823,Z7247⟩,⟨(R u15 Z763 15),(R u106 Z2392 106),Z4745,(R u15 Z763 15)⟩,⟨Z1262,(R u113 Z2940 113),(R Z5156 u126 126),Z1262⟩⟩,⟨⟨Z261,Z1492,Z3357,Z6290⟩,⟨Z594,(R u98 Z1848 98),Z3879,(R (R Z7724 u108 108) u116 116)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u113 Z2632 113),Z4919,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1298,(R u127 Z3049 127),(R Z5330 u86 86),Z1298⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1339,(R (R Z3121 u108 108) u116 116),Z5521⟩,⟨(R u79 Z331 79),Z1516,Z3515,Z6971⟩,⟨Z696,Z2042,(R Z4254 u86 86),Z696⟩,⟨(R Z995 u24 24),(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u126 126),Z5049,(R Z995 u24 24)⟩⟩,⟨⟨(R u1 Z91 1),Z1402,(R Z3203 u54 54),(R Z5662 u126 126)⟩,⟨Z406,(R u127 (R u79 Z1595 79) 127),Z3618,Z7177⟩,⟨(R u79 Z745 79),Z2319,(R Z4466 u126 126),(R u79 Z745 79)⟩,⟨(R u88 Z1158 88),(R u127 Z2852 127),(R Z5086 u86 86),(R u88 Z1158 88)⟩⟩,⟨⟨Z189,(R Z1441 u84 84),(R u63 Z3265 63),Z5966⟩,⟨(R u79 Z543 79),Z1796,Z3831,(R (R Z7389 u108 108) u116 116)⟩,⟨(R u79 Z786 79),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R (R Z4768 u84 84) u86 86),(R u79 Z786 79)⟩,⟨Z1285,(R u113 Z2956 113),(R (R Z5198 u84 84) u86 86),Z1285⟩⟩,⟨⟨Z275,Z1499,Z3399,Z6753⟩,⟨(R Z613 u108 108),Z1899,Z4002,(R Z613 u108 108)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R u113 Z2636 113),(R Z4926 u84 84),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1302,(R u127 Z3062 127),(R Z5363 u86 86),Z1302⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z1371,(R u63 Z3125 63),(R Z5541 u126 126)⟩,⟨(R u79 Z341 79),Z1520,Z3540,(R Z6989 u116 116)⟩,⟨Z717,(R u106 Z2168 106),(R Z4294 u86 86),Z717⟩,⟨(R Z1071 u86 86),Z2806,(R Z5064 u84 84),(R Z1071 u86 86)⟩⟩,⟨⟨(R u65 Z126 65),Z1406,(R u63 Z3238 63),Z5741⟩,⟨(R u65 Z446 65),(R Z1628 u24 24),Z3680,Z7216⟩,⟨(R u79 Z751 79),Z2358,(R Z4510 u126 126),(R u79 Z751 79)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z2883 u24 24) u54 54),Z5113,(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩⟩,⟨⟨(R Z193 u84 84),Z1452,(R u63 Z3271 63),Z6234⟩,⟨(R u79 Z555 79),(R Z1817 u97 97),Z3861,Z7584⟩,⟨(R u112 (R u79 Z791 79) 112),(R u49 Z2524 49),Z4824,(R u112 (R u79 Z791 79) 112)⟩,⟨Z1290,(R Z2990 u42 42),(R Z5211 u84 84),Z1290⟩⟩,⟨⟨(R Z294 u86 86),Z1503,Z3436,(R Z6822 u104 104)⟩,⟨(R Z617 u108 108),(R u118 Z1960 118),(R Z4126 u86 86),(R Z617 u108 108)⟩,⟨Z922,Z2665,(R Z4946 u86 86),Z922⟩,⟨Z1306,Z3085,(R Z5376 u86 86),Z1306⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1389,(R u63 Z3140 63),Z5549⟩,⟨Z353,(R (R Z1550 u86 86) u126 126),Z3589,Z7041⟩,⟨(R u15 Z727 15),(R (R Z2236 u108 108) u111 111),Z4338,(R u15 Z727 15)⟩,⟨Z1082,(R u127 Z2834 127),(R Z5076 u86 86),Z1082⟩⟩,⟨⟨Z159,Z1410,(R u127 Z3250 127),Z5774⟩,⟨(R Z483 u42 42),(R u88 Z1643 88),Z3763,(R Z7241 u104 104)⟩,⟨Z758,(R u106 Z2379 106),(R Z4550 u126 126),Z758⟩,⟨(R u88 (R Z1233 u84 84) 88),Z2912,Z5138,(R u88 (R Z1233 u84 84) 88)⟩⟩,⟨⟨(R u65 Z227 65),Z1481,(R u127 (R u112 Z3298 112) 127),Z6270⟩,⟨Z581,Z1828,Z3873,Z7642⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R Z4905 u86 86),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1294,(R (R Z3013 u114 114) u126 126),(R Z5266 u84 84),Z1294⟩⟩,⟨⟨Z300,Z1508,Z3465,(R Z6832 u104 104)⟩,⟨(R u79 Z645 79),(R u118 Z1970 118),Z4146,(R u79 Z645 79)⟩,⟨(R Z965 u84 84),Z2673,Z5006,(R Z965 u84 84)⟩,⟨Z1317,Z3095,(R Z5406 u86 86),Z1317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1333,(R (R Z3118 u108 108) u116 116),Z5462⟩,⟨(R u15 Z317 15),Z1513,Z3498,(R Z6912 u108 108)⟩,⟨Z688,Z2034,(R Z4194 u84 84),Z688⟩,⟨Z980,(R u113 Z2744 113),(R Z5020 u126 126),Z980⟩⟩,⟨⟨(R u65 Z69 65),Z1399,Z3200,(R Z5586 u126 126)⟩,⟨(R u88 Z385 88),(R u63 (R u15 Z1572 15) 63),Z3615,Z7107⟩,⟨(R u79 Z742 79),Z2251,Z4415,(R u79 Z742 79)⟩,⟨(R Z1153 u24 24),(R u127 Z2847 127),(R Z5082 u86 86),(R Z1153 u24 24)⟩⟩,⟨⟨Z178,Z1421,(R u127 Z3259 127),Z5855⟩,⟨(R u15 Z518 15),(R u106 (R u98 Z1749 98) 106),Z3828,(R (R Z7284 u108 108) u116 116)⟩,⟨(R u15 Z764 15),(R u63 (R u15 Z2417 15) 63),Z4749,(R u15 Z764 15)⟩,⟨Z1265,(R u113 Z2943 113),Z5181,Z1265⟩⟩,⟨⟨Z262,Z1494,Z3392,Z6719⟩,⟨Z605,(R (R (R Z1869 u104 104) u108 108) u116 116),Z3881,(R Z7726 u108 108)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u113 Z2633 113),(R Z4920 u126 126),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1299,(R u127 Z3050 127),(R Z5338 u86 86),Z1299⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1340,(R (R Z3122 u108 108) u116 116),(R Z5531 u126 126)⟩,⟨(R u79 Z334 79),Z1517,Z3528,(R Z6985 u104 104)⟩,⟨Z697,Z2043,(R Z4258 u86 86),Z697⟩,⟨(R Z996 u24 24),(R u118 (R (R Z2802 u86 86) u114 114) 118),(R Z5056 u126 126),(R Z996 u24 24)⟩⟩,⟨⟨(R u65 Z116 65),Z1403,(R u63 Z3232 63),Z5711⟩,⟨(R u1 Z414 1),(R u127 (R u79 Z1598 79) 127),Z3619,(R Z7183 u108 108)⟩,⟨(R u79 Z747 79),(R Z2345 u111 111),Z4470,(R u79 Z747 79)⟩,⟨Z1181,Z2859,(R (R Z5087 u86 86) u126 126),Z1181⟩⟩,⟨⟨(R Z190 u84 84),(R Z1442 u84 84),(R u63 Z3266 63),Z6038⟩,⟨(R u79 Z544 79),Z1799,Z3832,Z7423⟩,⟨(R u79 Z787 79),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z4775 u84 84),(R u79 Z787 79)⟩,⟨Z1286,(R u113 Z2958 113),(R (R Z5199 u84 84) u86 86),Z1286⟩⟩,⟨⟨Z277,Z1500,Z3417,(R Z6759 u108 108)⟩,⟨(R Z614 u108 108),(R Z1948 u54 54),Z4006,(R Z614 u108 108)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z2645 u116 116),(R Z4935 u84 84),(R (R Z914 u84 84) u114 114)⟩,⟨Z1303,(R u127 Z3063 127),(R Z5371 u86 86),Z1303⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1375,(R u63 Z3126 63),Z5542⟩,⟨(R u79 Z343 79),(R Z1547 u86 86),Z3553,(R (R Z7017 u104 104) u108 108)⟩,⟨Z718,(R u106 (R u98 Z2179 98) 106),(R (R Z4310 u86 86) u126 126),Z718⟩,⟨(R Z1072 u86 86),(R u63 Z2814 63),(R Z5073 u86 86),(R Z1072 u86 86)⟩⟩,⟨⟨(R u65 Z128 65),Z1407,(R u63 Z3241 63),(R Z5752 u126 126)⟩,⟨(R u65 Z449 65),Z1629,Z3686,Z7226⟩,⟨(R u79 Z752 79),Z2368,Z4522,(R u79 Z752 79)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z2884 u24 24),(R Z5114 u126 126),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩⟩,⟨⟨(R u65 Z221 65),Z1470,(R u63 Z3273 63),Z6242⟩,⟨(R u79 Z557 79),Z1818,Z3862,Z7587⟩,⟨(R u112 (R u79 Z793 79) 112),(R u113 Z2530 113),Z4859,(R u112 (R u79 Z793 79) 112)⟩,⟨Z1291,(R u106 Z2994 106),(R Z5224 u84 84),Z1291⟩⟩,⟨⟨(R Z297 u86 86),Z1504,Z3437,(R Z6824 u108 108)⟩,⟨(R u15 Z621 15),(R u118 (R u98 Z1967 98) 118),Z4130,(R u15 Z621 15)⟩,⟨Z940,Z2666,(R Z4950 u86 86),Z940⟩,⟨Z1307,Z3086,(R Z5379 u86 86),Z1307⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z1390,(R u127 Z3163 127),Z5557⟩,⟨(R Z374 u24 24),(R (R Z1552 u86 86) u126 126),Z3591,Z7042⟩,⟨(R u15 Z728 15),(R (R Z2237 u108 108) u111 111),Z4350,(R u15 Z728 15)⟩,⟨Z1084,(R u127 Z2837 127),(R Z5077 u86 86),Z1084⟩⟩,⟨⟨Z160,Z1411,(R u127 Z3252 127),(R Z5778 u126 126)⟩,⟨(R Z484 u42 42),(R u88 Z1646 88),Z3771,(R Z7243 u108 108)⟩,⟨(R u15 Z759 15),(R u112 (R u106 Z2385 106) 112),(R Z4551 u126 126),(R u15 Z759 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u49 Z2920 49),(R Z5147 u126 126),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩⟩,⟨⟨(R u65 Z232 65),Z1482,(R u127 (R u112 Z3300 112) 127),(R Z6274 u108 108)⟩,⟨Z589,Z1835,Z3874,(R Z7698 u104 104)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u49 Z2543 49),Z4910,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1295,(R u63 Z3024 63),(R Z5268 u84 84),Z1295⟩⟩,⟨⟨(R u15 Z305 15),Z1509,Z3488,(R Z6834 u108 108)⟩,⟨(R u79 Z646 79),Z2001,Z4158,(R u79 Z646 79)⟩,⟨(R Z966 u84 84),(R u118 (R u113 Z2727 113) 118),Z5010,(R Z966 u84 84)⟩,⟨Z1318,Z3096,(R Z5415 u86 86),Z1318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1334,(R Z3119 u116 116),(R Z5463 u126 126)⟩,⟨(R u15 Z320 15),Z1514,Z3510,Z6921⟩,⟨Z694,Z2037,(R Z4210 u84 84),Z694⟩,⟨Z985,(R u118 Z2782 118),Z5042,Z985⟩⟩,⟨⟨(R u98 (R u65 Z70 65) 98),Z1400,(R Z3201 u54 54),(R Z5607 u126 126)⟩,⟨(R u88 Z391 88),(R u63 (R u15 Z1573 15) 63),Z3616,Z7117⟩,⟨(R u79 Z743 79),Z2252,Z4426,(R u79 Z743 79)⟩,⟨(R Z1154 u24 24),(R u127 Z2849 127),(R Z5083 u86 86),(R Z1154 u24 24)⟩⟩,⟨⟨Z185,Z1424,(R u127 (R Z3263 u111 111) 127),(R Z5862 u126 126)⟩,⟨(R u15 Z519 15),(R u106 (R u98 Z1753 98) 106),Z3829,Z7296⟩,⟨(R u15 Z766 15),(R u63 (R u15 Z2421 15) 63),(R Z4751 u84 84),(R u15 Z766 15)⟩,⟨Z1282,(R u113 Z2947 113),(R Z5192 u126 126),Z1282⟩⟩,⟨⟨Z263,Z1495,Z3395,(R Z6726 u108 108)⟩,⟨Z608,Z1871,Z3978,Z7729⟩,⟨Z888,(R u113 Z2634 113),(R (R Z4921 u84 84) u86 86),Z888⟩,⟨Z1300,(R u127 Z3051 127),(R (R Z5339 u86 86) u126 126),Z1300⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1366,(R (R Z3123 u108 108) u116 116),Z5532⟩,⟨(R u79 Z335 79),Z1518,Z3536,(R Z6987 u108 108)⟩,⟨Z705,Z2049,(R Z4266 u86 86),Z705⟩,⟨Z1025,(R (R u118 (R (R Z2804 u86 86) u114 114) 118) u126 126),(R (R Z5057 u84 84) u86 86),Z1025⟩⟩,⟨⟨(R u65 Z117 65),Z1404,(R u63 Z3233 63),Z5715⟩,⟨(R u1 Z415 1),(R u127 (R u79 Z1599 79) 127),Z3620,Z7191⟩,⟨(R u79 Z748 79),Z2348,Z4482,(R u79 Z748 79)⟩,⟨(R u88 Z1216 88),(R Z2880 u54 54),Z5103,(R u88 Z1216 88)⟩⟩,⟨⟨(R Z191 u84 84),(R Z1445 u84 84),(R u63 Z3268 63),Z6106⟩,⟨(R u79 Z545 79),(R Z1812 u97 97),Z3847,(R Z7439 u108 108)⟩,⟨(R u112 (R u79 Z788 79) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z4789 u86 86),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1287,Z2965,(R (R Z5205 u84 84) u86 86),Z1287⟩⟩,⟨⟨Z284,Z1501,Z3418,Z6768⟩,⟨(R Z615 u108 108),(R u118 (R u98 Z1956 98) 118),(R Z4046 u126 126),(R Z615 u108 108)⟩,⟨(R (R Z915 u86 86) u114 114),Z2654,(R Z4941 u86 86),(R (R Z915 u86 86) u114 114)⟩,⟨Z1304,Z3068,(R (R Z5372 u86 86) u126 126),Z1304⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1376,(R u63 Z3127 63),Z5543⟩,⟨(R u79 Z344 79),(R (R Z1548 u86 86) u126 126),Z3575,(R (R Z7028 u108 108) u116 116)⟩,⟨Z719,(R u106 (R u98 Z2180 98) 106),Z4326,Z719⟩,⟨(R Z1074 u86 86),(R u63 Z2815 63),(R Z5074 u86 86),(R Z1074 u86 86)⟩⟩,⟨⟨(R u65 Z130 65),Z1408,(R u127 Z3248 127),Z5755⟩,⟨(R u65 Z452 65),(R Z1630 u24 24),Z3739,Z7227⟩,⟨(R u79 Z754 79),(R u112 (R u106 Z2375 106) 112),Z4534,(R u79 Z754 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u118 (R u88 Z2889 88) 118),Z5127,(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩⟩,⟨⟨(R u65 Z225 65),Z1471,(R u127 Z3295 127),Z6246⟩,⟨Z565,Z1824,Z3863,(R Z7638 u108 108)⟩,⟨(R u112 (R u79 Z794 79) 112),(R u113 Z2534 113),Z4862,(R u112 (R u79 Z794 79) 112)⟩,⟨Z1292,Z2995,(R Z5233 u84 84),Z1292⟩⟩,⟨⟨(R Z298 u86 86),Z1506,Z3456,(R Z6826 u116 116)⟩,⟨(R u15 Z622 15),(R u98 Z1968 98),Z4138,(R u15 Z622 15)⟩,⟨Z961,Z2667,Z4968,Z961⟩,⟨Z1308,Z3087,(R Z5380 u86 86),Z1308⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1392,(R u127 Z3165 127),Z5564⟩,⟨(R Z377 u24 24),Z1553,Z3594,Z7052⟩,⟨(R u15 Z732 15),(R (R Z2238 u108 108) u111 111),(R Z4366 u126 126),(R u15 Z732 15)⟩,⟨Z1093,(R u127 Z2840 127),(R Z5078 u86 86),Z1093⟩⟩,⟨⟨Z161,Z1412,(R u127 Z3253 127),Z5781⟩,⟨(R u106 Z489 106),(R u88 Z1647 88),Z3793,Z7244⟩,⟨(R u15 Z760 15),(R u112 (R u106 Z2387 106) 112),(R Z4735 u86 86),(R u15 Z760 15)⟩,⟨Z1259,(R u49 Z2921 49),Z5148,Z1259⟩⟩,⟨⟨(R u65 Z237 65),Z1490,Z3320,Z6278⟩,⟨Z590,Z1837,Z3875,(R Z7702 u116 116)⟩,⟨(R u113 (R u65 Z847 65) 113),(R u49 Z2545 49),Z4911,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1296,(R u63 Z3025 63),(R Z5327 u86 86),Z1296⟩⟩,⟨⟨(R u15 Z308 15),Z1510,Z3489,(R Z6836 u116 116)⟩,⟨(R u79 Z647 79),(R (R Z2027 u104 104) u111 111),Z4170,(R u79 Z647 79)⟩,⟨(R Z967 u84 84),(R u118 (R u113 Z2731 113) 118),(R Z5011 u126 126),(R Z967 u84 84)⟩,⟨Z1321,Z3097,(R (R Z5417 u86 86) u126 126),Z1321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1338,(R Z3120 u108 108),Z5509⟩,⟨(R u79 Z328 79),Z1515,Z3512,(R Z6941 u108 108)⟩,⟨Z695,Z2040,(R (R Z4250 u84 84) u126 126),Z695⟩,⟨Z986,(R (R u118 (R Z2800 u114 114) 118) u126 126),(R Z5046 u126 126),Z986⟩⟩,⟨⟨(R u98 (R u65 Z71 65) 98),Z1401,(R Z3202 u54 54),Z5661⟩,⟨(R Z401 u104 104),(R u127 (R u79 Z1589 79) 127),Z3617,Z7127⟩,⟨(R u79 Z744 79),Z2262,Z4450,(R u79 Z744 79)⟩,⟨(R u88 Z1156 88),(R u127 Z2850 127),(R Z5085 u86 86),(R u88 Z1156 88)⟩⟩,⟨⟨(R Z188 u84 84),Z1432,Z3264,Z5891⟩,⟨(R u79 Z539 79),(R (R u98 (R Z1761 u97 97) 98) u114 114),Z3830,(R Z7350 u116 116)⟩,⟨(R u79 Z785 79),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R Z4752 u86 86),(R u79 Z785 79)⟩,⟨Z1283,(R u113 Z2953 113),(R (R Z5197 u84 84) u86 86),Z1283⟩⟩,⟨⟨Z267,Z1497,Z3397,(R Z6743 u108 108)⟩,⟨Z612,Z1873,Z3990,(R Z7731 u116 116)⟩,⟨Z889,(R u113 Z2635 113),(R Z4923 u84 84),Z889⟩,⟨Z1301,(R u127 Z3057 127),(R Z5352 u86 86),Z1301⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1370,Z3124,Z5540⟩,⟨(R u79 Z340 79),Z1519,Z3538,Z6988⟩,⟨Z714,(R u106 (R u98 Z2167 98) 106),(R Z4270 u86 86),Z714⟩,⟨(R Z1070 u86 86),(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u126 126),(R Z5063 u84 84),(R Z1070 u86 86)⟩⟩,⟨⟨(R u65 Z118 65),Z1405,(R u63 Z3234 63),(R Z5716 u126 126)⟩,⟨(R u65 Z440 65),Z1606,Z3677,(R Z7197 u108 108)⟩,⟨(R u79 Z749 79),Z2356,Z4494,(R u79 Z749 79)⟩,⟨(R u88 Z1217 88),(R (R Z2881 u24 24) u54 54),Z5104,(R u88 Z1217 88)⟩⟩,⟨⟨(R Z192 u84 84),(R Z1446 u84 84),(R u63 Z3269 63),Z6170⟩,⟨(R u79 Z550 79),(R Z1814 u97 97),Z3860,(R Z7441 u116 116)⟩,⟨(R u79 Z789 79),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),Z4816,(R u79 Z789 79)⟩,⟨Z1288,(R Z2989 u42 42),(R (R Z5206 u84 84) u86 86),Z1288⟩⟩,⟨⟨Z288,Z1502,Z3434,(R Z6774 u108 108)⟩,⟨(R Z616 u108 108),(R u98 Z1957 98),(R Z4122 u84 84),(R Z616 u108 108)⟩,⟨Z917,Z2664,(R Z4942 u86 86),Z917⟩,⟨Z1305,Z3071,(R Z5373 u86 86),Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1382,(R u63 Z3128 63),Z5546⟩,⟨(R u79 Z346 79),(R Z1549 u126 126),Z3578,Z7040⟩,⟨(R u15 Z726 15),(R u106 Z2181 106),Z4334,(R u15 Z726 15)⟩,⟨Z1081,(R u63 Z2826 63),(R Z5075 u86 86),Z1081⟩⟩,⟨⟨Z158,Z1409,(R u127 Z3249 127),Z5759⟩,⟨Z459,(R Z1631 u24 24),Z3756,Z7237⟩,⟨(R (R u79 Z757 79) u111 111),(R u112 Z2376 112),Z4542,(R (R u79 Z757 79) u111 111)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R u118 (R u88 Z2900 88) 118),(R Z5137 u126 126),(R u88 (R Z1232 u86 86) 88)⟩⟩,⟨⟨(R u65 Z226 65),Z1480,(R u127 (R u112 Z3296 112) 127),Z6250⟩,⟨Z579,Z1825,Z3866,(R Z7640 u116 116)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u113 Z2536 113),Z4892,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1293,(R u106 Z3007 106),(R Z5258 u84 84),Z1293⟩⟩,⟨⟨(R Z299 u86 86),Z1507,Z3458,Z6830⟩,⟨(R u15 Z634 15),(R u118 (R u98 Z1969 98) 118),Z4142,(R u15 Z634 15)⟩,⟨(R Z964 u84 84),Z2670,Z5002,(R Z964 u84 84)⟩,⟨Z1315,Z3091,(R (R Z5381 u86 86) u126 126),Z1315⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1393,(R u127 Z3166 127),Z5579⟩,⟨(R Z378 u24 24),(R u63 (R u15 Z1563 15) 63),Z3595,Z7096⟩,⟨(R u15 Z735 15),(R (R Z2240 u108 108) u111 111),Z4374,(R u15 Z735 15)⟩,⟨(R (R Z1100 u24 24) u54 54),(R u127 Z2841 127),(R Z5079 u86 86),(R (R Z1100 u24 24) u54 54)⟩⟩,⟨⟨Z167,Z1413,(R u127 Z3254 127),(R Z5788 u126 126)⟩,⟨(R u106 Z498 106),(R u88 Z1649 88),Z3794,(R Z7245 u116 116)⟩,⟨(R u15 Z761 15),(R u112 Z2389 112),Z4741,(R u15 Z761 15)⟩,⟨Z1260,(R u49 Z2932 49),Z5155,Z1260⟩⟩,⟨⟨Z247,Z1491,Z3325,(R Z6282 u116 116)⟩,⟨Z591,Z1838,Z3878,(R (R Z7715 u104 104) u116 116)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u49 Z2598 49),Z4915,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1297,(R u127 Z3045 127),(R Z5329 u86 86),Z1297⟩⟩,⟨⟨(R u15 Z309 15),Z1511,Z3493,(R (R Z6875 u108 108) u116 116)⟩,⟨(R u79 Z660 79),(R (R Z2028 u104 104) u111 111),Z4178,(R u79 Z660 79)⟩,⟨Z973,(R u118 (R u113 Z2732 113) 118),Z5012,Z973⟩,⟨Z1326,Z3101,Z5418,Z1326⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11085 ok11085)
