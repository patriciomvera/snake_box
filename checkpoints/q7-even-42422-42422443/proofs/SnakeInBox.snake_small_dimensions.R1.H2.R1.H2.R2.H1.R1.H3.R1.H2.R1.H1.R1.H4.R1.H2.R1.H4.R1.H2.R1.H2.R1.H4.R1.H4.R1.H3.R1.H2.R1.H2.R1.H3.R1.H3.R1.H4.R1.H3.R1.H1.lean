import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s26684 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878304194132918326) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 1080969475899523126) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712273) (lf 115455096930372) (lf 1712273) (lf 1712273)) (node (lf 2105535) (lf 747687701318516772) (lf 2105535) (lf 2105535))) (node (node (lf 1812045835) (lf 864770297587499024) (lf 1812045835) (lf 1812045835)) (node (lf 133603213631667) (lf 74773166587912) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827035) (lf 801722106659618824) (lf 1827035) (lf 1827035)) (node (lf 3309863) (lf 8117504231320823922724) (lf 3309863) (lf 3309863))) (node (node (lf 5570224147) (lf 102265856147480) (lf 5570224147) (lf 5570224147)) (node (lf 138001394393243) (lf 122609506353232) (lf 138001394393243) (lf 138001394393243)) (node (lf 197920146923620) (lf 81373256089612) (lf 197920146923620) (lf 197920146923620)) (node (lf 3277149) (lf 101159633616944) (lf 3277149) (lf 3277149))) (node (node (lf 270363) (lf 9298023790048298139676) (lf 270363) (lf 270363)) (node (lf 12027736546106338197510) (lf 1044957720505810986) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13724936103172250681444) (lf 1098969578476568614) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 107212048367632) (lf 936849882932084792) (lf 107212048367632) (lf 107212048367632)))) (node (node (node (lf 1335431) (lf 131954483085370) (lf 1335431) (lf 1335431)) (node (lf 128105521160329) (lf 1135009369001230394) (lf 128105521160329) (lf 128105521160329)) (node (lf 14832787605) (lf 936857580520210502) (lf 14832787605) (lf 14832787605)) (node (lf 8658034785) (lf 828752495148138532) (lf 8658034785) (lf 8658034785))) (node (node (lf 15944059559947) (lf 819747500822282256) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852204069) (lf 81373256474636) (lf 7852204069) (lf 7852204069)) (node (lf 1925349) (lf 738665112927502344) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 91264028901414) (lf 3359031) (lf 3359031))) (node (node (lf 5838675991) (lf 1135007169977434136) (lf 5838675991) (lf 5838675991)) (node (lf 8389107741) (lf 860285396368900132) (lf 8389107741) (lf 8389107741)) (node (lf 16846250187) (lf 801717702841729036) (lf 16846250187) (lf 16846250187)) (node (lf 3309929) (lf 108856349327408) (lf 3309929) (lf 3309929))) (node (node (lf 1564827) (lf 131953073651758) (lf 1564827) (lf 1564827)) (node (lf 127557309087880) (lf 860288695843356722) (lf 127557309087880) (lf 127557309087880)) (node (lf 13872496543863466164280) (lf 120956211920944) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 10939531288) (lf 1098979471933669432) (lf 10939531288) (lf 10939531288)))) (node (node (node (lf 10000375941) (lf 1135014321366990912) (lf 10000375941) (lf 10000375941)) (node (lf 12684976293) (lf 138546787385430) (lf 12684976293) (lf 12684976293)) (node (lf 121510733439179) (lf 945870277333106768) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293449) (lf 8560090981101837107236) (lf 3293449) (lf 3293449))) (node (node (lf 5301739535) (lf 819734305072136208) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 936825694683004940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258181) (lf 1098953083654111240) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 990883183661187110) (lf 3547567) (lf 3547567))) (node (node (lf 10537361547) (lf 1135026961187029016) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 1004418176631062564) (lf 1564859) (lf 1564859)) (node (lf 16040943823) (lf 7674692288364302270476) (lf 16040943823) (lf 16040943823)) (node (lf 3506553) (lf 1098999263142838320) (lf 3506553) (lf 3506553))) (node (node (lf 6509830161) (lf 105564391538752) (lf 6509830161) (lf 6509830161)) (node (lf 14832722061) (lf 1004406083345154104) (lf 14832722061) (lf 14832722061)) (node (lf 9298289549712696230074) (lf 945857086750343224) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 107212853395484) (lf 1044938474891575356) (lf 107212853395484) (lf 107212853395484)))) (node (node (node (lf 13356032135) (lf 1135026963804553306) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 1004379691844468744) (lf 131403384938639) (lf 131403384938639)) (node (lf 1567320846489067548) (lf 127550597431391) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3440925) (lf 9002857874867945439268) (lf 3440925) (lf 3440925))) (node (node (lf 44531361882121) (lf 131951059795984) (lf 44531361882121) (lf 44531361882121)) (node (lf 105565532897448) (lf 12819005488) (lf 105565532897448) (lf 105565532897448)) (node (lf 7047274535) (lf 8117414143935113560072) (lf 7047274535) (lf 7047274535)) (node (lf 3457359) (lf 828755794488393770) (lf 3457359) (lf 3457359))) (node (node (lf 85837127663781805736280076) (lf 1134999475544096796) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 1004411579695415334) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852679219) (lf 801730903557947428) (lf 7852679219) (lf 7852679219)) (node (lf 107212047581200) (lf 1098976173398458418) (lf 107212047581200) (lf 107212047581200))) (node (node (lf 11342749829) (lf 6863008546213539004462) (lf 11342749829) (lf 11342749829)) (node (lf 8781650092566125297862) (lf 1004411581171810364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153060609606975708) (lf 127553281785924) (lf 1153060609606975708) (lf 1153060609606975708)) (node (lf 13087604822) (lf 127550597431364) (lf 13087604822) (lf 13087604822))))) (node (node (node (node (lf 548869) (lf 107214598307894) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 131953609932854) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12470512453668972421186) (lf 127556167467076) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2056383) (lf 7674593222366639472676) (lf 2056383) (lf 2056383))) (node (node (lf 5033517067) (lf 1134986279256260624) (lf 5033517067) (lf 5033517067)) (node (lf 1089973376620322978) (lf 936823495659749384) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12986944728738600452128) (lf 936830095480979464) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309867) (lf 8560235096289913225252) (lf 3309867) (lf 3309867))) (node (node (lf 10403094675) (lf 16107503640) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 127556167827560) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638241449) (lf 936830095749414924) (lf 15638241449) (lf 15638241449)) (node (lf 3440993) (lf 990893079265738800) (lf 3440993) (lf 3440993))) (node (node (lf 221199) (lf 1080983767806066716) (lf 221199) (lf 221199)) (node (lf 15503777927) (lf 122607492284464) (lf 15503777927) (lf 15503777927)) (node (lf 2023543) (lf 846770198366617642) (lf 2023543) (lf 2023543)) (node (lf 107212852920344) (lf 1098979471933341752) (lf 107212852920344) (lf 107212852920344)))) (node (node (node (lf 1597587) (lf 1135014320964337722) (lf 1597587) (lf 1597587)) (node (lf 1044936279962468488) (lf 1080983770221985856) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 2007189) (lf 108858899685446) (lf 2007189) (lf 2007189)) (node (lf 17249050817) (lf 909817289648767012) (lf 17249050817) (lf 17249050817))) (node (node (lf 1206980094170578948) (lf 131952670801936) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1499191) (lf 1004393985764278284) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 6936741458422261956616) (lf 1925351) (lf 1925351)) (node (lf 3522871) (lf 6936777503711955402790) (lf 3522871) (lf 3522871))) (node (node (lf 100065692762246) (lf 1135009369000722456) (lf 100065692762246) (lf 100065692762246)) (node (lf 12685107357) (lf 1004403882979688484) (lf 12685107357) (lf 12685107357)) (node (lf 1639378441399517284) (lf 1044912086343614476) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3195245) (lf 127550328700976) (lf 3195245) (lf 3195245))) (node (node (lf 1564815) (lf 100066833203254) (lf 1564815) (lf 1564815)) (node (lf 12175256455500754599946) (lf 105015306387506) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8389615707) (lf 828760197903614002) (lf 8389615707) (lf 8389615707)) (node (lf 13087211544) (lf 103361341325372) (lf 13087211544) (lf 13087211544)))) (node (node (node (lf 1105927) (lf 131955221356622) (lf 1105927) (lf 1105927)) (node (lf 12617859236) (lf 119854821277786) (lf 12617859236) (lf 12617859236)) (node (lf 9224371956933029675210) (lf 114356457824336) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 7305739405685070168100) (lf 3244301) (lf 3244301))) (node (node (lf 13892722831) (lf 1080966174814453776) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 1044940126306500620) (lf 1515577) (lf 1515577)) (node (lf 7315693605) (lf 8117369107938839773192) (lf 7315693605) (lf 7315693605)) (node (lf 3260741) (lf 7674737338654227218470) (lf 3260741) (lf 3260741))) (node (node (lf 14698111123) (lf 16107110424) (lf 14698111123) (lf 14698111123)) (node (lf 35738222010417) (lf 1044940127917113380) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040714415) (lf 936825693676273676) (lf 16040714415) (lf 16040714415)) (node (lf 3375485) (lf 6936804531906789441586) (lf 3375485) (lf 3375485))) (node (node (lf 12953329809) (lf 113260972933198) (lf 12953329809) (lf 12953329809)) (node (lf 13960298636) (lf 1004411580903374904) (lf 13960298636) (lf 13960298636)) (node (lf 68727329366109) (lf 1098979474081218616) (lf 68727329366109) (lf 68727329366109)) (node (lf 131952335355932) (lf 990900775847247940) (lf 131952335355932) (lf 131952335355932)))) (node (node (node (lf 9739988966106397196292) (lf 13087211616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1071961176664227982) (lf 738665112055087112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353243) (lf 134148204101727) (lf 16980353243) (lf 16980353243)) (node (lf 3408159) (lf 990882084149559332) (lf 3408159) (lf 3408159))) (node (node (lf 82209907356971112272592904) (lf 1135039057157390352) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 105565532897448) (lf 101165002383416) (lf 105565532897448) (lf 105565532897448)) (node (lf 15638257831) (lf 936823494653018120) (lf 15638257831) (lf 15638257831)) (node (lf 3162451) (lf 936842186350690346) (lf 3162451) (lf 3162451))) (node (node (lf 103914386186389) (lf 9297978754052024352796) (lf 103914386186389) (lf 103914386186389)) (node (lf 680003) (lf 122606687453222) (lf 680003) (lf 680003)) (node (lf 16443662547) (lf 891802896105521188) (lf 16443662547) (lf 16443662547)) (node (lf 107213659176976) (lf 9002947954557074407474) (lf 107213659176976) (lf 107213659176976))) (node (node (lf 56628540203047) (lf 819750797746552878) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092016033906830) (lf 105015977803836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1139548161054572732) (lf 108861584146502) (lf 1139548161054572732) (lf 1139548161054572732)) (node (lf 16107503779) (lf 990906274479308880) (lf 16107503779) (lf 16107503779))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864793393975787578) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 1080969476167958586) (lf 92919941079177) (lf 92919941079177)) (node (lf 16309248211) (lf 12818677828) (lf 16309248211) (lf 16309248211)) (node (lf 1958111) (lf 765702101170208804) (lf 1958111) (lf 1958111))) (node (node (lf 13624254603) (lf 6862891436130552741904) (lf 13624254603) (lf 13624254603)) (node (lf 4094107699) (lf 1044909887320743944) (lf 4094107699) (lf 4094107699)) (node (lf 843877) (lf 738665108900970504) (lf 843877) (lf 843877)) (node (lf 3211569) (lf 9003001990056021557284) (lf 3211569) (lf 3211569))) (node (node (lf 12013756563) (lf 864786790262095896) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 14966489196) (lf 1548349) (lf 1548349)) (node (lf 7449976939) (lf 6567779557548658819084) (lf 7449976939) (lf 7449976939)) (node (lf 3539297) (lf 103358656905264) (lf 3539297) (lf 3539297))) (node (node (lf 86441664369572614215221262) (lf 1134992876326617116) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14027382921) (lf 122608163455024) (lf 14027382921) (lf 14027382921)) (node (lf 7986667575) (lf 93468421357610) (lf 7986667575) (lf 7986667575)) (node (lf 102265520603160) (lf 8560226100085774745656) (lf 102265520603160) (lf 102265520603160)))) (node (node (node (lf 2483101701) (lf 981891934036115520) (lf 2483101701) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 1135012667535917120) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 47834326425623) (lf 936859779543466058) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 1044925280483147812) (lf 3187075) (lf 3187075))) (node (node (lf 1155211) (lf 6862972500923845558288) (lf 1155211) (lf 1155211)) (node (lf 93696104730989123407757334) (lf 1004400582834143244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925315) (lf 801715503818473480) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 828753595465138214) (lf 3506491) (lf 3506491))) (node (node (lf 1261038683667218440) (lf 1135012667535654936) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 139101174472861) (lf 122606552907812) (lf 139101174472861) (lf 139101174472861)) (node (lf 200119438647396) (lf 801717704049704972) (lf 200119438647396) (lf 200119438647396)) (node (lf 3285391) (lf 990900775847247920) (lf 3285391) (lf 3285391))) (node (node (lf 2214830105) (lf 981886984623177786) (lf 2214830105) (lf 2214830105)) (node (lf 15772278987) (lf 1004418177570586674) (lf 15772278987) (lf 15772278987)) (node (lf 16980599019) (lf 1044932980017791026) (lf 16980599019) (lf 16980599019)) (node (lf 107213659275292) (lf 9002920938456868274236) (lf 107213659275292) (lf 107213659275292)))) (node (node (node (lf 4765048839) (lf 10939531350) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 1135026961187274842) (lf 1433647) (lf 1433647)) (node (lf 9224371956382669815962) (lf 122609640243282) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457297) (lf 8560118002699601379364) (lf 3457297) (lf 3457297))) (node (node (lf 13892706439) (lf 1080969473349386256) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558553) (lf 1098955282677751820) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443580645) (lf 828737102790721544) (lf 16443580645) (lf 16443580645)) (node (lf 3211591) (lf 801734195516145706) (lf 3211591) (lf 3211591))) (node (node (lf 8043618171440365453450) (lf 819747501627588636) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268019740704) (lf 1098983323445657636) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1153054011731804368) (lf 8560181039900245147660) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3506557) (lf 9002839868166017318962) (lf 3506557) (lf 3506557))) (node (node (lf 352291) (lf 138549740404822) (lf 352291) (lf 352291)) (node (lf 44535523139655) (lf 1044940129259290680) (lf 44535523139655) (lf 44535523139655)) (node (lf 114852675792889672658288700) (lf 945859285773598780) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 1134996726765027356) (lf 111057922768964) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 92918464454791) (lf 16107724920) (lf 92918464454791) (lf 92918464454791)) (node (lf 167130062790702) (lf 1004396184519131144) (lf 167130062790702) (lf 167130062790702)) (node (lf 1810589) (lf 6272523563778688778248) (lf 1810589) (lf 1810589)) (node (lf 3178789) (lf 7674737337554715590692) (lf 3178789) (lf 3178789))) (node (node (lf 114908697043081) (lf 864776894657298456) (lf 114908697043081) (lf 114908697043081)) (node (lf 94905178124558541550665770) (lf 122608164175932) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16577781927) (lf 936823496532164616) (lf 16577781927) (lf 16577781927)) (node (lf 3293523) (lf 828760191729549360) (lf 3293523) (lf 3293523))) (node (node (lf 103914386137229) (lf 837755299040804892) (lf 103914386137229) (lf 103914386137229)) (node (lf 178127595151426) (lf 1004400584847409194) (lf 178127595151426) (lf 178127595151426)) (node (lf 16846315731) (lf 1044925283436396580) (lf 16846315731) (lf 16846315731)) (node (lf 878307490117713936) (lf 1098976173398786098) (lf 878307490117713936) (lf 878307490117713936))) (node (node (lf 10847144912192639614982) (lf 864786794020339758) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 184723389923344) (lf 108864469516356) (lf 184723389923344) (lf 184723389923344)) (node (lf 1007735) (lf 114359142285392) (lf 1007735) (lf 1007735)) (node (lf 138549740724348) (lf 1044956067077619804) (lf 138549740724348) (lf 138549740724348))))) (node (node (node (node (lf 1335429) (lf 981891933633462330) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 131953878368314) (lf 128104447402121) (lf 128104447402121)) (node (lf 1089990970752647314) (lf 134148203995204) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2105473) (lf 8560054952304818077732) (lf 2105473) (lf 2105473))) (node (node (lf 13624369291) (lf 1080949682139791376) (lf 13624369291) (lf 13624369291)) (node (lf 7852236851) (lf 122604674187272) (lf 7852236851) (lf 7852236851)) (node (lf 942187) (lf 738665110243147784) (lf 942187) (lf 942187)) (node (lf 3162419) (lf 6789167522324991524902) (lf 3162419) (lf 3162419))) (node (node (lf 10537312389) (lf 100061329932312) (lf 10537312389) (lf 10537312389)) (node (lf 68723570860061) (lf 860280998322323492) (lf 68723570860061) (lf 68723570860061)) (node (lf 7181262891) (lf 7748371178268217606156) (lf 7181262891) (lf 7181262891)) (node (lf 3342691) (lf 990895278289027120) (lf 3342691) (lf 3342691))) (node (node (lf 1564833) (lf 819750800967778350) (lf 1564833) (lf 1564833)) (node (lf 1908945) (lf 122610311200816) (lf 1908945) (lf 1908945)) (node (lf 66528440393833) (lf 103364025614384) (lf 66528440393833) (lf 66528440393833)) (node (lf 113262784528408) (lf 990893080339775544) (lf 113262784528408) (lf 113262784528408)))) (node (node (node (lf 4630814725) (lf 131954483134528) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 131955220742222) (lf 15772016811) (lf 15772016811)) (node (lf 51133398278219) (lf 1004423676739420234) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293443) (lf 801730898189238308) (lf 3293443) (lf 3293443))) (node (node (lf 1187981) (lf 7084369458605781860368) (lf 1187981) (lf 1187981)) (node (lf 101717107859607) (lf 76972189843468) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929278100447367282850) (lf 891787497708060680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408193) (lf 7674692302657953431590) (lf 3408193) (lf 3408193))) (node (node (lf 3959660571) (lf 138546787303448) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 909832139095752740) (lf 516155) (lf 516155)) (node (lf 16175194347) (lf 8117396131735627300876) (lf 16175194347) (lf 16175194347)) (node (lf 3375481) (lf 1098992666072973360) (lf 3375481) (lf 3375481))) (node (node (lf 2214797329) (lf 1135009371954053178) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 122607492759602) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315707) (lf 101165002424376) (lf 16846315707) (lf 16846315707)) (node (lf 864780749122306076) (lf 9002947960054632546364) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 13355786375) (lf 119857706958938) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122137102) (lf 138554572243064) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 68725718605853) (lf 122610311331932) (lf 68725718605853) (lf 68725718605853)) (node (lf 3424537) (lf 7674692301558441803812) (lf 3424537) (lf 3424537))) (node (node (lf 26939175854093) (lf 131951059714064) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120705081) (lf 122606687780902) (lf 8120705081) (lf 8120705081)) (node (lf 1892455) (lf 9002839845076273135624) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 990885382684278826) (lf 3195211) (lf 3195211))) (node (node (lf 51131384569869) (lf 981877088213221404) (lf 51131384569869) (lf 51131384569869)) (node (lf 869299194305118368) (lf 860288695038050342) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1153054011731804368) (lf 1098955282677858316) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3408255) (lf 8560136024794692288562) (lf 3408255) (lf 3408255))) (node (node (lf 1400995) (lf 138549740404832) (lf 1400995) (lf 1400995)) (node (lf 114912858300615) (lf 1098983324787834936) (lf 114912858300615) (lf 114912858300615)) (node (lf 139105067049149) (lf 1098981673104474172) (lf 139105067049149) (lf 139105067049149)) (node (lf 107214867333178) (lf 115455969345604) (lf 107214867333178) (lf 107214867333178)))) (node (node (node (lf 11342585993) (lf 702640708586242064) (lf 11342585993) (lf 11342585993)) (node (lf 3959873587) (lf 860288693024784392) (lf 3959873587) (lf 3959873587)) (node (lf 794719) (lf 630578719186059272) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 7674755351953225105444) (lf 3326245) (lf 3326245))) (node (node (lf 936836693155233932) (lf 85769960259608) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103916399648923) (lf 108861584040006) (lf 103916399648923) (lf 103916399648923)) (node (lf 1621361843598311524) (lf 9003056017858387312648) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359067) (lf 990889780730806320) (lf 3359067) (lf 3359067))) (node (node (lf 8117414157133615939732) (lf 864776896133988380) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459221259480481796) (lf 122606955561002) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2007157) (lf 828753600833847334) (lf 2007157) (lf 2007157)) (node (lf 89619862126608) (lf 8560136028093227171896) (lf 89619862126608) (lf 89619862126608))) (node (node (lf 127005338443943) (lf 131953073061934) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027448465) (lf 111057050353732) (lf 14027448465) (lf 14027448465)) (node (lf 2105595) (lf 120956212052060) (lf 2105595) (lf 2105595)) (lf 107214061436974))))) (node (node (node (node (node (lf 90117) (lf 927848737836482614) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 864791192066850870) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174948497) (lf 122609640030276) (lf 16174948497) (lf 16174948497)) (node (lf 2056439) (lf 6789149506826970382372) (lf 2056439) (lf 2056439))) (node (node (lf 2885787659) (lf 79171279847440) (lf 2885787659) (lf 2885787659)) (node (lf 133602945163411) (lf 891817738707189768) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827023) (lf 828743704423890952) (lf 1827023) (lf 1827023)) (node (lf 3162411) (lf 8560226089090658467876) (lf 3162411) (lf 3162411))) (node (node (lf 5570256915) (lf 105564391079960) (lf 5570256915) (lf 5570256915)) (node (lf 102816351084699) (lf 122609640570962) (lf 102816351084699) (lf 102816351084699)) (node (lf 16175145191) (lf 828743704692326412) (lf 16175145191) (lf 16175145191)) (node (lf 3318163) (lf 891813885987192880) (lf 3318163) (lf 3318163))) (node (node (lf 270359) (lf 1080977170736201756) (lf 270359) (lf 270359)) (node (lf 12027736550504384708614) (lf 105014769844266) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980549875) (lf 93468420866090) (lf 16980549875) (lf 16980549875)) (node (lf 1134996725959720976) (lf 990893079265837112) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 1597575) (lf 102265521111098) (lf 1597575) (lf 1597575)) (node (lf 828755251310133384) (lf 1080977173152120896) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16443400341) (lf 990900776048754758) (lf 16443400341) (lf 16443400341)) (node (lf 8658034753) (lf 846766893926055972) (lf 8658034753) (lf 8658034753))) (node (node (lf 9887580933094851559428) (lf 837761899331797008) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7852236837) (lf 122605479755788) (lf 7852236837) (lf 7852236837)) (node (lf 1990885) (lf 9002749773083725561864) (lf 1990885) (lf 1990885)) (node (lf 3408183) (lf 891803990382477350) (lf 3408183) (lf 3408183))) (node (node (lf 5838921751) (lf 102261024309272) (lf 5838921751) (lf 5838921751)) (node (lf 12953559227) (lf 1004400584444756004) (lf 12953559227) (lf 12953559227)) (node (lf 16846250155) (lf 828739301008605196) (lf 16846250155) (lf 16846250155)) (node (lf 3342697) (lf 114354578554928) (lf 3342697) (lf 3342697))) (node (node (lf 1826971) (lf 95668786888750) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 1004403883919212594) (lf 1663051) (lf 1663051)) (node (lf 13872528070710259417144) (lf 127553281785904) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 13087014936) (lf 936852081955340348) (lf 13087014936) (lf 13087014936)))) (node (node (node (lf 11074117765) (lf 113260637192270) (lf 11074117765) (lf 11074117765)) (node (lf 11476967565) (lf 16107110486) (lf 11476967565) (lf 11476967565)) (node (lf 138003542139035) (lf 990906273606893648) (lf 138003542139035) (lf 138003542139035)) (node (lf 3326217) (lf 801730900873592868) (lf 3326217) (lf 3326217))) (node (node (lf 5301985295) (lf 9297978747454954586128) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 945832893937762316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258149) (lf 6789203534629336137736) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 1044926379994939430) (lf 3178821) (lf 3178821))) (node (node (lf 12550643867) (lf 16106913816) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 990896932388569124) (lf 1564855) (lf 1564855)) (node (lf 16040943791) (lf 8560136003903971360780) (lf 16040943791) (lf 16040943791)) (node (lf 3539321) (lf 127550597431344) (lf 3539321) (lf 3539321))) (node (node (lf 6510092321) (lf 1135012670488936512) (lf 6510092321) (lf 6510092321)) (node (lf 14832771213) (lf 105015709040696) (lf 14832771213) (lf 14832771213)) (node (lf 2072701) (lf 990893083024130104) (lf 2072701) (lf 2072701)) (node (lf 981874339434151964) (lf 9003056046445689634876) (lf 981874339434151964) (lf 981874339434151964)))) (node (node (node (lf 7305658333200028598407) (lf 16107462752) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855780147877691534) (lf 81372988039176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810651) (lf 127558314983528) (lf 1810651) (lf 1810651)) (node (lf 3490077) (lf 891802890871013412) (lf 3490077) (lf 3490077))) (node (node (lf 44533509398541) (lf 79172891050000) (lf 44533509398541) (lf 44533509398541)) (node (lf 105565532897448) (lf 14966489136) (lf 105565532897448) (lf 105565532897448)) (node (lf 6912794663) (lf 8560136001704948105224) (lf 6912794663) (lf 6912794663)) (node (lf 3490127) (lf 7674674290458467172394) (lf 3490127) (lf 3490127))) (node (node (lf 10478164998020038606860) (lf 1080959578549895196) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 565315) (lf 1004413778718703654) (lf 565315) (lf 565315)) (node (lf 7718199347) (lf 828752501322219556) (lf 7718199347) (lf 7718199347)) (node (lf 734172510832263184) (lf 8117459203021131530290) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 15369314469) (lf 7084369475098456277038) (lf 15369314469) (lf 15369314469)) (node (lf 8191291231262545068174) (lf 990896933999181884) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153060609606975676) (lf 9932996676) (lf 1153060609606975676) (lf 1153060609606975676)) (node (lf 119859855032410) (lf 1099005860212703300) (lf 119859855032410) (lf 119859855032410))))) (node (node (node (node (lf 90119) (lf 131953610481718) (lf 90119) (lf 90119)) (node (lf 8486322021408760414342) (lf 100063611977782) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12470404365078690807826) (lf 127550328922180) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2023663) (lf 747687705345048612) (lf 2023663) (lf 2023663))) (node (node (lf 9597722763) (lf 756690508969115664) (lf 9597722763) (lf 9597722763)) (node (lf 1089971177395601554) (lf 1004418174752014344) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12987084341976450695200) (lf 81372988145672) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326251) (lf 945846088949710884) (lf 3326251) (lf 3326251))) (node (node (lf 12013707411) (lf 11275272216) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 127558315311208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16175145129) (lf 81373256581132) (lf 16175145129) (lf 16175145129)) (node (lf 3473761) (lf 1044936275599491120) (lf 3473761) (lf 3473761))) (node (node (lf 778267) (lf 981870488727535644) (lf 778267) (lf 778267)) (node (lf 1035941177349128326) (lf 105015708942384) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121147495) (lf 93468421029930) (lf 8121147495) (lf 8121147495)) (node (lf 13087604760) (lf 7674737348549831868472) (lf 13087604760) (lf 13087604760)))) (node (node (node (lf 7158066364012550996100) (lf 927848738507571264) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279962452104) (lf 981890279936835648) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16443482261) (lf 122608834936902) (lf 16443482261) (lf 16443482261)) (node (lf 17248952513) (lf 936838887815643172) (lf 17248952513) (lf 17248952513))) (node (node (lf 1206980094371930116) (lf 92368641392656) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 31339772796967) (lf 1004396184787566604) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 765686708007419912) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 8117369124431514189862) (lf 3359035) (lf 3359035))) (node (node (lf 10330428900450345598984) (lf 105559559241752) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980091067) (lf 860290893927120932) (lf 16980091067) (lf 16980091067)) (node (lf 200118431989860) (lf 76973062094860) (lf 200118431989860) (lf 200118431989860)) (node (lf 3244397) (lf 7248314416) (lf 3244397) (lf 3244397))) (node (node (lf 1826959) (lf 131953610522678) (lf 1826959) (lf 1826959)) (node (lf 12175328513094792527882) (lf 122607492431922) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8389615675) (lf 846774596413128754) (lf 8389615675) (lf 8389615675)) (node (lf 138549404860440) (lf 1098981670956597308) (lf 138549404860440) (lf 138549404860440)))) (node (node (node (lf 2617319431) (lf 113262784872526) (lf 2617319431) (lf 2617319431)) (node (lf 11409850508) (lf 1135026961187078234) (lf 11409850508) (lf 11409850508)) (node (lf 8191345281055680184474) (lf 1098992666073096272) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293453) (lf 7674674287159932289060) (lf 3293453) (lf 3293453))) (node (node (lf 11745222795) (lf 837748703581650960) (lf 11745222795) (lf 11745222795)) (node (lf 4362543159) (lf 1044957718492545036) (lf 4362543159) (lf 4362543159)) (node (lf 7852564549) (lf 801715507710803976) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 891803992932794406) (lf 3293509) (lf 3293509))) (node (node (lf 12550627467) (lf 138554572242968) (lf 12550627467) (lf 12550627467)) (node (lf 96716463925156082222497824) (lf 1044957720103157796) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8855513644349823500462) (lf 1044912086343778316) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391869) (lf 828760192534904882) (lf 3391869) (lf 3391869))) (node (node (lf 105563922071696) (lf 1135020367070330958) (lf 105563922071696) (lf 105563922071696)) (node (lf 14765605004) (lf 1004413779926663224) (lf 14765605004) (lf 14765605004)) (node (lf 68727329366077) (lf 103364025679932) (lf 68727329366077) (lf 68727329366077)) (node (lf 131954482839580) (lf 108858899480644) (lf 131954482839580) (lf 131954482839580)))) (node (node (node (lf 9739988966106397196292) (lf 138549404860512) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8781505959233624260750) (lf 1004392885984198664) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832853149) (lf 134155384815724) (lf 14832853149) (lf 14832853149)) (node (lf 3440927) (lf 1044925280483311652) (lf 3440927) (lf 3440927))) (node (node (lf 82209907429036952849072140) (lf 1134986279257047056) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12886417576) (lf 105015709696056) (lf 12886417576) (lf 12886417576)) (node (lf 16040911047) (lf 990866690986770440) (lf 16040911047) (lf 16040911047)) (node (lf 3195219) (lf 1044928579018194986) (lf 3195219) (lf 3195219))) (node (node (lf 121508719730843) (lf 7084387479601361141788) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630403) (lf 1099000915765919782) (lf 1630403) (lf 1630403)) (node (lf 16443662515) (lf 909817294615035940) (lf 16443662515) (lf 16443662515)) (node (lf 878301992559493136) (lf 8560280139982768406578) (lf 878301992559493136) (lf 878301992559493136))) (node (node (lf 10846928735012479320070) (lf 1080966176827719726) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1712209) (lf 122608163848252) (lf 1712209) (lf 1712209)) (node (lf 1153060609204125884) (lf 111060607402058) (lf 1153060609204125884) (lf 1153060609204125884)) (node (lf 16107724968) (lf 9003002014245277368400) (lf 16107724968) (lf 16107724968))))) (node (node (node (node (lf 1106053) (lf 878307492936286266) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 9298023806540972556346) (lf 128104447402149) (lf 128104447402149)) (node (lf 14698569875) (lf 7248535620) (lf 14698569875) (lf 14698569875)) (node (lf 1958079) (lf 7453250307880231714852) (lf 1958079) (lf 1958079))) (node (node (lf 11476787339) (lf 7084252365015470014480) (lf 11476787339) (lf 11476787339)) (node (lf 3825623077) (lf 1044957718224109576) (lf 3825623077) (lf 3825623077)) (node (lf 876645) (lf 6567779555349635563528) (lf 876645) (lf 876645)) (node (lf 3244337) (lf 1044925280752042020) (lf 3244337) (lf 3244337))) (node (node (lf 14161436819) (lf 131953072652312) (lf 14161436819) (lf 14161436819)) (node (lf 4362575931) (lf 134153237594228) (lf 4362575931) (lf 4362575931)) (node (lf 8255283307) (lf 6789140486433576091660) (lf 8255283307) (lf 8255283307)) (node (lf 3162467) (lf 909830483788398640) (lf 3162467) (lf 3162467))) (node (node (lf 1319067) (lf 131951865298972) (lf 1319067) (lf 1319067)) (node (lf 1908935) (lf 12818350128) (lf 1908935) (lf 1908935)) (node (lf 16577880247) (lf 1098971777499824170) (lf 16577880247) (lf 16577880247)) (node (lf 107214866432024) (lf 936849884811231288) (lf 107214866432024) (lf 107214866432024)))) (node (node (node (lf 4630585349) (lf 105564055797824) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 131954281218112) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104422856248672278) (lf 945866978798223434) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195139) (lf 90167201628196) (lf 3195139) (lf 3195139))) (node (node (lf 9731940485) (lf 7084333429808762830864) (lf 9731940485) (lf 9731940485)) (node (lf 101717107957927) (lf 860288693293219852) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925283) (lf 828737101985349640) (lf 1925283) (lf 1925283)) (node (lf 3522875) (lf 7674674288259443916838) (lf 3522875) (lf 3522875))) (node (node (lf 10330428900450345598984) (lf 131955220398104) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980091037) (lf 891817740586237988) (lf 16980091037) (lf 16980091037)) (node (lf 1957999) (lf 9002812825677532119052) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 108858899480624) (lf 3482023) (lf 3482023))) (node (node (lf 2214830097) (lf 102265856458810) (lf 2214830097) (lf 2214830097)) (node (lf 13893197963) (lf 990896933328093234) (lf 13893197963) (lf 13893197963)) (node (lf 16980599003) (lf 97866467868722) (lf 16980599003) (lf 16980599003)) (node (lf 878301993364799516) (lf 8117504244514963456060) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 9597689991) (lf 16107462742) (lf 9597689991) (lf 9597689991)) (node (lf 26941189349415) (lf 16107110496) (lf 26941189349415) (lf 26941189349415)) (node (lf 1810525) (lf 1099000918718709842) (lf 1810525) (lf 1810525)) (node (lf 3490065) (lf 828752498637864996) (lf 3490065) (lf 3490065))) (node (node (lf 13892968591) (lf 864770301345923088) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023607) (lf 1099000914021089292) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638241445) (lf 7674674271766769500168) (lf 15638241445) (lf 15638241445)) (node (lf 3227975) (lf 828755793683021866) (lf 3227975) (lf 3227975))) (node (node (lf 1286173) (lf 837761900137103388) (lf 1286173) (lf 1286173)) (node (lf 106115557171361) (lf 1098968476817285156) (lf 106115557171361) (lf 106115557171361)) (node (lf 140753663541480) (lf 936825695555420172) (lf 140753663541480) (lf 140753663541480)) (node (lf 3539325) (lf 846774591044419634) (lf 3539325) (lf 3539325))) (node (node (lf 417827) (lf 131956026441818) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 1044957721445335096) (lf 61028197556295) (lf 61028197556295)) (node (lf 114852675792886373586534460) (lf 990895282047385660) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (node (lf 1135014318951071772) (lf 1044949469739221060) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 11342520455) (lf 138554572562556) (lf 11342520455) (lf 11342520455)) (node (lf 167129056133136) (lf 105012487651336) (lf 167129056133136) (lf 167129056133136)) (node (lf 16980353181) (lf 630578717843881992) (lf 16980353181) (lf 16980353181)) (node (lf 3195173) (lf 7748524313849688014884) (lf 3195173) (lf 3195173))) (node (node (lf 114909770817677) (lf 981870486713761816) (lf 114909770817677) (lf 114909770817677)) (node (lf 94905178124558541550665754) (lf 12819005508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15503777959) (lf 9002947931467330224136) (lf 15503777959) (lf 15503777959)) (node (lf 3359063) (lf 846774590507466800) (lf 3359063) (lf 3359063))) (node (node (lf 121506572181645) (lf 1080966175619760156) (lf 121506572181645) (lf 121506572181645)) (node (lf 178125514752004) (lf 860288695306485802) (lf 178125514752004) (lf 178125514752004)) (node (lf 16846315699) (lf 90169886474276) (lf 16846315699) (lf 16846315699)) (node (lf 927848735286345744) (lf 846777889579302968) (lf 927848735286345744) (lf 927848735286345744))) (node (node (lf 88859811120685952352403462) (lf 1080977171944161326) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 184724396580880) (lf 108858027065412) (lf 184724396580880) (lf 184724396580880)) (node (lf 1007711) (lf 1098992668220751952) (lf 1007711) (lf 1007711)) (node (lf 138551552704636) (lf 9003056064037875679324) (lf 138551552704636) (lf 138551552704636))))) (node (node (node (node (lf 1597573) (lf 102265520914490) (lf 1597573) (lf 1597573)) (node (lf 101716168319113) (lf 1135009369001033786) (lf 101716168319113) (lf 101716168319113)) (node (lf 1810643) (lf 134155384815684) (lf 1810643) (lf 1810643)) (node (lf 8658067577) (lf 765702103854563364) (lf 8658067577) (lf 8658067577))) (node (node (lf 13624500363) (lf 702640714760290320) (lf 13624500363) (lf 13624500363)) (node (lf 7852154917) (lf 1098953083654496264) (lf 7852154917) (lf 7852154917)) (node (lf 876579) (lf 7674584199774221926408) (lf 876579) (lf 876579)) (node (lf 3375413) (lf 7674611237864660615206) (lf 3375413) (lf 3375413))) (node (node (lf 85771907383428) (lf 100062001020952) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362575901) (lf 1004396186398179364) (lf 4362575901) (lf 4362575901)) (node (lf 109412288176133265261412394) (lf 8560027917512914272268) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3178857) (lf 1044938474622779440) (lf 3178857) (lf 3178857))) (node (node (lf 1826977) (lf 837765199477293102) (lf 1826977) (lf 1826977)) (node (lf 1712265) (lf 127556167467056) (lf 1712265) (lf 1712265)) (node (lf 70926621122665) (lf 9932668976) (lf 70926621122665) (lf 70926621122665)) (node (lf 10939449368) (lf 9003002001051137835064) (lf 10939449368) (lf 10939449368)))) (node (node (node (lf 9463472261) (lf 105564055994432) (lf 9463472261) (lf 9463472261)) (node (lf 12550758539) (lf 1135039061318139982) (lf 12550758539) (lf 12550758539)) (node (lf 67626206978131) (lf 1044946177043005514) (lf 67626206978131) (lf 67626206978131)) (node (lf 3318163) (lf 7305712384087305895972) (lf 3318163) (lf 3318163))) (node (node (lf 1155205) (lf 819734302790434832) (lf 1155205) (lf 1155205)) (node (lf 135802102669479) (lf 122604942295052) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876069) (lf 990866690986606600) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 846767996659007526) (lf 3440961) (lf 3440961))) (node (node (lf 6107144219) (lf 119853210615832) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 1004413778584485924) (lf 516151) (lf 516151)) (node (lf 16175194343) (lf 8560117989505461846028) (lf 16175194343) (lf 16175194343)) (node (lf 3408249) (lf 115455969345584) (lf 3408249) (lf 3408249))) (node (node (lf 4362346521) (lf 927847087629516864) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 1098983324385181746) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250203) (lf 891813891221798968) (lf 16846250203) (lf 16846250203)) (node (lf 878307490923020316) (lf 8560280145480326545468) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 11208351879) (lf 119859854442586) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 127558314950719) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725987057693) (lf 1098999268176199772) (lf 68725987057693) (lf 68725987057693)) (node (lf 3490073) (lf 8117414159328276348964) (lf 3490073) (lf 3490073))) (node (node (lf 26939175854089) (lf 1134986279256768528) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639513) (lf 105014770171946) (lf 8120639513) (lf 8120639513)) (node (lf 7449944167) (lf 846751501300236296) (lf 7449944167) (lf 7449944167)) (node (lf 3244363) (lf 1044928579018031146) (lf 3244363) (lf 3244363))) (node (node (lf 10478020867438799962124) (lf 92369446502428) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1153027620231151800) (lf 1004403883113906214) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140753663492304) (lf 747687708029403172) (lf 140753663492304) (lf 140753663492304)) (node (lf 3441023) (lf 936846584397201458) (lf 3441023) (lf 3441023))) (node (node (lf 1466531) (lf 16107503736) (lf 1466531) (lf 1466531)) (node (lf 131405666967755) (lf 1099000916973879352) (lf 131405666967755) (lf 131405666967755)) (node (lf 141304224719037) (lf 108861583835204) (lf 141304224719037) (lf 141304224719037)) (node (lf 105564391891008) (lf 1044956066809086020) (lf 105564391891008) (lf 105564391891008)))) (node (node (node (lf 756683911430455428) (lf 92368640606224) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3691405331) (lf 1004403881100640264) (lf 3691405331) (lf 3691405331)) (node (lf 778331) (lf 9002641686692668473352) (lf 778331) (lf 778331)) (node (lf 3162407) (lf 8560199067492894195748) (lf 3162407) (lf 3162407))) (node (node (lf 936836693155233928) (lf 1134992876326060056) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 138001394393267) (lf 122608835264582) (lf 138001394393267) (lf 138001394393267)) (node (lf 197919140266084) (lf 1098953083654602760) (lf 197919140266084) (lf 197919140266084)) (node (lf 3490139) (lf 97863783039024) (lf 3490139) (lf 3490139))) (node (node (lf 8117414157133615939724) (lf 864776896805077020) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 1004411579963850794) (lf 1630279) (lf 1630279)) (node (lf 8121131123) (lf 846767999343362086) (lf 8121131123) (lf 8121131123)) (node (lf 107212048171024) (lf 846777892263657528) (lf 107212048171024) (lf 107212048171024))) (node (node (lf 100616656707719) (lf 131953073258542) (lf 100616656707719) (lf 100616656707719)) (node (lf 16174948559) (lf 122609103093828) (lf 16174948559) (lf 16174948559)) (node (lf 2105591) (lf 1098999265290518620) (lf 2105591) (lf 2105591)) (lf 131953073610798))))) (node (node (node (node (node (lf 155653) (lf 107214598225974) (lf 155653) (lf 155653)) (node (lf 6715398561535624495238) (lf 100062001283126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728595) (lf 120952655151172) (lf 1728595) (lf 1728595)) (node (lf 2056431) (lf 747687702660694052) (lf 2056431) (lf 2056431))) (node (node (lf 5033271307) (lf 131951059206160) (lf 5033271307) (lf 5033271307)) (node (lf 133603213598867) (lf 891787499385962504) (lf 133603213598867) (lf 133603213598867)) (node (lf 70925010313297) (lf 846758102933405704) (lf 70925010313297) (lf 70925010313297)) (node (lf 3195179) (lf 936838889694953508) (lf 3195179) (lf 3195179))) (node (node (lf 5570453523) (lf 113260972589080) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109995) (lf 120956211945564) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257833) (lf 846758103201841164) (lf 15638257833) (lf 15638257833)) (node (lf 3375457) (lf 909828284765110320) (lf 3375457) (lf 3375457))) (node (node (lf 270351) (lf 85768350122012) (lf 270351) (lf 270351)) (node (lf 15503843527) (lf 1099000916034355242) (lf 15503843527) (lf 15503843527)) (node (lf 16980549861) (lf 801734202092830762) (lf 16980549861) (lf 16980549861)) (node (lf 1135014318145765392) (lf 1044936275599589432) (lf 1135014318145765392) (lf 1135014318145765392)))) (node (node (node (lf 1204363) (lf 107214866939962) (lf 1204363) (lf 1204363)) (node (lf 1044936279962468516) (lf 131954280939584) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 2007261) (lf 1044943972181205062) (lf 2007261) (lf 2007261)) (node (lf 8657838145) (lf 90164517273636) (lf 8657838145) (lf 8657838145))) (node (node (lf 1206973497100812292) (lf 864783497096069136) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1387172460931514418) (lf 860277698176778252) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1876163) (lf 747672308155727880) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 1044926379994775590) (lf 3424567) (lf 3424567))) (node (node (lf 12282159251) (lf 131953878056984) (lf 12282159251) (lf 12282159251)) (node (lf 106115557187741) (lf 828752495617966116) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772246187) (lf 846753699786522636) (lf 15772246187) (lf 15772246187)) (node (lf 3391851) (lf 115454224400432) (lf 3391851) (lf 3391851))) (node (node (lf 1237135) (lf 1135002774884286510) (lf 1237135) (lf 1237135)) (node (lf 58829174300683) (lf 860290894866645042) (lf 58829174300683) (lf 58829174300683)) (node (lf 13872528070710125199416) (lf 9932996656) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 16107462680) (lf 990895278289092668) (lf 16107462680) (lf 16107462680)))) (node (node (node (lf 11074183301) (lf 113262784675918) (lf 11074183301) (lf 11074183301)) (node (lf 12684976269) (lf 138554572243030) (lf 12684976269) (lf 12684976269)) (node (lf 120410684874907) (lf 1004423677142073424) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 9002812838871671652388) (lf 3178765) (lf 3178765))) (node (node (lf 9731956875) (lf 7084387473004291375120) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 990868890211549196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852630117) (lf 6936777487219280986120) (lf 7852630117) (lf 7852630117)) (node (lf 3195205) (lf 91266713419814) (lf 3195205) (lf 3195205))) (node (node (lf 14698127515) (lf 8053850136) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 990882084351082532) (lf 1564847) (lf 1564847)) (node (lf 16040911055) (lf 9002857861673805905932) (lf 16040911055) (lf 16040911055)) (node (lf 3187075) (lf 1099005860212703280) (lf 3187075) (lf 3187075))) (node (node (lf 10805813393) (lf 113260972736590) (lf 10805813393) (lf 10805813393)) (node (lf 14765654218) (lf 122607895085112) (lf 14765654218) (lf 14765654218)) (node (lf 68727732019293) (lf 1044936278552674360) (lf 68727732019293) (lf 68727732019293)) (node (lf 89620667432988) (lf 1098981670956924988) (lf 89620667432988) (lf 89620667432988)))) (node (node (node (lf 1122313) (lf 16107724896) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260774) (lf 122605479723016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16980353243) (lf 1099005860212703327) (lf 16980353243) (lf 16980353243)) (node (lf 3522845) (lf 909817289648930852) (lf 3522845) (lf 3522845))) (node (node (lf 44533509398537) (lf 1134986279256850448) (lf 44533509398537) (lf 44533509398537)) (node (lf 12886417590) (lf 105015307042866) (lf 12886417590) (lf 12886417590)) (node (lf 16040927463) (lf 846751503984590856) (lf 16040927463) (lf 16040927463)) (node (lf 3211601) (lf 9002857878166480322602) (lf 3211601) (lf 3211601))) (node (node (lf 10478164998020239958028) (lf 6863008536317934354460) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 581699) (lf 1004418176765280294) (lf 581699) (lf 581699)) (node (lf 16577896691) (lf 846766899831734308) (lf 16577896691) (lf 16577896691)) (node (lf 878287698908119056) (lf 9002902918560800620594) (lf 878287698908119056) (lf 878287698908119056))) (node (node (lf 1026913085091496068) (lf 8043600166933097791534) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8781650092566125297806) (lf 1004423675799896124) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445872513900345000124) (lf 134150351650884) (lf 9445872513900345000124) (lf 9445872513900345000124)) (node (lf 11275624544) (lf 134148204101700) (lf 11275624544) (lf 11275624544))))) (node (node (node (node (lf 155655) (lf 107214598504502) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 131953610129462) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512451469747699730) (lf 127558314950724) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023647) (lf 765702099828031524) (lf 2023647) (lf 2023647))) (node (node (lf 10403029131) (lf 6420169578360718196752) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376418857106) (lf 1004423672310235144) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 106390194929471084095471648) (lf 1098959682066612232) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359023) (lf 8560280132286187012132) (lf 3359023) (lf 3359023))) (node (node (lf 14161191059) (lf 138549740404760) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 12819005548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1080992019110461608) (lf 1098959682335047692) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490145) (lf 101162317971504) (lf 3490145) (lf 3490145))) (node (node (lf 188431) (lf 131951865102364) (lf 188431) (lf 188431)) (node (lf 1712327) (lf 122607894986800) (lf 1712327) (lf 1712327)) (node (lf 8121147479) (lf 909820593149919274) (lf 8121147479) (lf 8121147479)) (node (lf 107214061027352) (lf 8117459206319666413624) (lf 107214061027352) (lf 107214061027352)))) (node (node (node (lf 1089541) (lf 107215269314624) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 131954281021504) (lf 1400875) (lf 1400875)) (node (lf 134155184259220) (lf 1098987168514957382) (lf 134155184259220) (lf 134155184259220)) (node (lf 141304157569216) (lf 945846087204601892) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 9731940491) (lf 1134999474738790416) (lf 9731940491) (lf 9731940491)) (node (lf 93694038668630720082395158) (lf 122604942131212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892547) (lf 7674611221371986198536) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 9002812839971183280166) (lf 3391803) (lf 3391803))) (node (node (lf 1261025489527685128) (lf 131954280759320) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953559197) (lf 1004406082002976804) (lf 12953559197) (lf 12953559197)) (node (lf 200119438647402) (lf 1098955282677366796) (lf 200119438647402) (lf 200119438647402)) (node (lf 3309933) (lf 134148203774000) (lf 3309933) (lf 3309933))) (node (node (lf 8191210140627507527822) (lf 100066833399862) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 1004411580500721714) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255135803) (lf 97866467541042) (lf 8255135803) (lf 8255135803)) (node (lf 138551552344088) (lf 8560181066288524214332) (lf 138551552344088) (lf 138551552344088)))) (node (node (node (lf 4764803079) (lf 1135020368882270286) (lf 4764803079) (lf 4764803079)) (node (lf 12617859212) (lf 131956026048602) (lf 12617859212) (lf 12617859212)) (node (lf 9224371956933029675162) (lf 1044957723190165586) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 7748461263454904713252) (lf 3326221) (lf 3326221))) (node (node (lf 13892706443) (lf 7600923328666862616592) (lf 13892706443) (lf 13892706443)) (node (lf 3825655833) (lf 76973062479884) (lf 3825655833) (lf 3825655833)) (node (lf 7852564517) (lf 9002812823478508863496) (lf 7852564517) (lf 7852564517)) (node (lf 3342661) (lf 9003001991155533185062) (lf 3342661) (lf 3342661))) (node (node (lf 14698111115) (lf 138546787581976) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 105014367191076) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132507192074449) (lf 76973062258700) (lf 132507192074449) (lf 132507192074449)) (node (lf 3416479) (lf 7674674294856513683506) (lf 3416479) (lf 3416479))) (node (node (lf 303139) (lf 11275075670) (lf 303139) (lf 303139)) (node (lf 14765654156) (lf 1004417078461595704) (lf 14765654156) (lf 14765654156)) (node (lf 68727329235005) (lf 909830488754569276) (lf 68727329235005) (lf 68727329235005)) (node (lf 89620667629596) (lf 1098987168514752580) (lf 89620667629596) (lf 89620667629596)))) (node (node (node (lf 1188959098322862084) (lf 138551552344160) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 35737416622097) (lf 1004393985495842824) (lf 35737416622097) (lf 35737416622097)) (node (lf 139103053766813) (lf 666609719791681544) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490079) (lf 90167201792036) (lf 3490079) (lf 3490079))) (node (node (lf 82209907429036952849072136) (lf 92369445945368) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1531963) (lf 122607895740472) (lf 1531963) (lf 1531963)) (node (lf 16040911015) (lf 74774039003144) (lf 16040911015) (lf 16040911015)) (node (lf 3227987) (lf 93465736675370) (lf 3227987) (lf 3227987))) (node (node (lf 88521223348365) (lf 837755298369716252) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 105014769352746) (lf 1663171) (lf 1663171)) (node (lf 16577880275) (lf 936838892379308068) (lf 16577880275) (lf 16577880275)) (node (lf 878304191582781456) (lf 9003001997752602951730) (lf 878304191582781456) (lf 878304191582781456))) (node (node (lf 10847144912193109418018) (lf 864786791738638382) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 53331750412305) (lf 1098983325056270396) (lf 53331750412305) (lf 53331750412305)) (node (lf 1056887) (lf 1098989369685868618) (lf 1056887) (lf 1056887)) (node (lf 11275624568) (lf 1044949470007853136) (lf 11275624568) (lf 11275624568))))) (node (node (node (node (lf 1138821) (lf 927843788759089210) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 981886981401952314) (lf 101716168335497) (lf 101716168335497)) (node (lf 16309182611) (lf 14966161476) (lf 16309182611) (lf 16309182611)) (node (lf 1827007) (lf 7674611236765148987428) (lf 1827007) (lf 1827007))) (node (node (lf 13624270987) (lf 8043483056850111528976) (lf 13624270987) (lf 13624270987)) (node (lf 7852204083) (lf 105012488142856) (lf 7852204083) (lf 7852204083)) (node (lf 942181) (lf 6789140484234552836104) (lf 942181) (lf 942181)) (node (lf 3309873) (lf 9003056033251550101540) (lf 3309873) (lf 3309873))) (node (node (lf 7748434236364146507923) (lf 95665565057048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124061) (lf 134155385077876) (lf 4094124061) (lf 4094124061)) (node (lf 7315742795) (lf 738667309266403340) (lf 7315742795) (lf 7315742795)) (node (lf 3195235) (lf 936852081955274800) (lf 3195235) (lf 3195235))) (node (node (lf 1319063) (lf 1135039057962696732) (lf 1319063) (lf 1319063)) (node (lf 1630345) (lf 6375899184) (lf 1630345) (lf 1630345)) (node (lf 16577781943) (lf 97866467393584) (lf 16577781943) (lf 16577781943)) (node (lf 105564055535640) (lf 9002947957855609290808) (lf 105564055535640) (lf 105564055535640)))) (node (node (node (lf 2483134469) (lf 107215269396544) (lf 2483134469) (lf 2483134469)) (node (lf 12550791339) (lf 1135039060378615872) (lf 12550791339) (lf 12550791339)) (node (lf 12618104422856248573974) (lf 1004418179181199434) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3219847) (lf 1098968476816900132) (lf 3219847) (lf 3219847))) (node (node (lf 10537279629) (lf 1080959577744588816) (lf 10537279629) (lf 10537279629)) (node (lf 101717107957911) (lf 1004403881369075724) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990851) (lf 846751500763267080) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 846767993974652966) (lf 3350935) (lf 3350935))) (node (node (lf 1261038684137005064) (lf 113257751363608) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1135012671898730652) (lf 891802892548751396) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7449960495) (lf 828739301813977100) (lf 7449960495) (lf 7449960495)) (node (lf 3277173) (lf 1098987168514752560) (lf 3277173) (lf 3277173))) (node (node (lf 4362346525) (lf 131953878958138) (lf 4362346525) (lf 4362346525)) (node (lf 15772377291) (lf 1044940128856637490) (lf 15772377291) (lf 15772377291)) (node (lf 16980598971) (lf 1098976175546335282) (lf 16980598971) (lf 16980598971)) (node (lf 837759151358033948) (lf 8560226102284798001212) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 10134560903) (lf 16107724886) (lf 10134560903) (lf 10134560903)) (node (lf 25841409253391) (lf 138554572243040) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725987057755) (lf 1044957723861254236) (lf 68725987057755) (lf 68725987057755)) (node (lf 3375385) (lf 9002839860469435924516) (lf 3375385) (lf 3375385))) (node (node (lf 7600842263877932630150) (lf 9298023783451228373008) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136281) (lf 105014367518756) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443547813) (lf 8117396129536604045320) (lf 16443547813) (lf 16443547813)) (node (lf 3293511) (lf 846770192460939306) (lf 3293511) (lf 3293511))) (node (node (lf 33537051025421) (lf 864783497901375516) (lf 33537051025421) (lf 33537051025421)) (node (lf 141300197728441) (lf 1099000915631702052) (lf 141300197728441) (lf 141300197728441)) (node (lf 132507124957392) (lf 9003001976861882023948) (lf 132507124957392) (lf 132507124957392)) (node (lf 3359103) (lf 7674692309255023198258) (lf 3359103) (lf 3359103))) (node (node (lf 1351843) (lf 16107503712) (lf 1351843) (lf 1351843)) (node (lf 100949364644900102929465358) (lf 105015709368376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139105067245789) (lf 1044938477575929916) (lf 139105067245789) (lf 139105067245789)) (node (lf 95668787241006) (lf 114356457701444) (lf 95668787241006) (lf 95668787241006)))) (node (node (node (lf 92918464454789) (lf 138554572824700) (lf 92918464454789) (lf 92918464454789)) (node (lf 167130062790672) (lf 860285394489851912) (lf 167130062790672) (lf 167130062790672)) (node (lf 16980353181) (lf 6789032397843495747592) (lf 16980353181) (lf 16980353181)) (node (lf 3227941) (lf 8560181053094384680996) (lf 3227941) (lf 3227941))) (node (node (lf 720655664502898824) (lf 85768349646872) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 94905178124558541550600218) (lf 9932890180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076870068535266164902) (lf 990866692060708872) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424599) (lf 97861098684464) (lf 3424599) (lf 3424599))) (node (node (lf 121508719730837) (lf 837755300651417628) (lf 121508719730837) (lf 121508719730837)) (node (lf 1459221259480481796) (lf 1004403883382341674) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16309182643) (lf 1098968478964940836) (lf 16309182643) (lf 16309182643)) (node (lf 107212048089104) (lf 7674692312553558081592) (lf 107212048089104) (lf 107212048089104))) (node (node (lf 100617059377319) (lf 131953072980014) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712335) (lf 122608834625604) (lf 1712335) (lf 1712335)) (node (lf 974959) (lf 115458653913170) (lf 974959) (lf 974959)) (node (lf 878307492130979886) (lf 1099005860212736104) (lf 878307492130979886) (lf 878307492130979886))))) (node (node (node (node (lf 1138823) (lf 107214866743354) (lf 1138823) (lf 1138823)) (node (lf 128105521160357) (lf 131953878564922) (lf 128105521160357) (lf 128105521160357)) (node (lf 2007251) (lf 909835982755938374) (lf 2007251) (lf 2007251)) (node (lf 8658067553) (lf 9002776810074652622884) (lf 8658067553) (lf 8658067553))) (node (node (lf 7453250302387237781643) (lf 9297861653864642740240) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094107685) (lf 1099000913752653832) (lf 4094107685) (lf 4094107685)) (node (lf 106994141370981130044981282) (lf 7748371176069194350600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 828753594659766310) (lf 3391797) (lf 3391797))) (node (node (lf 1237015) (lf 131953609588760) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 105014366699556) (lf 8389140541) (lf 8389140541)) (node (lf 16040943819) (lf 9002749775282748817420) (lf 16040943819) (lf 16040943819)) (node (lf 3211625) (lf 103361341259824) (lf 3211625) (lf 3211625))) (node (node (lf 1269911) (lf 927837192024866862) (lf 1269911) (lf 1269911)) (node (lf 15638077577) (lf 12818677808) (lf 15638077577) (lf 15638077577)) (node (lf 66528306077753) (lf 108861583835184) (lf 66528306077753) (lf 66528306077753)) (node (lf 13086933016) (lf 1044936275868319800) (lf 13086933016) (lf 13086933016)))) (node (node (node (lf 10000343173) (lf 107215269593152) (lf 10000343173) (lf 10000343173)) (node (lf 15772115115) (lf 119853210615894) (lf 15772115115) (lf 15772115115)) (node (lf 51133398278171) (lf 1044957722653294666) (lf 51133398278171) (lf 51133398278171)) (node (lf 3178761) (lf 7674647265562168016932) (lf 3178761) (lf 3178761))) (node (node (lf 1286285) (lf 819734303461523472) (lf 1286285) (lf 1286285)) (node (lf 135801968418983) (lf 1004411577950584844) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315726437) (lf 1044909887320358920) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 891803990382641190) (lf 3506497) (lf 3506497))) (node (node (lf 6107389979) (lf 131956025802776) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 936853736860024868) (lf 516143) (lf 516143)) (node (lf 16175194319) (lf 828739304498331660) (lf 16175194319) (lf 16175194319)) (node (lf 3424633) (lf 1044956066809086000) (lf 3424633) (lf 3424633))) (node (node (lf 6509830169) (lf 105564391342144) (lf 6509830169) (lf 6509830169)) (node (lf 14832771275) (lf 1099000916571226162) (lf 14832771275) (lf 14832771275)) (node (lf 16846250171) (lf 909828289731313720) (lf 16846250171) (lf 16846250171)) (node (lf 927848736091652124) (lf 990895279363031100) (lf 927848736091652124) (lf 927848736091652124)))) (node (node (node (lf 13355835527) (lf 131956026400858) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 860264503768612872) (lf 131403384971431) (lf 131403384971431)) (node (lf 1567320846489067610) (lf 1099000919389798492) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3375389) (lf 8560136017098110894116) (lf 3375389) (lf 3375389))) (node (node (lf 18143082815497) (lf 981863891657768976) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524816023577) (lf 122606956216362) (lf 66524816023577) (lf 66524816023577)) (node (lf 7986815079) (lf 7453331357280361742344) (lf 7986815079) (lf 7986815079)) (node (lf 3260747) (lf 1098971775351783466) (lf 3260747) (lf 3260747))) (node (node (lf 10478164982626875817996) (lf 131952670900252) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9445602264933595545760) (lf 1004406082137194534) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990771) (lf 765702106538917924) (lf 1990771) (lf 1990771)) (node (lf 3506559) (lf 990889780730953778) (lf 3506559) (lf 3506559))) (node (node (lf 1351717) (lf 138554572603516) (lf 1351717) (lf 1351717)) (node (lf 114912858300559) (lf 105015977476156) (lf 114912858300559) (lf 114912858300559)) (node (lf 141304224522429) (lf 114359142056004) (lf 141304224522429) (lf 141304224522429)) (node (lf 113260973285454) (lf 120953527566404) (lf 113260973285454) (lf 113260973285454)))) (node (node (node (lf 1138699) (lf 819734300642705424) (lf 1138699) (lf 1138699)) (node (lf 92487031319406406267060242) (lf 1004406080123928584) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 778327) (lf 738671711876317192) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 9002920925262728740900) (lf 3211559) (lf 3211559))) (node (node (lf 936836693155217544) (lf 95668786282520) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 103916399583387) (lf 122609103700042) (lf 103916399583387) (lf 103916399583387)) (node (lf 1621361843598311524) (lf 738671712144752652) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3178845) (lf 1098976173398310960) (lf 3178845) (lf 3178845))) (node (node (lf 8117414155484147122316) (lf 1080969474154692636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736550504854511682) (lf 1004423674591936554) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8389566579) (lf 91269397774374) (lf 8389566579) (lf 8389566579)) (node (lf 131952335257616) (lf 9002857885863061717048) (lf 131952335257616) (lf 131952335257616))) (node (node (lf 127005875314855) (lf 1135039059170656302) (lf 127005875314855) (lf 127005875314855)) (node (lf 132505178595473) (lf 114355585286212) (lf 132505178595473) (lf 132505178595473)) (node (lf 2105583) (lf 1099005862360285288) (lf 2105583) (lf 2105583)) (lf 131954482987054))))) (node (node (node (node (node (lf 286725) (lf 981891933365026870) (lf 286725) (lf 286725)) (node (lf 8486322024707362447522) (lf 131953609850934) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 50033618214931) (lf 122610311200836) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056415) (lf 7305658340891777351716) (lf 2056415) (lf 2056415))) (node (node (lf 2885804043) (lf 79172890460176) (lf 2885804043) (lf 2885804043)) (node (lf 837769598262853778) (lf 1004411577682149384) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12987084341976450695248) (lf 81372987817992) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3244331) (lf 9002947946860493013028) (lf 3244331) (lf 3244331))) (node (node (lf 10134659219) (lf 11275075608) (lf 10134659219) (lf 10134659219)) (node (lf 7010609527555859234970) (lf 122610311659612) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16175145189) (lf 81373256253452) (lf 16175145189) (lf 16175145189)) (node (lf 3408225) (lf 936849882931986480) (lf 3408225) (lf 3408225))) (node (node (lf 221207) (lf 131951865020444) (lf 221207) (lf 221207)) (node (lf 13893165191) (lf 105015306240048) (lf 13893165191) (lf 13893165191)) (node (lf 138554908754148) (lf 828755799857102890) (lf 138554908754148) (lf 138554908754148)) (node (lf 89620666875928) (lf 101162318069816) (lf 89620666875928) (lf 89620666875928)))) (node (node (node (lf 1335443) (lf 1135009371618508858) (lf 1335443) (lf 1335443)) (node (lf 1044928033423917192) (lf 981890278326222912) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1810581) (lf 1044957722384859206) (lf 1810581) (lf 1810581)) (node (lf 17249050865) (lf 891802890870849572) (lf 17249050865) (lf 17249050865))) (node (node (lf 1206980094371930122) (lf 92368641196048) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1387172460931514404) (lf 1004392886252634124) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 1876131) (lf 6789167505832317108232) (lf 1876131) (lf 1876131)) (node (lf 3506487) (lf 91266713255974) (lf 3506487) (lf 3506487))) (node (node (lf 12282159239) (lf 102262634922008) (lf 12282159239) (lf 12282159239)) (node (lf 139101174472891) (lf 860288694903832612) (lf 139101174472891) (lf 139101174472891)) (node (lf 1126030764498567338) (lf 76970377740300) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3178861) (lf 120952453627952) (lf 3178861) (lf 3178861))) (node (node (lf 1826967) (lf 864791195288076342) (lf 1826967) (lf 1826967)) (node (lf 12175328519692063694914) (lf 1004406082942500914) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8389615723) (lf 134150351650864) (lf 8389615723) (lf 8389615723)) (node (lf 16107724824) (lf 1044938474622844988) (lf 16107724824) (lf 16107724824)))) (node (node (node (lf 738671712145571973) (lf 131955221094478) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 12684927117) (lf 131956025851994) (lf 12684927117) (lf 12684927117)) (node (lf 138003407790235) (lf 1044949469739343952) (lf 138003407790235) (lf 138003407790235)) (node (lf 3195149) (lf 828752495953510436) (lf 3195149) (lf 3195149))) (node (node (lf 11745239183) (lf 837748701971038224) (lf 11745239183) (lf 11745239183)) (node (lf 9076653868811560468630) (lf 1004423672578670604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693637) (lf 801715505026449416) (lf 7315693637) (lf 7315693637)) (node (lf 3227973) (lf 1098969576328691750) (lf 3227973) (lf 3227973))) (node (node (lf 12550627475) (lf 138546787385368) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 1004423674189283364) (lf 1581121) (lf 1581121)) (node (lf 16040911023) (lf 891789696731480076) (lf 16040911023) (lf 16040911023)) (node (lf 3219847) (lf 134148204101680) (lf 3219847) (lf 3219847))) (node (node (lf 12953329821) (lf 131955221135438) (lf 12953329821) (lf 12953329821)) (node (lf 120960239353996) (lf 891817741928415288) (lf 120960239353996) (lf 120960239353996)) (node (lf 70926889492573) (lf 101165002752056) (lf 70926889492573) (lf 70926889492573)) (node (lf 107212853477404) (lf 936857579513495620) (lf 107212853477404) (lf 107212853477404)))) (node (node (node (lf 13745036271621) (lf 10939727968) (lf 13745036271621) (lf 13745036271621)) (node (lf 1071961176664260750) (lf 860277697908342792) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832853149) (lf 1099005867393450088) (lf 14832853149) (lf 14832853149)) (node (lf 3359007) (lf 936838887815807012) (lf 3359007) (lf 3359007))) (node (node (lf 44533509529617) (lf 131951059992592) (lf 44533509529617) (lf 44533509529617)) (node (lf 12416630952) (lf 122607493087282) (lf 12416630952) (lf 12416630952)) (node (lf 16577798375) (lf 9002857859474782650376) (lf 16577798375) (lf 16577798375)) (node (lf 3244369) (lf 891806189405896746) (lf 3244369) (lf 3244369))) (node (node (lf 86322065875085) (lf 1080963976596471836) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 1044957720237375526) (lf 614467) (lf 614467)) (node (lf 16846332147) (lf 90169886146596) (lf 16846332147) (lf 16846332147)) (node (lf 92369916657680) (lf 8117477217419641045042) (lf 92369916657680) (lf 92369916657680))) (node (node (lf 1368103) (lf 1080963977804431406) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125265038) (lf 1044940129527726140) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153060609606779068) (lf 936857584076980294) (lf 1153060609606779068) (lf 1153060609606779068)) (node (lf 13087604832) (lf 9003002008747719229510) (lf 13087604832) (lf 13087604832))))) (node (node (node (node (lf 155659) (lf 1135014320695902262) (lf 155659) (lf 155659)) (node (lf 101716168335525) (lf 1135039059707527222) (lf 101716168335525) (lf 101716168335525)) (node (lf 12470512453668770955282) (lf 7248314431) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023615) (lf 6789167521225479897124) (lf 2023615) (lf 2023615))) (node (node (lf 11476770955) (lf 6715317483540607893520) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 1044940126038065160) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12987084341976450596896) (lf 6272631650169745866760) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178801) (lf 990882085223497764) (lf 3178801) (lf 3178801))) (node (node (lf 12013723795) (lf 819750793317302296) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 9932996703) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925227) (lf 738667307924226060) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 1098979471933243440) (lf 3514795) (lf 3514795))) (node (node (lf 778263) (lf 85769960816668) (lf 778263) (lf 778263)) (node (lf 15638077639) (lf 105015977410608) (lf 15638077639) (lf 15638077639)) (node (lf 8121147447) (lf 936842190914191402) (lf 8121147447) (lf 8121147447)) (node (lf 107214597963800) (lf 9002902921859335503928) (lf 107214597963800) (lf 107214597963800)))) (node (node (node (lf 872488965) (lf 981890282822516800) (lf 872488965) (lf 872488965)) (node (lf 10994736881380318601250) (lf 105561170116672) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 65426781003847) (lf 1099000917913403462) (lf 65426781003847) (lf 65426781003847)) (node (lf 3162371) (lf 990882084149395492) (lf 3162371) (lf 3162371))) (node (node (lf 10537246859) (lf 6715398548333900709904) (lf 10537246859) (lf 10537246859)) (node (lf 93696104730989123407855638) (lf 860285394758287372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990891) (lf 9002776794681489833992) (lf 1990891) (lf 1990891)) (node (lf 3440955) (lf 6936804525309719674918) (lf 3440955) (lf 3440955))) (node (node (lf 1261038684137005078) (lf 105561169854488) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 16980123837) (lf 105014366863396) (lf 16980123837) (lf 16980123837)) (node (lf 1639378441399517284) (lf 6789203536828359393292) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3342701) (lf 945864778902454320) (lf 3342701) (lf 3342701))) (node (node (lf 1318945) (lf 1135007172930797622) (lf 1318945) (lf 1318945)) (node (lf 14698537163) (lf 1004413779524010034) (lf 14698537163) (lf 14698537163)) (node (lf 16980599027) (lf 936846588960702514) (lf 16980599027) (lf 16980599027)) (node (lf 92369916755996) (lf 909830486070214716) (lf 92369916755996) (lf 92369916755996)))) (node (node (node (lf 4764852231) (lf 119859854393430) (lf 4764852231) (lf 4764852231)) (node (lf 12617810060) (lf 1135039062123446362) (lf 12617810060) (lf 12617810060)) (node (lf 9224371956933029609626) (lf 115455969452114) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408145) (lf 8117396144929766834212) (lf 3408145) (lf 3408145))) (node (node (lf 11745222791) (lf 864770299735310352) (lf 11745222791) (lf 11745222791)) (node (lf 8120639543) (lf 122604942622732) (lf 8120639543) (lf 8120639543)) (node (lf 6778560549) (lf 6936804508817045258248) (lf 6778560549) (lf 6778560549)) (node (lf 3162439) (lf 1098969576329019430) (lf 3162439) (lf 3162439))) (node (node (lf 14698373275) (lf 783718704608559132) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288176160) (lf 122606553235492) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 141303419314385) (lf 1098955282677530636) (lf 141303419314385) (lf 141303419314385)) (node (lf 3441021) (lf 8117396152626348228658) (lf 3441021) (lf 3441021))) (node (node (lf 319523) (lf 16107503702) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 1004418177973239864) (lf 1695823) (lf 1695823)) (node (lf 68726792364093) (lf 936852086518841404) (lf 68726792364093) (lf 68726792364093)) (node (lf 107212853674012) (lf 936859778536783940) (lf 107212853674012) (lf 107212853674012)))) (node (node (node (lf 1188963496369373188) (lf 16107462776) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1369129474381430800) (lf 860280996443275272) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 2072797) (lf 6124949611188743929864) (lf 2072797) (lf 2072797)) (node (lf 3522847) (lf 1098968476817063972) (lf 3522847) (lf 3522847))) (node (node (lf 114908697059469) (lf 837755296490422296) (lf 114908697059469) (lf 114908697059469)) (node (lf 33539064487979) (lf 105015978131516) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577781959) (lf 1098953083654275080) (lf 16577781959) (lf 16577781959)) (node (lf 3277139) (lf 8560226092389193351210) (lf 3277139) (lf 3277139))) (node (node (lf 103914654638229) (lf 8043618171436002656284) (lf 103914654638229) (lf 103914654638229)) (node (lf 1728707) (lf 860285396771553322) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 990882087907852324) (lf 16577880243) (lf 16577880243)) (node (lf 864780748316999696) (lf 9003056040948131495986) (lf 864780748316999696) (lf 864780748316999696))) (node (node (lf 10847144907794593103878) (lf 1080969475362652206) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 184724396580942) (lf 1099000917242314812) (lf 184724396580942) (lf 184724396580942)) (node (lf 1056863) (lf 1044949472692207696) (lf 1056863) (lf 1056863)) (node (lf 13087604856) (lf 1098992666073202768) (lf 13087604856) (lf 13087604856))))) (node (node (node (node (lf 1204357) (lf 927848738104918074) (lf 1204357) (lf 1204357)) (node (lf 128105521160359) (lf 9298140900131284402234) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605361344659) (lf 134153237332036) (lf 133605361344659) (lf 133605361344659)) (node (lf 9445859000902036996286) (lf 8117333094534983532580) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 11476885643) (lf 702640713149677584) (lf 11476885643) (lf 11476885643)) (node (lf 4094058533) (lf 74774039224328) (lf 4094058533) (lf 4094058533)) (node (lf 876647) (lf 6936714436824497684488) (lf 876647) (lf 876647)) (node (lf 3326257) (lf 1098968476817391652) (lf 3326257) (lf 3326257))) (node (node (lf 10537312403) (lf 864791188308672536) (lf 10537312403) (lf 10537312403)) (node (lf 8389107771) (lf 1004393987374891044) (lf 8389107771) (lf 8389107771)) (node (lf 7315742763) (lf 7674584201973245181964) (lf 7315742763) (lf 7315742763)) (node (lf 3309923) (lf 945859281344233520) (lf 3309923) (lf 3309923))) (node (node (lf 1319055) (lf 1134992876326813724) (lf 1319055) (lf 1319055)) (node (lf 15637995657) (lf 14965833776) (lf 15637995657) (lf 15637995657)) (node (lf 135805928259766) (lf 101165002326064) (lf 135805928259766) (lf 135805928259766)) (node (lf 107215269134360) (lf 8560280143281303289912) (lf 107215269134360) (lf 107215269134360)))) (node (node (node (lf 4630618117) (lf 131954281570368) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 113256140816462) (lf 11745452171) (lf 11745452171)) (node (lf 1794139) (lf 990902975072010314) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 6789203550022498926628) (lf 3285391) (lf 3285391))) (node (node (lf 10537279629) (lf 9297942718657935556624) (lf 10537279629) (lf 10537279629)) (node (lf 135802102669491) (lf 105012756250636) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990819) (lf 74771354484744) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 7305757421183091310630) (lf 3375425) (lf 3375425))) (node (node (lf 1269787) (lf 8053768216) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 1004411579561197604) (lf 532543) (lf 532543)) (node (lf 7449731119) (lf 7674674273965792755724) (lf 7449731119) (lf 7449731119)) (node (lf 3252619) (lf 114356457701424) (lf 3252619) (lf 3252619))) (node (node (lf 6509830173) (lf 102265856655418) (lf 6509830173) (lf 6509830173)) (node (lf 14698504331) (lf 105015306715186) (lf 14698504331) (lf 14698504331)) (node (lf 16846315739) (lf 846777894948012088) (lf 16846315739) (lf 16846315739)) (node (lf 878304192388087836) (lf 936852083834486844) (lf 878304192388087836) (lf 878304192388087836)))) (node (node (node (lf 11208302727) (lf 13087211606) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 138546787582048) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332555816989) (lf 120953527591004) (lf 53332555816989) (lf 53332555816989)) (node (lf 3408153) (lf 846766894463025188) (lf 3408153) (lf 3408153))) (node (node (lf 1187857) (lf 1080977169930895376) (lf 1187857) (lf 1187857)) (node (lf 4362543129) (lf 122606553563172) (lf 4362543129) (lf 4362543129)) (node (lf 134155989721252) (lf 828737105475076104) (lf 134155989721252) (lf 134155989721252)) (node (lf 3162443) (lf 93463052156970) (lf 3162443) (lf 3162443))) (node (node (lf 51129505521677) (lf 92369446420508) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197695649) (lf 1004400584578973734) (lf 141300197695649) (lf 141300197695649)) (node (lf 140753663541456) (lf 9003056020057410568204) (lf 140753663541456) (lf 140753663541456)) (node (lf 3383707) (lf 8117414167024857743410) (lf 3383707) (lf 3383707))) (node (node (lf 1368227) (lf 11275272288) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929432590) (lf 122607895412792) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139105067245757) (lf 103364026007612) (lf 139105067245757) (lf 139105067245757)) (node (lf 102265857007674) (lf 1098992666072973380) (lf 102265857007674) (lf 102265857007674)))) (node (node (node (lf 11342520453) (lf 138549404860536) (lf 11342520453) (lf 11342520453)) (node (lf 1466419) (lf 1004400582565707784) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 6936606350433440595976) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 891802893421166628) (lf 3309861) (lf 3309861))) (node (node (lf 936828446616682632) (lf 131951864545304) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103916399648939) (lf 14966489156) (lf 103916399648939) (lf 103916399648939)) (node (lf 1908841) (lf 9003001974662858768392) (lf 1908841) (lf 1908841)) (node (lf 3490135) (lf 936846584397054000) (lf 3490135) (lf 3490135))) (node (node (lf 8117288054694580748428) (lf 9297996768450533867548) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459221259480481796) (lf 105014769516586) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9224480056519836713138) (lf 91269397610534) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 981891930814890000) (lf 8117414170323392626744) (lf 981891930814890000) (lf 981891930814890000))) (node (node (lf 96218610196615) (lf 1080983769014026286) (lf 96218610196615) (lf 96218610196615)) (node (lf 16174948559) (lf 111063492804676) (lf 16174948559) (lf 16174948559)) (node (lf 115457138689183988937637950) (lf 1098993767732379730) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 107214061355054)))) (node (node (node (node (lf 1204359) (lf 131953878917178) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 1135039059975962682) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728661) (lf 1004413780866187334) (lf 1728661) (lf 1728661)) (node (lf 8658067521) (lf 801730896981262372) (lf 8658067521) (lf 8658067521))) (node (node (lf 1155085) (lf 783718703803252752) (lf 1155085) (lf 1155085)) (node (lf 7852236857) (lf 105013293711372) (lf 7852236857) (lf 7852236857)) (node (lf 1892581) (lf 8117306057544056471560) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 846767993437683750) (lf 3424565) (lf 3424565))) (node (node (lf 3691192343) (lf 100063611633688) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311901) (lf 122606552743972) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943787) (lf 8560036924712169029644) (lf 16040943787) (lf 16040943787)) (node (lf 3228009) (lf 1098981670956531760) (lf 3228009) (lf 3228009))) (node (node (lf 1269903) (lf 95668786692142) (lf 1269903) (lf 1269903)) (node (lf 1908873) (lf 134153237332016) (lf 1908873) (lf 1908873)) (node (lf 13872528070710259515448) (lf 114359142055984) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 119859854393368) (lf 9003056044246666379320) (lf 119859854393368) (lf 119859854393368)))) (node (node (node (lf 11074084997) (lf 1135012670153392192) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 16106913878) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 104576584825608357357895706) (lf 1099000918181838922) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 8117369123332002562084) (lf 3211529) (lf 3211529))) (node (node (lf 3154255887) (lf 1080963975791165456) (lf 3154255887) (lf 3154255887)) (node (lf 7010591510958326464662) (lf 909804096918732812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852597349) (lf 74774038839304) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 936839987327434790) (lf 3522881) (lf 3522881))) (node (node (lf 10537361555) (lf 119854821228568) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 936838888822538276) (lf 1581247) (lf 1581247)) (node (lf 16175194287) (lf 9002839847275296391180) (lf 16175194287) (lf 16175194287)) (node (lf 3449251) (lf 120953527566384) (lf 3449251) (lf 3449251))) (node (node (lf 4362346513) (lf 131954281611328) (lf 4362346513) (lf 4362346513)) (node (lf 14027415693) (lf 860290895269298232) (lf 14027415693) (lf 14027415693)) (node (lf 16846119099) (lf 936849887495585848) (lf 16846119099) (lf 16846119099)) (node (lf 89620667351068) (lf 9003002003250161090620) (lf 89620667351068) (lf 89620667351068)))) (node (node (node (lf 11208417415) (lf 119859854639194) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 630578720997998600) (lf 131403384971407) (lf 131403384971407)) (node (lf 1567320846287716380) (lf 127556167499880) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3391773) (lf 846766897147379748) (lf 3391773) (lf 3391773))) (node (node (lf 26939175837705) (lf 9298140877041540218896) (lf 26939175837705) (lf 26939175837705)) (node (lf 106115288719529) (lf 9932628016) (lf 106115288719529) (lf 106115288719529)) (node (lf 7047274567) (lf 7674692286165279014920) (lf 7047274567) (lf 7047274567)) (node (lf 3359055) (lf 9002812842170206535722) (lf 3359055) (lf 3359055))) (node (node (lf 10478164998020239958042) (lf 92369446699036) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1153027620231151776) (lf 122606687125542) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852679251) (lf 90169885982756) (lf 7852679251) (lf 7852679251)) (node (lf 3539327) (lf 97863783186482) (lf 3539327) (lf 3539327))) (node (node (lf 1315106069256880132) (lf 138549740404856) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 113813078204559) (lf 122608163520572) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664395965) (lf 120956211920964) (lf 139104664395965) (lf 139104664395965)) (node (lf 113262785265742) (lf 1098999263142838340) (lf 113262785265742) (lf 113262785265742)))) (node (node (node (lf 1006739467) (lf 837748699420622864) (lf 1006739467) (lf 1006739467)) (node (lf 102816619585683) (lf 105012487815176) (lf 102816619585683) (lf 102816619585683)) (node (lf 778319) (lf 81372987654152) (lf 778319) (lf 778319)) (node (lf 3227943) (lf 7748569349845961801764) (lf 3227943) (lf 3227943))) (node (node (lf 1204243) (lf 100066832859160) (lf 1204243) (lf 1204243)) (node (lf 138001394393259) (lf 114359142178896) (lf 138001394393259) (lf 138001394393259)) (node (lf 197920146923622) (lf 747678911399510028) (lf 197920146923622) (lf 197920146923622)) (node (lf 3244381) (lf 846777889042399280) (lf 3244381) (lf 3244381))) (node (node (lf 8117414157133615890572) (lf 864776898415689756) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027664488512300269574) (lf 1044940128319766570) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8389599349) (lf 91269398102054) (lf 8389599349) (lf 8389599349)) (node (lf 131954482741264) (lf 891813885987291192) (lf 131954482741264) (lf 131954482741264))) (node (node (lf 127004935774343) (lf 864791190456238134) (lf 127004935774343) (lf 127004935774343)) (node (lf 1974481) (lf 115461539381316) (lf 1974481) (lf 1974481)) (node (lf 2105567) (lf 134150351650924) (lf 2105567) (lf 2105567)) (lf 107214061633582))))))
set_option maxRecDepth 524288 in
private def p26684 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbd2219c47d086510d623e843487af11fc1eb43a986ce0ea21d6c36707590e9e1b383a6881f0da4207448b88f2122a243c479090d122623c8488a1ab070c86e50c986824352815c48120551c661088718a17b0cfc85e50c583ae431285fc1d9219142861a090bea0cb1894832509b8a324282843c1c9213541ae2ba9086a077076c81d50638672418a817c48120d540361a2902e88db11b48064265868a0992135c34504d507960ea81e487d3120c1f44449890211221ddc36d077501d60ed807487c7120c1f143e189060f821f3c48307cd0b061a182c0858b0d0c16242c786860b1a187c341061d0c261a08308860f0d04183420b83ae082a103c1d7040d08360eb820c850f076c143428b83b60a2a20cc36f083108160eb8204857f0d0c15f42c386860b0a804c34120110a3e0ed828e8513076c144428d83b60a3211fc1d9047d0e2e1b5838a86b70cfc1ad435d867e0d721acc33f06b111462408450889b1204226444b8902112a227c481089d43861b590e0a1f713548465099838e426282fc1db20bd14c60eb8530a1f300f4863811aa1ef13442c350f5825e43ce38486598e7e1962878ce350b9238ba877c40101ed19a63348190a1db134428690eb8956161a37bc70f0ded1a9639f86a4a1d314fc2a950e7840a081c009849f03c943960e3835ea1c7185c13081aca1c30184279838aa1bf033c065802aa1bb11e4312848aa1b704e40af50d9836e435e388815f0ccb1b0433250cb8386432a86ac5b50611123e23c848ea1a714ec29c84b8a1a31c2439ec73f0e79433e274850ca19b17ec30185e0a19711e4312848b20d20d3a864c36d0a4a12e2185c34106151c6601f805700f51a2e28b8083093a08c438c86b50d15008e00d802300f5431e00f807aa18b015c10550c389e213b430b50c1846a0c2285fc5b5061541863139060a17b18a41ae50bb8e4219063818640a173075c2748206861b0d0418650b7868216d418650b5828605ea859c61b0afe1742134c34504d142c619f81c706b142be26084fca15b0994855c5470a8612e2119c1d1010608ca1bbc4c106ed42a60ea820f058608321edc3bb07b60f32853d0a71966038469150a781c6039463a50a5808a046a1bac03706e9428e1a085670ad60c22850c1d1011208ca365c7030d95427e26a85868b83128425185c0a01713cc805509d8c52179a84dc0c701f1426619890978c520d7a84ac61f0699424e1b18375898e0dd2848cd27048e3c42377c4c50ddd423e1b5848307151a66044823081fb1d1434c40f781fa065c07b508d83aa01140f2508ba11613342648fe4a11739b42628e6ea11342247ea84cb1fdd422626284c71fad421e0898418855f0cec157406b80660dd403590858c7e1b12841c033005e3522832c33720c94206019837480bb0dac02e80d3071541fe015900f05060b0a346c7570d1941f623c848d02ba41ee38390798e9a197a83bc5b10b5e12e283ac51d0a9508260eb8208a017075c8054361867e0d82839c4d10a1906260c480eaa0e30dac0e480fb00ba03241c5506f839203f2836c13b087d0f9624180d307c941ae2db8411089941a635e870d8e1e1c32833c32f0bc541960e18350a0c716b409e82f2a0c314e430b505f8aea044c145417f818e072407a417d82fa064c0bf504d893a4134297505d83be01b482dc6730c7f1d1c31f50598a7e155a82bc6270bc141563958674a0a7172429750518c621b0a31dc3710d9618ec33b81de86e30d8c1b8504f893a413639387450e25412e28a852a86f30d8c1bc50498a2e14aa823c5cb0a59411627084fa88bf056422f504386ea4106297903d8d8e1cae39b872a8d0740f4341503f81be029236bc6d7207b1d14361503b8ae616fc1465039836e064424586670eae1c1281bc1210b1a04cc2d190358cb61c3c3a050338a7a155a818c197032a09a430582c4a05f14fc134502d8d421d5c39c502b8b661132298c4e9042e0ae402f820a8a5b14c4249852c8ab7408c08d45558aaa17f42ad5029892e13ea811c109020e06b280dc4fd0cf7408c33d43e58a920f92133c34504cd17ae241854907d117a62f485f90bd5401e0ed900680130024001901aa04f120c1f246d58d021c0c36a5015a02a1a0a367c7450dad18c631886ce800f001c00084e103dd409636790238e8a1c6a709c5170a2a384a810c7450d051b6636886d8a033145c80c501f800e000c28b82308ddf172c29746378c6e1bba80ec00900021c7626f83808c6b18d438e46d18c6a1b4280dc51507554066393852ea02f00cc018802f1a2940563a287268cfb1d1c33e4263868a098a809c67d0e8e1a12808c7450cf51a1e39b86868ca31ccc328500f824e0494015435f867e0d7a806c5b3028a1132076c0bf04da03b2805c0610415402619281c706bd1d2635587570e910d3e19b834e80eb042c145407180e201d40154a0394060b6416589ac9407270416789a6922f402450182db059e245a501d00914060b34497500985b20b2c16b891ea00f042c2b5828aa00b06540ce817aa007065c0cf817aa0030acc17241df839a077a7a8cf51053e0a4414e8e449fff3ffc14f829d1c691ff641c87fd04da1dfa7a8cf5105320a8c71b4f519caa0a5c7a84fff9c420a8c7874ffd85ae0b643d44ffb841e093a7fcc5ff0bf2053c226437386c60dca7fbc1c30699) (q (ReplayFast.packedGroup 6 0xc8c1ac51ab82762934231911c8e3b028438e8a328cbf116c32f471d8e3a264a8d3c23704cd1c7630e845b0e3a232c09c81b702be3fe683c8707091510fe17a8ff9087d1c7622d81b70c3a287409c85ab0cbe0fb451c871d13f602fc8d391a9141a09e417986b10e1a122a8d4c2df13b5469e50e85ab0272116c0db861d08f20d842fd918d234b1aac8d282f304f228328d2c3390d5618e4179811d04ee0b0a38ec13907ca43f41d183af045a293417a871d1ff31ad435840a193260fac30e81b708b6457432f870720f2028446988cb036e0c8c1af83590bf222ac16f815f026e04ec18588dd20be118c7fc40a187d606dc8ae870720f21c2432c861d08b6197c0508a33143a468e19183590592276c16f8949234628328acc1f504ca098c3059158a347047c0b280df025546760fa826922b3069416240a18142264a8abc289050e04448174ffb8646455a050c3eb0c3a116c32f8ffb014227048ce835ea1fb034c87e40a1814222aa789c03706f2095e05281898c9a1b32050c1b708b60fac8ae870720f2187438586510e0a1a3432f81890142027c8d18f19077a3c741268f131e2208b428a84c7143a14ac8ac872713f61b3c05f82570755468e1f5845b0b8618b430e865f064626da8cfc6cd06f13fee22d83eb0c3a197c7fd919f06be28ca8cfd19d1465004600886889ff7116c8cf8ffb07863c627fdc5c30c5a467c1ac8f111e3a093c7fd821b043a3a7c65a8f1b098e1cdc27084fd89fa468631a86c4a33f170c31683eb0c3a116c32f919d864628728cdc0bd0799466605e90b4a32f245c77f5173868245ca8cac03d232741f403d5191870e0f8a8c7c46f0bcd4636382848aa217070c885518b869e05848c4c6630d7945168a28378a30f189c82c518589a608748465157a2b208d41af8193032e455a8c1c605227146060cb835ea2ff08d485b5155827245520a0c13f028200aa8aac31922a945f60e49096a2f705140bd5179891e43cc09a51778bf6180c2f351758a6e0f528b9c5b9061615be2b78616a2e3071c8b7c62b06bd095e29b8256a2db027c1e5516b8c6a19ca8b4c5fd04d1459e8a79114a2cb148c11f51638b7a0c328b0c22d0499457e11a9139033e42da8aec45b22b718742465159846a17e42fe830d033e44e28abd1390c0a0c328aac5ab05e9454e228905f06151ae639a86b8a2a3142c8605123828a448a8a7c6bd229b1c34247514b891e43cc0995149858a245a8a3c6350e51451633c86cca28708e42935141869a4404099513fa01e0b121ebc0c307ad44f62df8450a23309b405f834f223203aa89dc5b9028e0a141875139846a099a89bc661226b19640974669a0f219a23a9c50b0aa919963328752a26701e407b51318b061782897c22d049544b602b8208a25741441c0418983120582894c4e90411449e0908132a24b04ec22c85a9087d448e1d7844ea2434154297511fa2220f5288ec3af029e16fc227511b880203e288cc6530d79445e0638266a22b18941a75113807e0792888c3a30795443e2c285e0a21b41ec0b0510b8c4a0d3c884d0690919441e05c83cca20b00fc84a5103a0f2195a880c65b0d7943fe06382350a7e099a87ec54904cd096629b8258a1c718dc36450dd8e6a1c1a860c3ff0aa9421e2009086a15b1b2c33650a9808a425626981e4a1031c4c382507f8c721c1283ec05300aa06b2836c53d07cd418600e807aa0bb38942658e34a0a71874821c45b091540e629f82648d671acc3885031822615d41464ff7868a438a345c1d10d150f6e1b683da8ebf42a4104475d868641fa3adc47920711d661b190428eaf0d148564755836e41f2035c36300d51d36018905c8e971314829437780660dda3a3c5b120c11d161a290c08e7f0cdc84a473786c6420234cc5190d311cce31585568e3b11ec836470f833240c2381c3650e391bee26181de86a30cdc1a84257867a095a117c1d1045d08c60e8823081db06fc076448d88f212321bec36506f90e0e1b2838285630cec15841f1839e07c20f6c1cf03d907be0e781ee83d7073c0f541f3839e07ca12cc33d04b10eae1b383aa855b0cec15642f186720bc213ec1d304f91b0619b8ff6869b0cdc1a6434b866e0d2a206c36908190dfe1b2837e87030d941c0440986d21022205c369081510fe23d843e87ab11fc1ea466b8d8219aa35fc6c10d7d1ace36086b28d531b0435441918e1e0642331c70f0cc51b8e38786e28d6b1c3c37d46538e1e194a32dc70f0cb51a5e35a86968cf31ad433c464d8d6a1932321c6b50c85004638180108c971c0c32546f18e061bc2370c7330dc11a7e39f869e8deb1cfc37a451b8e9a146a39ac74d0e951ab63a686ac8d3b1d3434e47138eae1c4a31cc7570c711be63ab86f88de71d5c37946df8eae1b7a355c7570d551a863ab86a08e631cc439a47018e621c0237fc7370dfd1b9e39b86e68db71cdc36d46938e6e1a4a324c7370c911b963a386e48d231d1c348466f8e8a19ba317c7450c5d1ba63a286e88bef1d7c2fb47258eb217da38bc75d0bed1c563ad85f68e271d542fb451b8e4a146a24ec715093919be389849c8cdb1c5c24e41918cda0642335c66f0321199e33581908c73199c0c840118c720042319c633002118be31780108cbf06dc23c848d0e0e1d3432f90da87b30eec1ec83cc85e70ce417942f58672) (ReplayFast.packedGroup 6 0x2eee5ac88c5097a14ac394863524bd2d4648b8b8a96672ccc3964b43a46a1ca259ec4bd09be2ce627d91470a552cce325923687571b641d54aa583ae439a174c8c516b20ba4102925916920de43628635040a493a174c8c516b2496c1748a8f1506299e552837885d3299c90488c524b61cdc362863516b2231492d81d706860d14174922521cd0ba69108343067e2f1c10782e894cf23145ac922124b22d245998a6709be2c6639b8aa5a46a1b12462cb5906860d1485c8213118a2b544628b5906860d1485c821724d62baa462c34316b20d1485c8217043223145528b19054229e258ccaa5118a0a845528031118a13341a18b59068a42e410b923117852a964628b5906860d14274820d009242e410c821316322cac5978a67163a132c93683790d9a190c0368aa501ca2cf41df83c3048a2d345a18e130b921d6258cca67163a2cbc265926d06f21b34321806d154a03949378b3c918b23145ac8343068a42e410b8213165e2f0c60b900705262ea2462c8c506862d641a290b9042e49042148bd905262eea462c34316b20d1485c8213043249b4274820d0092299c5a888c5154a23368f5806c918b0d0c5ac83452172084c8038b2109d2083400f8013118a2cac0b8811a918b0d0c5ac8345217208641098a6724422ccc10b8b27163a49b41a086130352066419f834924de0f9c59e80fb01ca231446682ef07a22c649178b38a4df0efc1e18b3916862d3428a84c70b9e1d62936c0390066299a935c29324822b92934c083010a499e5bb922f17ed2a9658e80df154949960198379210a01b2931c039099e18ea341c68306f149861a08343119209e445f5249805e492292fd22117e2137c92d84fa978f49345e3525da4822ed292dd25b1812131c62f525b897a130460842058422081292cd2590986130459752599812133c5a452578d4a199a92ac1050c5d494e09091d524a340d4097524fa4422ccc926c4df09f5492e026806ea493037c0365247895e161a922d211164d490e10a8204a46348c40ef524186820d0c1a2923f85120a1c255923d803e083291dc3410686305c90b8ba8a473023c11f52378106029291ac63509f52a0e9108343068a136426f820d00ae2a0a919c4a9041948c633b86cb0e6d48be1a08345245b149404d823ea45745ac27d52298a2e19ba8a6c20f21191a9e8a686a6a0b7416c0ef522786860cfc17052259692083c5e8522390fa0b4c44046f18de219da910c343068a487e27980610419487626f837c875b022428c83aca4371a9c32d812ea25f027c8975219897a14aa90bc56b0511485604180a88467145c11952138c9219d2908c343067e0b92907c4df241b01341c1520b89be42ba904c343067e245a5acc343067e0b9448b8b58a40f170c0a98334a40b0d041a18289050e128c00b81e4a40700fc836c4d503c908161a1834500ae08121fec3fd20d91cfe18e873ea4030ce42d58712a3ff1a8435b51fd807218ea8fdc0391b1547e60ec81d704c915be2b9856ea34f00ac86f91a6a3ef160c2c290aaa3eb099c134823903f212e28f9c197204d45d60619174a3e317ec3058552a3df163409084348beb11542d4861d036e457419085f4812b025404583c8a3db012c019806f23d742141b951e98b1a048431081bd025e195432c865b0de61c243a08435091e168c1bd83eb09ee0e828f3c14f0b7e11322fbc61d0bed479609c85ab05e5478e19590b6a3c30cac2f351df8b2a0b1a8eec45b02c1476e35687248ba743742e946a985621aa4388510d836e04ec22b910d0915474e16a91d285630b5408f858f0561476622a88faa3af06f409951d58b1a167a8e9c11f23a318848a5c1bd2295473e0dd831d0c3e0b5c1a651cd82860c328e5c94d08aa24fa51cca5311ce0fb451c51c98a92034c1f351bb824646ea8e3c16f204513f627e8378a22b070c88a519b88ea179a8bfc475233541fe23791a28403050c8bf40cf819e0804134412b88f2048483f848e81b304e419c81b3238e056c06c80df0cce196409551c78cc2197432c863901b604aa8e2c04b03e129362a48a4ca387098c0d282c6a38306c40af5137a26e05928d6d1ad02bd04fe14d8cc08143028409f8a328dc31b8438550b5817a0ca485a51bf8b260a328dec579085946de13c90629a8b3c7c6a280df19cd0c96091832491bb042c14345f7891617d686e85d0864b11f419c859104f20abc35485f6827f11c42fa88e3064a232c8db8471065a02f40bd8145027e237422a88ab05be230414382791ead46a686f8268a34b180c226519986de0db42254a4d81a609a22fac94914a646e40e0861d08f211c42fd85f90bea293422a85a909161c2438287070cb21cd42e891a5143a0c961929198a34b1aac09e9063052a09e4506812f031a46a48d251bb8b220aba2fac145038211c4891844f089a28e41d1840507da03045218121091e1c2438286f50dbe10cc2fa83d4a3730cb41af51b7865a0d628dac01f0235440e881815aa367027c1e651b185be0d842fd85fd233946be3328160a35b198c35851ab88c6468e1d783c481430284529518d8cb2199a050c9930142239a38ec3a3013e0f22050c45b036e1c740508a33231a457438487070cb241e48d183231e2946361f68a39235a3fec4fd91ab017e0cf48d48a0d08b606dc30e8479231a18e408f8948a35b))) (q (q (ReplayFast.packedGroup 6 0x2a8c3088607035617fc0cd8247048602e457885e715c6099c2a9835f0b9e290651a89fd04da23a2054c0a914b6290494b8add009e319c57b40a994b62e04520804f01524a5c58d8517097a2cc401b91ea8153290452d8427015142b68d090ae8b0317242c04c03885211825c2c3630a2e074485683748153013c25e9297083e10a40548b791806162c6038c1b03a2145c1b485c90abe4132054c4bd252e00dc1bc86cd0d8e19343958c6716fa2e1424084830e96143c1dd807d004a02a40a990a498cf00dc633519f86c64a6431d4c678a2e318e25e91ea98ab145c59e4a5b809e296c2608c1494b7296c01b8c149697094c9214a5b809e296c5a54c4d8d3a0a9a52dc6c50c6a13ec24184e109be296a61ec04b0e99309e366864d246d30365278bd388ae29525c0ca41252e013c56586750e5619dc365803509860de460a904916f12d2e1bc8c149617042c08d4acb806a1bea549c3d103e529068b684271481296e61590e116d1292e27084df162e438459b4a4195ee2c4457e8931806e49da379c48309c2137c56c90e115f51b5e36b83788b17120c27084df08ef2d7c8708bf488c3120c5b590e1185d10f6240927e886b00dc054840d8c9a467a203c4390ac50e06085828c84ab438c2b1404fa51a013a0f9c05109c60e02027cc0d009e09540f98bd284ab319c585841f189a157c2658931084e31541b886c90e62318c2e482db0b0107ce0198a9300722d2c01b8acb0bfe066c10d824706be0baa080c1bd0c42122c043d0d10b45013e9488b0b18ce4a9c2af8a4b09960de436487010d861ba4808863106c624c452d86070bfe11dc16d857f084e315421c843d187a4a5c5c0810108c206c402785e11481013e0e881210b1a101c09786550de618e421a8087009e18ba080c931037a188494f89310c4206f452d8477090610340068101025e195432d86390e82168c2c5858f0706309c8708b6704aa07ca948cb0b18ce4a9c2af84cb06f21b24398858125224a92525ca4b254f313420f8b0a94972c2c52592a5884e3152951c121037a1874950d0f50915292e4988c6709960de436487310abe1b0c374840918c6114c26586070bfe12042e485e1149616040de82db0c424a7e81b806523d14a7636b9092a11f0164847529b895e10623acc4c70eb14a6639686cb06e94a5e2408483252b026c29283baa527042c943c56b051924c65858427126210a494349319262315424088f30336068c05e8176a50f31546339287252317246315287926218442ff85531295472e49d842c926324c4585493b890241aa498c9311276472c9438b4b18c6303426491fca50f181c0d385ff0c1a42942f0810b09aa0cbc8a682c705c9472e199893b8c0e17fc2f34931a51a24c49438c6692634a346338c55090224ec8e5857f17a617fc0cd82d906c224c249dc9470afe2512479c8f3252224ec22d8940a523115c22c8946a51f15ac2c3528d88522c2a945d06b08594a261628288a50f181c2ff85790bc14a1630885ff0aa5476e2d691db236d4a0e270804b2503094c0f7527f821a106293ec10b214941ae1b7906aa4f713048fe52798b7e053c18652778a2a49d626391eaa4e74344245527183ae075411251d9a1a2167a479c8f323b223d2937c05103dd49b62749258a4d71ab41794c8199020a6c63e526785ee0acc143525f8b66112292ec4bd249a45ac0ef4103810a0292040c36902060204317525b89c2012c0f752598566082a927c5b50bc5491627091c4a48707bc13986930cfd48ee871837895670aac5594b13a4c62c4a91acb1324c62bca918d0550b3d462e0da918aa45f0aac5ea4563820a158a910c4cf0072077a2b1c563081d4826267920580720de2842c5170a5d415635f8742942f285c50d845712ed2eee5dd90ae962748249224b0d86f242140374ad5873e089254fd221153e0d041a188dd15a92a7e5ac905516262d645868a9f048e0a7c5774b0d86820d0c1438289095e0d14012823f240a2c3482a8b59040a18243098601153e2bac56d8247043a178c5778ae10aa6172c12989fc961b2d645865225a02207ba910c2772442133c266923aa44347f45e851eb86f240f429551478aba0a228a2c04b24c941561a08343242d2f66012828697a32bcc5acc34106862372547c25304e1231633c86fa8c77145c3a5420596b249045478205118a130c5e8863b17512f46547820500722ea25e3d0550a552d3603690bb09f52a3e5a68205118a130c5e381df0cea1cac5474bc7969a081446284c303be081446284c322892d36102803100720a4c53f8b5924862f0a547c205118a130c6088bd90a5523164628b59151e490c5e8820505264972547c8c518be23141028a8f006213245a686770d960de46044b4d840a1324541c03103bd0ba628b851516fe48bc61d420596b208141748e13169a0ba44628b59228e47ac5e38033098e2a3c541824314de2ce628b8b38978f451c4628b5924422f1c91283bf074148965ac922117ee2fc45a6851516791b661e880090db240728f5d14705d249b4597514796b208161028b2f16b208145a688c5169212f41a1834500ae083426c90e789f62eee39086cb06e12d361748bbb1699384e7098033005e2ada709ca7f006e29725ddcb59040a30440198a9485d30ba460882e9178e2eec5ecc5170a2a499a5e3c8c51811) (ReplayFast.packedGroup 6 0x123c383907921ea45e40c380df02b5476e19d91daa1b34364246533d837a06e4453533b8c42276a94fd29f1ad9194602c83e281d31944074533984ee428299bc45b063e41a23aac1870ea94cd608f82ae8c6701b431f8632a213189488483fc8d4f18840de86a6a5334a646b851038362440c097533383ea0b92353c6a705614bfe97f924ca17742ec92640b38166403a998c58f05aa168a8c6d18d025d4cbe08881ac826740d4099532d8b9e172c7cd532b863641a2809c2531902404c34c53298c424c9e09990350b3d4bfe38d926fa0223202912d2250ce1447e28b852b22031c9c39790210cf2407c0ef4c8189c649ba0c2c70d0dc6121c2478453030a447a0c1c11125fd0606348910082cb3204646416382c606040b2413588a6179a098c135030604c2992c18702bd0a9613b82a4a647116c5b3907b02c94c8630e865e80bb438402e8262a63f11c41e5531d8c46450298dd31b05b60b3c43e531b91820b34443531985b6276a98bd31705b60b3c48e5317941a0b344a45315925a0b6c519514183764502989c4690bc14c460308208a5db017c97652e393b615fc4ee40cb81964b8a987d0e107414c36270925b0cf613ea8ffc623037647fa985ca2307da28b2984c1bb260f0d3482a85a2a60b048408f8a06a3b315fc8ec848e8143028452c53038afe186c0dc9301a4a2167a97fc2f905194bf64b392fb837a047c31090f4a5f3186c2bf859ea5ef10941e652f580ae015416352f38c4206f424752f19d0e0a5471e52efa07a424a0f7d01303dd4bb615c820aa5d700cc3ac52e98386453a8ffc2b123fe0d32973c0e524c94b960dd914ea5c7023c13150f5a1ea123a970c32705194b7e09792dd830e056a96dc1a501e941a686a906907f9453e312914f07f942ee85d806ca5b307241b052d789c213f296ac04d24c94b4e06f8d3ca5a311bc2f05137836244da043c087091d4b3e32581028c93192433f40ab8b1e168a053c0ab0006029a966d0d1091d4b2e0638262a59315fc16c8f7ca58f064c0cf80f4a58b00cc025925b0c7b18f403652c3892e4862960c4e109f61c6c39090110d96001c1bc5259806e299a58cc4e1163148a6159922924b14afe251849f0566496400f828e89fb130427e51a7a3f2469a8fad0ab23e945e60de9178825706f409543db8a3a0f6a3aec4b50eb916062628580970b131c5c252bd897a13ea8eec1b723b944660df91188cbf0c5c32f529382224a4a3cec1b70f39412e22b904aa57700d40ef52a7806e0de28f2c4bd2499443e237910ea2bb049c953512386324792100c32b04012d9e0db915c8d8311ac891437586c60dd234cc1d10d310ff631286c0819303241fe446d890211b2525ca4b16cd4ae60c9819f01f13b2626f84e11d914ade2608736a56b020c28b8230a567132c1bc52b1876603341f152af89ca139c30b51b9838e46e2157c58f055d4ab60a2844ca557182c302857721a54aa628e83baa54f07ec16252a589c207ba94fcdf3053636ba94ccdb1053637f2882c21f22094a4e0d181a1252315bc146528d890603240d6527f837604ba3cec45709151e6e3cd879d0971490e0da81bf037621e2376c6ff0dd948de13c82a4a2fb0cbc8be51e38a8212e28d0c5fd0c0a1782847c4030aad412e09d904aa0b706dc0af504b836e05825b1c2d305a22512554c62123a92a1e38886bf20c9292e27b86f301522aa42948b17083e2d9426181cd06ee0d942c58a4b16d6157c5af8a8706f21b0c3378b6316d12a1e01c8529162d11de000837888c3128c0f2437786ee130423b437788ee0d8c2308a8706ee1b1431a858b09f5307e1078c0385660b9a462c8c50e452d8e2878515159e2d8a23bc48308ed2d8601886fa88c31184525c4f717d511861ca8c03166e2d842308a4b095613dc379829b0542468482d82b300e9300e5b08a4b093e08448894a4b89ee423c5258529166d292e52591a123c6416c27b82a118061bca525d08f16c2015c0d3860d04ee292c82d82c3041608441498b369497423c5b08215225a162c30881ab09ee14a459b84c304ce4a5c57e8c2b183e1c7c395904a8b1713dc2948a4b092247f42c551e3a11e478a914c01f0515468624191a0a3c72d8410a805724b146865d690e116ad2a1e2418a8721c229b282dc483179243845ad406fa0b601ba880c67303bd431610a90c48c7b404431e4c6b808202f408d4a4b8906292a62ec1d104a61a625f5c4290de52e06159828895fb130c27d4acf8902120c556c09107751bce2948ad7009e49ec57b4529809e14a45568ab10de62bdc2608b1107822bf45a1904a9563109c2944aad8a5202a42138aa2955714543374a5b83a212f491445298152013c30385ff0346120c52d8b810b8617842f384d50482091c8f18aab159e2ab49498517097a2ac429487270e52404431a8beb156a317455490e1249a2af262ec4e104a60aac0f64beb897a091c8a6904515512e0652d80a9170210a45f58ad318d631742e7824717dd2fae88085c90b9a2b3c1238beaa2032b1c62c85cb048e2f925c0c0a90c22181c2ff819b0346154c8808b81158e091c121835f17ca0c3451a8313143d44062408a4e970317fc0cd81a314aa29145c091b9146a02f40e1862502f6252c1888c678242303616b8bd3825e44041a64b8197a62652583cc0d1329296e5838b110152)) (q (ReplayFast.packedGroup 6 0x1d7630583ed14461d748d840878c4216340434135a7aa142c51981350a1650049f94135a7aa22449ea850b145a4f5428593f31466234428592df09ee04d42c688d8826b06f430285fd0b464c249188741062223a4386813509151d769a980b101761d72448c89111a60b6c440489185ae0b64443488d8b1e0b4c98344e589ca488c16e82d511711396469888705a22302050c50b01410c96197909c81570c7418d889c814302f445882df072614241cc821d042e088416484e527aa028405584f7013e14cc446831106460cbc192894311ee4d744a5432591220c944c64891a06e0c944c3488d87260e6427293ee81574f542728221042e08741cc8509072622c416f80a105920e4c1cc84f7013e14cc868831106460cbc9fe862101561d0439c86630cb61aac446833d112221e49ae88889123188423c81bd115e224444e50d189ca13dc2fe824906be023c28f9239035e064c0cb854b27760f8c82f90bf0ad60a149d09357085a114c9fe862121a2122a050d3ef068e0c44197835301414fbe2fe824906be0764047851f2472064c0ca81970a964eec9f683e306da42fc14293ee91634f5451982c909ee4fcc9f884f71161500627b93f1945a40dc51248b191b2163445852df8c462342881c26d13cd434686880aa864b4c148818325027215fc50f48b191324fc446848af83624b7a446c88d116222bc45b93ff84f2448a9fec8e5110622f49bc8896a7f718142fe9066a7f323a499b8898a7a315fc9e853f1836a4fc29fbc70f030e46229faca2511b128b651688e0944b27d41368a24a06f18840de90370b1a0394043492f925e09b448a4a2d945a09b44fc4a3391ce28cc13689fa917723449b788988157168c055858d11754fce496888504da244a9f8c31b260d4fbe05d802aa7db0e1c03153e7849a4e5430293ab27ce4e3a9f5c36127d3065416253e7850a00aa9f2d3e311cd44c630285fd22614f8e44c88e926f222fa9f0ca5314b2116c4c953df82b222729eec8e311d6116c44d53db8ad2427a9ecc27923594f5e20183c8a7ab01e49e253d3a6ba28ea9e8c5ab05594cbe3098611021e4cba9e7c98d14aa4de450453cd8436084416253a7812e4eaa840d3c3145a27bc9d38a11146a289423c848f067a16ac2c69080a79706f49944f698c160b0c9c28224869b188c1a64f559ed20a5c7434e599cb23d5414d8fb8a79313ac1c553c78c0a17f48c753c588024e429d7d389275d4e2e9c58a11062a25f29e1c6210c4628b2515c45714554f06529894913264d9c52c53bf853636ca983c623260d4ef609c8ff8a7771814122830b27554e962639144a62b4c5416c93a4a613188c98453b9898e4b529dbc2db26b9281e2c6858f140d4ece0e193b2a76b28b48ff8a08a76706dc0de88f0a763184c308855aa75f28d49d6c32112f94eae28f823ea753071405a80f4a74f28b40de892ca5b7065496d53a585ae25229d1c021003a004c0fd900f00c54e8630285fd0b06178a9cfd15d0eb91e5e7fe883d05b61e5a4bbc31306360c744bb5365832a4d929cec1b123594e6e49581b112f54e66090870ea72f078c26b539583b2075412553938c0a17f423285e6a72302e407b538f849a0c2c11f4a058b1e281250ac13b027228529c6c4c724c94b2618e92c8a31306d418d936f2312056a9c5c31b062625ca9c4c31b063a26529c2c6130c0a18442fe9384a70f0c3c19a408d8ad6427a045c08d011606b217cc11105f20a1a20bc41708994e16861820ca70715e42f15381878610b29bfc42508364aaa9b0c19526c14df62609264a6f306c430d857f26d14dae2d4845902764daa39ac57f0c421cd2448c891111e16ac2c79378a6f7047c2c781bd0afe4bec0729328a6f34dcc38a4ff988b63fe48ee5251a0f6056a91bc58d024249442d14325a60a4de491b81b9119223a446c85ab0c360c9291bc12f26d2195c30d869d246e287a9bcc8bf141e281c0dc861b24a54dde16a82dd14014dd630285fd0bc54dce08f9134a6e3114c21651c383b2075c0ed91c2a6df06d418d834ca65707041f6848e8d370b6499542ad823e48dc13c82ad0d354db625584af0a954c9618d81b1069a1aec35e86590cc64c929b5c15f0ccb19948595369823e163c980412785860b040938208a5a318142fe92d0a6cf187422d9350a6cb069407d5363824246329b0c1a501f148c616e91cf0afe48c29afc31501b14d7630d935ca0eb41d41e2535d836e4d3a8cdc6050bfa466a879d0f309154d6e2089359875e11229abc04102354d56238817ca6a7075c0ed82c0a69f0c849a753518362122c38487070cb241e4992d325025d4d3e22d857f0e6b1cd424551e389ca14328d6d123063204e48d651b18a8a478a81ad03524fd1c3e0dd870e97a707dc031470f86362f4a2bac1db06de15d425c45ed85be46c40fa870e8b4b07640eb92ca8b4316942f685a0a69b03540d6534b8afe188424387358e121c1c39e87350b3e17c48595141824245029a4c47107994d1e032837b07414b9616e92e4a297048430e914aa68b141c860534389aa3f929a0c621091d0ab635082ac85e3009400f80d4855b1aac156825305e112260c3815d20f612223aac2db0c421d5487a412d86422d9c22d87090e0e196483c812d030e416a991c3212645174e310857f08b62d9c19085d2a67f01941135179837a) (ReplayFast.packedGroup 6 0x4f0c3338a290d3e45e41f583ed20fe288a34fc3112725199e0dc845702761e7438487070cb241e409880df02b9195e9ea93f3146617bc16d86230cad063e9ea93f30bde28cc38593af0cce063c4be46678c360b6c32bc26d12c64e6451246558c36410a2f7d3d511324f5451993f325be2244468939911b112262bc9252831f17cc516418ba5be494c46c4155a7aa14cc0aa831109120c8c19785ef0caa062c48e833b0b1e0b3c47b8925129609e42d5861b031d062e0c58967141e28242f9c2db26cd062e299833b05aa163c2f9899512e6186c13c85ab266a1a8c35286ad0e2a062c17945f385aa17cc50f937b143117ce08f82d504f204e49af93350be649ac3514655929228340dc8993143a296413c93088bdf17bc442418fa2461abc35686a50e4a063c15745ef917e17bc98d88b511924f4447445ef9292230444d88cb11d606c413c8541a7ba46b2244c15506224f5451993f3126a17bc2a0832b0372047c16a8489025e1954350933504f228422a0c5ef27aa4fcc519893502aa0c440dc8541091228d22f7d3d527e624d451982d5117628b22a0c61b0b1e0b54918937912f912262c782d5260e13dc08f82d5263a47fc03281e7124d05562fe815505920d6c48b41558eba1a7c50d81dd27aa12245168943131a27e4504833d017e163c08f85fd06be064c0dc93cf0e1e04bc9fd86570cb215e434e9301054e17bc0aa866689131d7434f8a1b03c607840ea80a127aa17f424493f306b60d7c10d820f032606540cb893f01c603941f68c7718de1e9c48988f712660c54129854123624fb44928c7104764f9a49fd3f303822532244c69f0eba18144c0893f03824d0438486590c0a4bec97e935d026204bc50780df064a114c24449818eba1a7c9ea893526f64f1c385475da7aa17f4519835b059240da34fd3d50bfa4c6c34f875d145a250c44b835f0362064c4c0475d8d3e4f5498d860511761d7498d88bb0c0a19849f248bb8c424fcc9d9893526e61aec45d4a1b8142093a4c0c8bd023e4ff409786550d424cd413b82792142231a49ac935117d24be18a83171301249e172822891630c849b541358642286a050c13501411cfe2bf861b037e0b6439f82a5a0aa4752050c0a111620a92387c98d1412047c387812f0bde19549af86a114324ce499a48b18c0a1982387c11f0c0a17f49b4812f0af219542f286a108a64cd414c91368dbf06ec0d88892814302844a186df0142294c16d81b914aa186c2bf9253147d1c2e51a826d13f91b7e9ea80a111c10a969ea80a1145903a60e1848e814304d415280a1013e4f5430285fd0c161b7c8dc870f06b60d84188824706460cbc0d78195045624bc1618065206222c49f082db01d20fb40c68995130e15fc2c681212651063616d8621221a4d3c9e99351149e114c9ac40e98c42123c8e8870b031a03a2458d22311611c3e2fe86df23720a9416482df0e1e070449388f70c4218149a7866112952536310848f0e121cf447b891d269e163c4a5859f0af24fea493c5fd23720a943028927127f03941f6893f12ce4dec3308994927f070431081310cb21c243ce848b08a60c940e08621269e11e49e98a0f149e047c88e935f143d249e0e0862125f6259c9a78661141d1c3e36f82c90bfa46e415293d50c0a1c3c3aec879036e18849a7866111111c3e16f82c90bfa46e431081bd27c622fc19793750af24da236fc2a501424f549f987fd0dbe1c3c05e875c91f30c5c508475d85b649c40de8621013e18142fe860b127e25f447c894d22ba249c887875c929b18142fe8935125e4da412393828e1f02f49ea93f3037a0a94310809f11221c3a497c22b044a015c9c246df817a0b2415293d527e61ff4310809f0c0a17f436f892f127e25f441b892707da288c237910f226246c2493c1bd0c4218142fe9179124e1d5249fc26d27ee258a49ad103140124be9ea809f054a0b249f981bd0c421c3e46888bb11321af4387831b0cc64b72493c4530622179a36fc2c927e606f431086df11f209b44b1934f13f923e6310897d269e28d236fc2c927e606f431093f911264d3c46a42a58142027c9ea8605054a221c4a48915125e14f47b489350dbe42744a646df8bfa46e447c86050c3a0c8432f8b67124e1c1438383230dbe41e41ad835f22ea412c16f81930746454c49f42a5817a0a9284ec32f0aaa0f0c84e42a5826a0a927b4c3eb0aa90a9615281bd014217f4305903705920d6c1b09317048e0c8c197819522ba4e847b450378c0a198452c899306424f0234fd3d511cd1986197846f21390ab61909366854b02849ea90c1146504d686080a18a1617f4050813506c206540d7835b065e0c8c18891b9013e182c81b894314a60b6c4fc8a19131a295409c857f0b56056c156866114121a7c15282c2a06f43442fe80a1026a0d840d7835b065e0c8c18891b9013e4ef49f082db206d4f8647b8925129604e422d85ab0cca477281bc62109ee40dc522934f130d4ef62fe80a1026a0d840ca81af06b60cbc19183112372182c9e0931705864e8613b8a1d14b2264c984d3e12359434628585fd014204d41b081af06b60cbc19183112372027c9ea88e721a2488c16d8942a447188416d887911124ef443f50d191c217f48dc835b065e0d840d788e71163188444c934f11d104d69ea850b146604d4457c2db27e5)))) (q (q (ReplayFast.packedGroup 6 0x1a1433e820519022fc41b38b7718222e4c56392b520421c9c28b921918120e5c1b38b7718222e4c56392b50d12192c934809f14fe384c81f4367868a0d049168bf718222d1c55b851517260d9c06f8a7f16fa2cbc1208bdd17a22bcc5d44b7d89922f1c5144367968e2adc1a28341245a2fdc6088367165e28a401a86efa59e19da1b3c345068248b45fb8c11168e2adc28a824117ba2f445d48b7d1c260d9c0818c170c9a1cbc3774b7d84822f74579caf316fa0a6460b4b7da1f6086c1488bc286cf0d141a0922d17ee2d1c55b926906ce08140e78a7f1c26012c08186450c5e04145ff842315e52d1e1218b2f048a2d1c5ee4b63804a005408d4b47813e2a7c14b8ba8958f08141298b76837f06ec0df8882951b1aec39e86f50cb20b7431091ef0242168c55491d7097e0134812455996c634020bccb99151a18442ff83eb0ab247645a38ab10c0e066c0d18ac70486091c5f2830d06be05e49c54ac797320fac1e64a8d951a31620c4c18906e52a3660384c718722b1c54686c70e5647645a3824320922df2546cc07098e47645a38737220a2a3261ccb9907d646ca5cccc45173247642948b46973331645cc8c39180e47645a39105151a131c28a92138e6e1b1c39584c70a55483e16689349733301c8ec8b47220a2a340199297077e2df45638c590106131c5cc8256984f037c61351d9a4c6301a12bc2570e6d2e6606f8b98a3a3157c20741ef83de08c28d7d22503bd0abe2d58279059e0abc2c7873925f11a863158552855f1a8435582aea347116c0db85f6a27b06541b04547868a151c30b444f889e1b4a51ec14d22791ae6196916e8ba346bc2e8434d8ba21ae41a6444fa3a211e423e847b147a0fac8d143b98b6e12e41dc844ea3a311f423c847b08c628f28cdc5670ad24ab28bcc14f0b7e0c2a898c36d226144f60a4802aa26f0ed423483c4a2630ec425c44518b661142816c14f22791196232925e8b774cc48168a348b6f16dc2dd84b8a1c700cc26590e2946f189c2ab43a988fe11ec1d446d7806e1b5c89b46db874e44c422e46d388fe11f423c8a3687531b4c31886db0d860ea40018378a26f11fc23d91369587108456150e386f2438c8b3c47b08fa157c20446ed88f611f42af845d0dda102222ec47b08f211728aec47b08fa157c8ae909288bb172422e515da1c610221d3c47f08f614541d3515388fe11f490e5137810a0ea2898c6cf0df9448e318920ea23b01341bf46e78dce19d281ec4752079443e314835aa213444c24f912ca207070c88450dd9ace0a6c6d645718ade0a222b6c5710ada185a868cacb0cea1a4c1384181830209c23a4c61b0b5645543a485d0a1770fcc850c6e70d8d42762b385650c2d0a960df8623054a0d42840c5b726b5096608b811921bd030e0618258a04b1aec35e86f50e1a47bc995924d204a1c0a2d1c58d0b4541fe16e906493432684454826d137d13be2778616a0bb3c2478685c91e1d416e8fc802b21be015c134426b83ae09aa82ac36d07950d3e0df834ea087484c90a503d866617a281bc4730bd13da630285f90aa539f6281850720ed34de23785e898e318142fc855698df0bac1604c27809a12f485d4b6382b23662523ca4714aa11644c64a4f89824a9a47cc4cf11f11b7e0dc86de946b0b5499a43d78a6e0f5a514c4c925752896279931094470fd483f4a1b8c42122a506d03d06e1282e01b8c2706f1281622e86ff8dfe1b1a4d8c0391ad9260609d8139136113b606380f4840f13b4103494d89a6478a49fce7d0d323872493c04b009a381a47cc4c709823a4a46cc4c30992133c7f048c1a0ba13342678f2c9177132c93247a7898e422a360c6c10f4d1b863709174912b0b549b447a7a7664e6a351cb630d460b7448d475d8276115c82d47158f92115c42e470f8b1a2812385c1c30c4a459a059c3af07c502b605680b28d834ecc0dd81b511e91ace05c83c88d5f04342bb46ad96ce1acc8aa46a396c6282a34fc7430d7e4dba333ccd901be34fa32fc62123b1195e31092cd15510bce38593892759024e30986110a3e08fc9d3809303590abe157818705e517be2bf85ef239d17ce86e90b28143454405045efa0aa16822a0cd3701be334a0c7c32111a9062e16d858d02424c0a0aac05103e102860aa818f014104ce090813323a902869ea85fd02aa46e49f9818b037228cc516870b262a02840c6873508aa1c2c30285330a8228a4360908107da288a2a0c73f1449063618e88f881434f542fe815523724fcc0c58a2d14660284385931526f624d4194818c831705540c5818f8666466a0c5c15527aa17f48dc8a33112228b42fe91b927e606f4474857f031506363fe824f0c0a050c185828104fe473428f81d90476182c0f081e30056403c25c93cd09d64e8c238900282ab4f5430285fd0c1605540c782df06b60d841888323065e06bc0c98195058609dc8188541031a25244a1862127c2038c47b89250cbe252a0c6c18d132626544b9898d0afe16ac2fb845308aa11344c4418d8bde063450c8a55235a4dac229844d148d063616d862122f2038c1f6818c8bdf28749848a588a8315044a4887910fe22244a1857f0b56116c2fb45418bde150447485f311c117be44d889d112e0b6c39a845308aa113444a454191961504475418f8bde4f540c793f30cae28cc4be82db145a) (q (ReplayFast.packedGroup 6 0x4f62091c08724e2048c060879882473fec043845302461e3c2f680230f2604e43d683190b5606cc0a984b50052129400d828d023607943d485870c3615fc0b285d101be369a091d2710ec23fec09181390f251d8623c847f1089048e7fd833b03661eb43c9812303221ac49ff4123896a129425884ad02461e6a354c60b04c919ae3cf902d0f250abe23783d2810f1dec1578765036e1dfc315866b21d213dc3548785165e0b243ba80870f011aa6315866b1ff64c843b6466b87d64162157c7690f021dfc31590992012439415787848cab06f439a43d38ee219ac3b4876b0caa1e042c7877f0ef61884938877308fe12d4014836b06da426492f87650eee115c354831125c20c9c3b6827923b63d8c1e98f668d531dec310916f032e1d8480681e70d521e7232ac76b0f021dfc3bd87850fc645c48b78765035e065c3b08655201a1c240f386a505611f8e3c287811ff60abe188876b055e1db23b4c5ed0ed119ae3b8866b21321f8a403c8710c4221923f1c1c7223e0dbc25a84a50b0e10b4196835f0bfa1f8c403881d817a093a403c243229a400c13447e38492453413247b785b647a2198c1c7066242f2335c77120aa1edc99c866b0fc6201a3f3c32f0bd11f8e3f184570fcd201e3b89055267219ac3db8ffb0fb21f8c3f387ef062a435a3dbd329048a4662335c5ed03663fec04f927126821edc403881710020304335882924be207422b88188cd711e45b387070e2241e4436831126521e4c40c813b0cd521b68ee904b261120763c987551049201e9a08ffb005212d42f6828f03664c8418a880708ae412c32e90790d561c1c8db848d0c422032403c479100e4c0c4074807a4be2cbc403879f05924bec42f47b78bda06cc7fd809f103a20246e9886d0f6e058432e86ab27fd374e014836d06de497c197935710b60c546e9534186da0fac1e2484987da212299cd2710f7a1ec43e383ed0bda1ecc3e393358f9e1e24998c2d525f546661b6836f233211240cf860504cd4ca61b6836f233211240c9931f8bf20d7a988ce911c7e0a54727525f86da0dbc92f5309903204dc8cc530384f21f4c014801b0f5a046c08f82cd26be3652980cd5f25fb498c6cd47b79ff617b497e87b70f662b1c3e752fd88b620744048ac710d135566aa8cf701be3d02416c58d10591dc641c836d0ee220c61ff83c48ee311c4229927110561dc441c883507da07043dd92fd20b2461c30c88411062123297ec3ff107120c6383907908b60db41b7883107914b761b692cf88de0f12966c46f079520c604f8161102640b4418832120954b0605e836d263d11961b6836f08c949c62a49270a54b204c2d4902d106149c61b5836d01a60fa2935c0bd079549a629e83e0828b05148cc43f787ee0f822f5c0d30bd5374e6e68dd308723742818d2872062044481550d7827206dc31090d70f3905ae00b801502d605426b0cd6105462fda6b0cd750532358292bc46f0859428685083f0a49f48b41e55247933e09b44de495192a625845638950a1b306dc22b90d88a4702641dd42ff8a460bfc11f522593ba275448492a3139d488e99b888aa43b1f6c3b3826d0fa9022e045934c9c27384c1af520f9f0a498c7285203a0d2229a8ecc4a1248d271e4e383ed13a90c962da8324a3af22641368962a367065c2fe82669403412480a8698925b11a481548f994020b3449648d991b223e473684bd1cd5447e19690b0925b0b2c4964a1987620e2a504ca53141229545638a1893d30b344f44a138642284a88dc629249d280648e82d7140143762608370a1b7130427090e68463094c28b92a5001608c262ecc5d1dd142b628b9218a137086c9014eeb82e24d5a761cec31fc22fc47755035a41e4fca812c38b09520eea7a4ca0d0a5913e625784f89c27065c1344c5989824b02622c037187313042708a66984f093c0478248982f4b0c27d440d8982038c2064493806e020c05286450c9a4084366823109260de2499c3ed126502de05b911a982307049a04c09a15a4ada342c23d0b7a0c3a27cc2390ead0b4e342869104e507b627084bd17ca094c342867d0c6a1a440f684f905a62a3a603c02f184d2ffe14d82a31b552fde6ec82971b6928d608f9257146914be29790152135058609c831902c12fc62648253223d2f9612992b492d725dc497896a97bb090c91a4bd1865e0d7a5e1c2791e912ea64a4915112152e6618c90da8d73071c35c44138292104c2254b939da63bc41778efe8cd70cec08f866a96ef164c17582c4968f18ac1ad4b2f865e443a579c04b26f92b1e18b82ae956f077453fd0dd1bc9266e26784c31f09168e26384c109963fd2206c40d014d0d9e25484a10a1909ae0ec826a845f188c09090350b4507ae102834106860d145c9836716ee2b1c5798ab7153e2ea45cc81eb048e2f7417789e113360aac10e8bc283d72e4c1028b99168e29fc0258af3153e2ea4608836716ee145c5638b2f099200c40ef867120424044117827903d52e665798a9f17522e4c1b38ac70682184c3008343068a154c4f5827913cd2d1e5c98367158e0d041a28b4717a208845cc899a97a32cbc5798a9f17520a4c5e14b9986ce2bcc54f8ba917262b1c1a1834504f226625a3caf3153e2ea455b8b9306ce2b1c5bb8341068a091c10f8bdd05de266a579c36716ee30445c98ac7256a) (ReplayFast.packedGroup 6 0x6cc46740c183b607642df830e816f18941b5408787a239ea014c61d0915008e0198b0c8037006c434814500460f4c4034023828a11bc01180870036119442f836d0cc216d41e58825013e02f43e783152219008e00d80230f021ea40a2846510be0cdc014847310d21894063884b01824cac05b87ff04020dbc3e740c7803621a431287a900461e040dc92710ffe02dc063848e816f006c011878104da21a41a387110d7e1e5c8324029803621a400d80b7109600a4063c3eb024621c205bc01b00461e0443483ed00530d1c3cb92e88047006c43480e90ffe008c1a887a9037a051425a80290fde031c8a7831108e608d486480b7259511ce00d83131049031e063814481d3094400d814501d21fbc43880a10c4e423a074c351028a45f4043862501d21c4435f80c720c90d461a8814486df04ec22b875a86d72a1c0744331837a43d200dc01b10aa0f4c0a2422f81420f82063c2c90f2e18a496c401b828a006c06387a3045e0d44198879286a30fac96e43318386195c2bc903c845f0b241988796838b071405a84ec818f006c0a280c70f121e8c92f879f06da45b4310879d0e0e41e40db845702760572063c46f0289006e09082db028a031c043862303764e641a8836b0e1208bc00d8087062211cc1b787ea88e70c4c3ec401ba2a2006a1b7c6270b6a179a1b5c2db22690d460dd8623181908be229847321aa1f1a00dc0c7010e188c16d81bb0912121c06380870c460b6c9cc81450b860dbc3b880870376188c09082db0052006c1b5811b181a49fc11783130cb213dc35d83a106a201e43fe82011041121e063808707d604840dd862305b643d443240c7828a426406341378e12114c50d40c7828a45f4243801b0052046c09082db08fa0dbc09786590cb61c243a080c714362aa422991bc818f45f424387c70eee1dec3b9918d026e04ec0634487836206e43b243fd8c4206f49504145828a21d48a887f2869b35746c2829b1b2505161fe84b1069a1ea43d187b125f21d0438687390c360cf41b5836d08f24d743c481450f3e16a422a8713090e14cc29b83eb0f150d3625884b5094a161c1b585f1095a186c2bf834d037a19ac0a284710f32494c22a848b1fce3f7c38486590e7a04c42d086b3256d19ae30d802900360dbc08d87ad085a4be42299272869b17c43e3834d010e071c196916f10c912b696087ce869b17c425884b5094a161c18e834d095a1f3a2f8c4b1096a12942c385f1010e187c3d945f1896a12942c3801b0052054c08d84b106424d9c2f888690362186c2bf92530fc117c619093670be20b7c4349379101117c66e4857f10d112c61b6836f05921e5c25887a9223e21a43e7861d037a0c8422d848b0e0e41e43ae8b990ed912c6164857f05b61e8c88f87890642468c2d585a90cd50ff61fe8ffd00461e3416d87fe87fb12d4252858707fa1ea43ff80230c3e1eea256c14510be21a422a906887fb12d425285870c3615fc3de831d095a16348ea92310e861afc1fe87a2895b12d425284b1095a1e6c1a6c31d0afe186c1b692310f6606ec2f887ad069a114c93547bd8afe186c011878d0ff21fdc0de92528f77473c35e870d0f661f3c0a2886910be115486a47b38052006c1b78153264a046c9b847b1896a129425884ad0b1a1e6a3b8c7710859119e231842c828b119c0a24773818202fc3b9466b86da0dbc335475b8eb6048442b47ad8b1a1f023ccd253109d1e4e84c80868f1f18a45e8478b87c21e623c2d2631c411dfe71092631e011dde19b833d00461fe23bac24f04960c8c11f4773908a49c43fc477188e211bc3e9476d904a40b442f44078072133c91d84068287050c183476b89822802004c4c70a2a14ac393872d0d9e1b2c00483788ed300c42648bc703bd1d8630e8ff88e9f084c10546b3a2461b0a334c4c70e6d18e6828837888a3131c90940c7818e216a0aac4e302a90fde30185e2810f20e4043884107a70db42378830818f0db41b78450810f021c3dd8471010e031c3dd412386d60db493440c7817a4152043c835010e20f430d882d00461fd419e836d06de11e40db845b09161c14386871724024a92043c0230fea0dac1b685330a6e20e41fb882a8047008c091808721fe20e2043c023010e031c091881310821eec1b6883526420fac35941238172421a063c02306da11bc20083c4816f07d414540878046071406380b680471dc41e98123004611c404342af97fe2fda043c7cb010e49c435c87bd0f8e0fb499a402382461dc41e98023055d0ce615d820a855f1e3c2f6878a8047008c15785ed21321ec2157d0990f65008e7fd927108a6021c15785ed0fb23fec9388453010e0abc2f687ef096a12940148ffb051a49c42298087055e161c00d85ed03ca008c3b082db08a60c5c2d5861b0afe42cc3a7873d067247543e04339865a39846a2817317ed0abe3d9880f1002071c19686b9062e0d64404884905924d2c40641238ee20f4c043845324e206cc1578ffb024619a43b087691006200423f80c1062e0ce409c815f0cba18e409088048ed306cc93885ed0fde1f7c3ec87e105b611fc060833902724d8a3b0c80f0bda1fca334c1231ff6021c9388029096a0aa414781530cd22134414847f260519a60d984530ec2205c23f80c1064219a409d8463103119a608f833b0cd247023b0c1b308a6))) (q (q (ReplayFast.packedGroup 6 0xd2e060806707f61d4a0adcd131a7e0a6c697412ba48a030e15482e480cf1df4437836b0276030419b81db004e07540ec80190f4a030c09580671abe046c0b8834b01c20d42061c7a502760dac061815b05920cdc1888065106e214c311914082b7056c16c82db0f29030e1b5813b066e0cb41978027003221cc2bf80c286d70cdc2f8886f065e0cb43d288730f924edc431435187ea076c0ea834f9dee3ce414d8e2a8697076c0ea8d0f1a420a6c696433d9e5a0a6c77a426b85c6280c0ad406780ce062e9318f2c80cf019c14d84cd1da2365408d817102a6348482181de8257076c0ea812a82b7076c0ea813f9e1e388414d8ef0827704fc09d85f1066e12dc253832f0b0d04ee060853d07f604ea09fc13f018207541fa8e2b24c63c8a09fc3eb018204fc1f580c1066e12dc253886310de161c31085df078a0f341d7809f06da217440f813d066e0c441978333106e1f2438a918a827f14f409dc4b7094e28dc2c3412b992204fc65840c18256030409d884707da218a09dc12b018204ec1f691510fb904ee8a887e482570d3c3be40ed875a1b3c80c40eb9b4e365414d8d5e8187046c6d340c1866e09ac23980eb07a6030440d87c506460db40d9883310d609b41a580c281830cdc0e080ed025603041a88323104e116c19b831110461e4416d873481830cdc188881101820db4417883f0276187486c412b866e0c44135826d0c4a442c88a911908a6116c22b86bd013e1b8c09587fd102904ae060836d10c103b619b831104d61ed43d780c106461f443dc855904da442a075c473066e0c4409580eb0ec61de4076870b0edd03ae0958473066e0c4413580bf031607041b59395013e03ac3279079067a04e40ad436b8316070413580bf02560bb4239833706220dac2df87b9272a027c3fa436b84d60cdc188862506d644620c5c12b08e6062c3e2434b84d602fc19b831105960d2c35e865306d603aa0c5c36b0fed04ae239826b07a609b41eb812b10660d4443387a110d6062c42843d78f720cf61a887d10f9a1e1c0c587be825709ac1e980bf08e60cf425b81db004e0754253801902720f5c1a8932110ee161c3d5811b0c424a7c09584ac87af1fec3fc43d38ff20d3e8a8876681db0d441e940c3866e0c4413588331086187c88c834f0d7a1adc32986e30d1a03b41eb80c3005e21440aa868110ce19040c5924a8ff745443f947f9866e1fe43e487fb065a17c23fdc3370ff60cb441b47fb90c60cdc188870a8ff309ac3be8863108e0cdc18887fb0ff221cc1a888370c4a445488591190d7a114c04f86e30ffb44448ba47f9866e0c4422d910b106e0c8c3fc47fb866e17c4197832310e61fe6990881e8fef04e40d9826b017e0cdc18887f581d6193c83c815a8fe709ac128921c8fe3069c0d580628fdf430c2748bea8fd7034401546ef81be00c43778a288a030cdc94787bd0c4e179a169c2d3256913fe199817c89df140424884fe89d713ac27747e9882a15ac08a401b803646a227cc01b09f10ee600d83b88b6f006c2db47e3803628f23f0c01b20b5096600d82588283006c0a047df803644fa3edc01b1cf902b600d80ac8fb3006c9d147d7803646c23eac01b26fd1f4e00d92aa8f9f006c8fb47cb8036469a3e3c01b23e91f0e00d90aa8f83006c869475780361d5a3dec01b20ed1eee00d900e80e3006c038402b803600aa25cc01b09711ece23890b48f63172429647af866e0db419987b48f5b40ac19a406b898e01aa32dc65b07911d860db87608f530cac8af47a3862235823cfc5b326251d6e311875a8f3b023c9dd4743896e1d0a3cdc4cb254d070e3159058837f070c0df4799842244223cbc4632101113e2278afe8f27113c5fe478d889e2a223c5c44f188d1e262278c428f07113c59f4781889e2b023bdc44f18911dde2278c308ee7113c6204771889e312a3b6c44f18411d9600d825104d6437a3aed377276904b60db812c8eab06f43aa475b85ba4e623a1c593273d1cf616b93248d7706c499146b385ba4c72335c4c922010c4e189892e85a30b448ff405da1fa017232dc3cd08d60eea2f8c26b0efa09b441b45bf902204e43dc45598b7e116c2ac45bf8f8611543e2455988b2216229bc31305962f0a276c2c1057e17ec0ca835c896b071c8bd44b18bfa4602256c3ff10a5122613184878bfa065c1b043d3a6421e0a135c26b07a6075c0ec90390fd111ce05e939488cb1bfc1b8426b84d607540eb839b0732089a135c3d308e6121c2d2826b07da11943be4487890e11cc1e981db03ae07648fc82630bfa18140cf8197061e12243eb87db06be46e419787af26421fc2244c3d323f2182c8e181d903ae40e4244880a894b0484198448987a611cc24391f90c16470c24482e503ae075411180650f2a474c41d4489a3f207640eb8263032e17f41af85fd096e076c01381d5094e00648dc832f0236161c94f448788e60f4c0ea81d908ca121c8fc860b2386202c97482d10f4909ae13581d703b240e4423448786220922239c3d310c611960eb81d9207109ae069854904d50f4e3ea91510ff50dbe7df8e5b05363d5a1b6c1db03b20cac864436b813e4e521a8c32f066f07540ec824886130b0415f85fb227908061838193263e0c22060c14f018106d624b9040828b133c2608e308247145c97540e98ab23682063c1b7036a) (ReplayFast.packedGroup 6 0x11cc0f382c50bfe0d8448b447386ba101c07d817908e60a5414f848308322d5c5ae84a7821605d4852448389a618440d58ad915e2084c274824103ca099c009820888e70d742038b6b08322c52203c52906bb03ec0bc8373084e0d72202c0fb084e05e21b9c0fb084a05e21aecad705422c5207fc0fb085605e207dc0fb17d603fc1ae80fb0de602a4150829d05262b4c5de80c117dd03fe07d835d01fe2f6c1b98ab50de6101414d8ba2880b03fc5ed82a301822f021b9c0fb01510d7607d8529166203ec294804f09820dc407f8b290d8a18d407d804f0b162fac5aa859d215d03ee07d842906ba306c07f8bc508a6069c0cd860d05420a545988bab083249f4162837286bb0e7c1ae4373a16a23721aed26306ba03ec20f840506e60a7c2038a6b151629f420c855f048e09045368a9914c229c42718b84880f0d7414a829f0996498c07d841f080a0134019873724ca1b0c36686c92022190c398924b059a0b6c0aa840708322c8c59680c1154e037c58f441989a6084c846440796ca157c2c08b6886e7498c1ae80fb085210145aa8a9d09a64234019821306e62dac36184e323da404416691c486bb03fc1ae839f14f50d7607d842901fe2f6c2658405009a00cc39b86c30d9a4044321835d1652134c846821300da2d6c5c68c8101be094c55a824316e90d7607d842901fe2f6c26587370d9a190c01980ff01f610a45ed82a317820a6c5d18405009a01b40608399156a03845e640fb873e069c07f860d08a60d74216893b058606ac2ff819b15da29941cc8b0106c203ec57180e509c90d7657b835d15ae133c90286c70e56134407f845315da0a4c573928f0b862c448428add252e0e641e2435d81fe17fc0cd8399080e0d7420c891715d9106626880ff08a6069c30682c3058a13a41098501219d101e2298247079910161c9840508522bea202c393080a2cdc5fa8c2f072603fc5e4829f17c2091c1208abd16f6467c6154405872603fc5e48afb054210a461743d389d21d3a1d2c24f049608f419a4377807a046a171c4cd17de0a5c5de4255a30a2ac207fc0ff05c62fac10b84d1219e0e6430885ff0aad03fe07f8453085a1014171825506ee0f4c22985ff03360bac1af824707950dde07f82e308a610b4202820f07a5095649d86150c2206ac0d3860d252e099c12a83770ebe17ba1bbc481090612a42558419077509562408483003a007c94d83ba81ff0b8c22986110bfe120424180ff042e0e642ab83c5079a0d9c55640ff85c617c420f848321c217fc1d08ab111b215b402083bf01fe2d041d2825481ff120c17190e10be20e842148ab1083e23642b683bf008217fc1d2847306ee03fc2594377880e306a07fc5ff05c617c42148ab1083e23642b68041009e0e940f3837706ca135c0eb80ff094d0e9615988dd2002402458540ff80620b8c0f3804f06ee0134214841f156223642b681cd008217fc0cd84ab0b7e07f403a82e508e60d7c2af8171023603fc93181df074a19c22dfc429250a17fc30384530bc24b8a253c1cd0b16181c306857708e612e42af850f0cde1b0c14d85be880f101c5de42559662129c591825506e111ce2398b408be30b8c1cd8057042a17c401d80b900f517c622983cc874b0d942c58481090618c4317866f0e0601f428783a507762fea2acc4c117750db622a895885c70db45f582e30732114c1e242e3a52e0db4171842915ae498c5af8b79182a2fc45cb44cd85360a8c5d344b394d629dc14d8a9c87a712041e9906b160510f63278b5486db0db4266843d072630ba21ec559099a0db4229829b087a10b41c984b2887b114c49d8bad15ce0e3c311843d0ca60f32266c55906da114c1bd83650d1a13342598af715b210b490284e3080a24ec2f8856115cd12ce229839f07321fc41e683c50082024456784b30056042c931829b175517c626681cd0d8619bc14d85f10a2a145c30f929716e11a362ac864fa4c6306a2acc36d05c62c5c2ac8ad68c47114c327455996aa2d3c2e48559098a188c1c98b368ca712bc56746238c46073c1b284e32099193e1c783c48c47145428b8b3b252e2c6a30fc481175e41ac61a45f189022ee48358c508bdf114c216893b07a515662ae855f087a2d021b6c2e3009e0db42ac856d8ada02a4553456da3fa02a455d455985c61564942856d163e0a6c1518b8917220304379456d9496013c171855908a6181c2ff856d0bc217bc5a785c913ba0e6c11345ef809e15641b6858b24c630545a187b08adb0db42c58453078a4a5c27d87210d960dc45988c1517e22de22acc04f06da2d548fe8c1a8833009420c42e385c6087429442e388a6181c0d385ff0c1a15642b684d503ca005c17182c7011a4784943456d8c1a069c2b68ab10bde0b1c2ac82e28bdf114c8e545bf94ee4adc5d545598ab215b6269845303ca010c256455988a6181c0d3860d09022ac417382c720d61984046842c896f141425c44ad87320f320ddc1bb18cd129e59d8439168111ce629829b1761101e2038c3e87af06f416d865687a72c5456b829b15cd0eb64ec857f13ad0db625f84c316a90dae16d85ee85a306ec168888d023e079c27b933f0d650d463e1801a86974efc6b9426b8076464a09dc33f0c5615b2060c10b1dd5019e060806707f614f42ab834b00ce04ec0ed81d70bf618ac3f98c6f04d5)) (q (ReplayFast.packedGroup 6 0x20c628b87fe905f0e7c2aa40899cca38147318e6701123842416ce271c52380471580891c1915b6257856c8fcb1f946df482b87920eec414c4630799209e09c91c0904b0a8c14c8e3e90470b0c9a987ba8fa31f440eb82be9043092c40f823e88c311841c0481f84960bdc127481b937a275c16e89069033392c9318f80902f256c4ec8907273a26ca406c6c1146225ec51388b1145d1f7e9a987de8fe309049c34731928a248c3f889468d471a8c3984403865608fa142c337050a0c3209dc1110359032605c8403101a0e5c064813b27ae4414379c6f30495205602584e11695204e4d489d913ae2b1c4d948118b0a1f02142c23d050a0c2a189c3131425203e90f8226812f025c11f440388064e42406c4030aa9202e99782869013017c10448078a0e12e22e8c5d1097120162e58cf285f70bec27248038b6607322f3c6050bcd200659990488fff131c506852a85c7081417145518bf218142a847e3897e18ba225c7e3089502760ce809d0f751ff61a187bb005606b408882c6867b0cf471247fba1764a9a28cc03918710f4648289c905ba26ea04cc0990fc60eea1d5d0a12125022628c808907a20eac54947f992060b6448547f7921a0b6c4ef47f580c605023f9c6270bc519ee33d81548fe32b1c48d47ef898212f479547e59ada0a846f947dd8372225a3e8c76305850ac608f921b0561013e19f804f099a10b2298c1a50a6209a23e6c0e525a91f261cc875c8f8b1d8c16347b58f6a0b6c4f447b58f6a24523dfc6210c3629523d3c4cb099e1e9c74b47b989a213342c34163a0f6058a221c25d04450c3e583845b08aa2622180c5b9061d06a630181a882d70c04221816a8f6b0b3c48741a98a4e1d8a0ccc3b3204d03d60cc81a901e91ebe23783cc8f57252c4a48925158e24723d2d23d05151e8607980ef03591e563b181cc80b7016c105479184b60b1a3c3c2bb03991cc64ff8731145d1a9e46788b911a61a9c440477d837a22022ded13b061e16f425c4779879211ac94a444188824a523b7d29508d20f323b3d0bf07891d8e2ca859309711d7621383cc8e9f163c48c45218a4207323a3c39b07891b862c284b88b2f250c3ae8a52890704543b24481839a0c3c241859684b323ac47182ad113505de12c817682df12040b781690dc11cc616a892a8e2b0d641ad819722d11c2e02580e527191c0e1e483cd0de7118c94a44f19a82038c06f8cde867313c419c46ef898e428439b43e587ca4c3a373c04b25cd1b8609481ac8d7b138475b4285850a12e235bc6291c25044e089842c8d67137c337468d84a63162337c4c114cd194e26090e68ca3130492c40f9839203e2327c2b3243d18be02584e11699188e085802a8c3f17242e78f1e8c2f014c3284615895e0a22308c3bb0c1b1f8c22644498b6e1122303c5fb0c16155a2ffc151035912662e785cd1fdd0bf612582fd049d0fce0718a290dce0fca207c4990a1e103c21b83ba8be3479c91645ef86ca0da479745d1a05e0eea2dfc5210775162e2e7852c8a5f145c29745818546369a1dbc3b70895052e0a58147005515c6017903e8adf1b845b342af855e35922b6d0bf0791017e02f805b0359156e2d583192345151e0d6814104a904ee2019106809f013c09d426b809e09aa275c04f09d514a602785708117013c0454501809e151a272c04f25211336027909c894f013c9574483809e15ba240c04f238d11ce0279194887b013c8b94405809e41f21b9c04f1fed0d76027874685c7013c8614255809e156a0f4c04f204507360278616835b013c0d641ab827216ac2e84167809e059c2ad40a5801e001405241a780ae086489441a389c619ba0bcc6730c6a493207fc4a30a1903ee2af8a5a81530cb4175404f809e02a418880fb04aa11ca07dc0fb02f2109c24140a986e603fc054843c81ff03fc5ef80ff0152498c596419b842e49b207fc2a30152101456b40a98a52013c2ff819b043a0d7c175804f81fe0d7430886070356069c2ff819b034618342408ba320d62f3c1b4837317b6157c0278bc105462ca45768529220a106453d82c516b609a45c688dd039e0c3494b824317962f5c2f18ab501ea131428a85cb01be413446181e9116d013e1ae8bd701522ca402780fb02f2092c5e283c1007249dc5e5404f86ba02a45948aed01fe2e8c17b8381095618340d388dd058a4a5c5e5810b009e18445c68245156a2f5c3778a7b007a015c10c87cb225902a61ae80ff1746129c5764011810607440258010809f0d7402780a91652091c55a824116ea2f5c1ae837317b6162c24080ff174641ac5e7855f06d2296c3618375178902a61ae837317b6013c25f858b090203fc5d1906b179e157c1b480fb02f207340548ab5178a0f045eb920517962aac36140ff86ba03fc14c829706e62c545aa82e3156103fe13b835d01fe1014576847309072b5c9318af688e71bcc30881ab0336441410e824114ca091c241826715ba2a8c57180f504a6037c44f401180222f92203c01323690b8e5ed918516a903fe1ae8bc115e203fc1718255165903fe07f8af086bb17fc0cd82c906c2069c306835d0586245a1aec47306ba101c26986150c22181c0d585ff099a1fbc10981e50026005c1049139250d13360cd81a7059217fc1b0860d229112ce2e18758894f03ec253817888e7066c0d382c90c1a) (ReplayFast.packedGroup 6 0x2026171880890b321647a648ff87ea0f22423c3ff0c0d1e167ff8785108e3c7a2a5c1cd094e152a45dc3e701a244a22a0d0a70a823c1a45cc5171c1d22de43d88ab05ba2292458c4e1245521c63b182c090c3049c85c485b8982131c7ce45ff809a22ea167c5ff12160b3c47f45ff85b617fa42ccf950536392a428c2951c3d211e1508e22906b043c14647859ffe3bfa3b7c3150642288234ec7d707c1185e1518df28b7b08e43b145379a620a6c6a74445888a39a2272cfd705363d6a222cfdf05363d72184c30905460a5c7b043099cde0a6471c43058ede0f22181c549279106a61c29130828f16cc3304055873e015209dc933110903160a385bc816716dc22640978c1606a202ac0c50172015203dc49f21d5015602a8065108601ec1fa886080f7025c062803b00f602cc02a82e7223e101c421805300ae0164032813b06b617f41f388608277091412389db117235e46c38d6317e2371a04bc39b018a00ec02a82e70166210c03d805300b2025c1ad85fd07ce4c5c4384097818a0b9c98b80968167015417380b30736031401d807b00ae014c423882f1342098c11a8245050e26ac4df8537136902ce3fc805505ce031401d807b017a216204bc13b1e01015606280b90606031401d883500f6015c02a80b3054e0e6c04b42a78fbe09ae2fd835a812f03141818847007601ec02a80b3017a101c42182c9012e444c84d8243094609ac14692792236248c45b83c484d7014c1ca806525ea17ec301860b0bc60f9c1534097859203141818395108e00ec03d8055016620d405e840710860194124809706ae09ac18483050cc222c44ae832113b90c261a1928709ca4eac9fd91c9054f214c428426b80aa025c0c980c5007601ec41a80bd080e216c97a86030cc20c2c11f91d9055d02ce1cd80c5007620d4423807b00ae0c0c02a832304d6210c059426b861246fc3ef40b3818a00ec03d8055065a015c029824504c60c8c1978311106a019c3dd8847072a0d0c1aa80f906a609ac05982a706ef0a349b684e4854f276c3df88b9018a00ec03d840700a60e5497a85890c160f9c23183c5088a10b42bc859f0e761a7442982a724c6377202ac2eb00a90c0e06280b90686031401d8067106a211c03d87bb00ae1e1418182bf0fbe17ec305835b06461392181c39b0606444c25180c50486426c01d807b108e0ddc05e8843080e185c4a2828d24f2248a30bc6171275251e4748a5507da28ea491c3c125151f861908315143d0c0e062803b00f602f42039300812f031401d807b108e20d41a1826b06be17ec2fe92f50fc20c0c14684af012d0dde3c280c5007601ec0298067106a1eec4238343048a0d4c196832306aa09ac1bb80f910860e6c02b805304c60164491894580a6016497a860b07ce24ee4298d9e925f498c55b4923851a4a4c25584af0166152a3c2c0c5007601ec02b8067106a1eec42382eb0ff22ddc15f87df1e020a34301813b0f0a21662038d968f0b03148e682430f0904ee1238784821f043c09d47a3878a0f9c2914055818a00ec03d805700aa20d416287a310b124768248ed29237241c48788ec92330cb40be490f92024c8448648b19aca498c6e5486d849621b4127488d865e093a062c39b018917fe16689ac890f121c6cb40f9867e0d4c19185fe818b03e4062888c81f3210c1e4888d106a03e4882839511620d9c4154905894a274238ac2410e2903e61ca80f9079a109c6f78d091bce137c3288ddc91a7143c41540f981f2210c4ed88b985b6242207cc0f9111a210c59783cd116f114c912488d90860f343fc845308de4892379c6f30791200e314880290d30c8c9164521a6da13320e4c51d0a4103e61758869018b0cfc9b092b903924a3407c80c5111a0f2419f93612572072494686f38de60f3225ac32d096921a6421839510d20bac16488b7007e426c03d83cd00a6114c1f393fb244922de1e4839523920ec441a877491630ec48e48774911b444c250882a91030a0c16348779b3600dc68048759b3e10a479c44879abe0a846d343e387c6121c1f0487385320a8c71e4131826206f487943738a024bb41b9487190a63c1a3fcc7f910df0b5c16d89c090db08d419a409387c60f848e48197034a024a430c86113b521ae40f828c90d3210c42948638072218a3cac3430f292166305885890c3214c430484b8472212a2b6c4a9094215b2433c59514321d8a432c03719f9218e01a8d0690bb21749164861935627548e9890890bf163c08f93ca90bb45e494a4441879211041e6485b908e20d403d87e10c164bd207fc4ab01fd216641a88470fc2268242bc23b005521564c1889907da2632356c95f13ae277c35689b690a7271c4544851939e27744ea914b1211213e3eb83e6909b180c30284f4819f033c3e5484b840612e2424c7630fbd211e00b90c6908b2894279805c90870ffc41748418a2a1ffa41fcdd5052e36c2239c6e90ac50dde1bb816908e51e8e8f887de855f1e8c157483b8c4220ea206c0370819006e8fc801a89f3128427c47c78b4a1f1a3abc5a50ead11860228460876f06dc829414d829a0eda2d2c5a500cd20f603b807300f2019c01542e383ce0b8a12bc03304ad20ee16d84a49073145c2284749867628d218cc3190e910dde1bb810908e520de1518dc8906b0054830483381aa06b2142c1470509))))) (q (q (q (ReplayFast.packedGroup 6 0x1df60e0877c82d305a408d4919996e038469345018b2a1402478d24311e114de931853701be2462142c025050a08fa4ccc4c11631236e1368998911f073427a85b68eb71d6c46d41a181be34220b3c1a102cd195616d8654860302f444742fb8b720c02062c5f905f5009e01380c481a303448c84803867e200a193c327223513e62d284f8932f01e49e2462383b6188a240c3410901013e315804e82cf064c0b34011805e004217dc60505f5262e019866e83330fd41c3819888b311644c7899708aa262a55ec505074213cc1134387870e2af257bc35b23660d62573c35b06b217f48f94ad5872a2b9a0bdcad5044505060a0817a95e3046408b802a94a30b6c479445988b2116c22b8a5095db47a42bf89d095cf0e4c115409d813a0b0a3b0c1bd0ec104461458289022242da3fad003200a1fd40bd4add8956164c0934837906e2b746b2829f1ae920de6db88371ac52b8e86780ff0ead1d2608d8025104502fe05f874891ab23546cb4add853a0a846ec4a35946a36da46acda7053e3662457c8af146522761cd83990455043e08782868d4b1a948dd4889a67a1d823adc89d11aa22243ad88ea87c30e142a283e095b3033456bc7d7204d221e0fb888695a707dc3e54acf8f960832560c22100a9213642684b895272a4c713496f826a0c5c190845512dd2af606683e689cb13947334abb846e25c20ccc02b019a066246ec8dd16162ade0e387b2956b3ca49318e3080f301e402a496595460c4a477c3550c5921f643e831711de4cc44b24ab19142228c56388ac94431d5c89d89708a6f498c29b491999de0a6c66347fd8fb21ff2471c0e501c631e2258c26309620992447c47112310bce179888f11c513c62788a20955b4bf44164093a45a024a555c119066925a658981ea92a3004c84a48fb9e2a3ce41518e2a919707ac9318b1c918725444af480ba47e14a4130880a913733bc06f8d4e911f226c4759321119521f647d933112d10bce179887d2662223c9db88c294af31fc0718c6c93d327a443d49758eae10544b8c76504c5221e12e87ca84b30964443476f8ede265c18b8974826b25c418a813488b3116452b48e593be275c22d895e918f3aac14c8ecc901f0b7c407487f9c82397414c8e9490fb239445e8ac7118d0bce43e888710fe2b1c44440eba0be03aa055c2f301552aa60198c7c954f002c12b4aa380824d5c5858109060d2a7606f8d1c9533498c19e4a93a4c63c820c5c18b1c6920ce02f82b910652a2e022914d0d5d2a269318d26950f0b941758a7d83ea089a440d27d214a041c163448384c6067c0d284828d531aa44404a7b844e0baa4bbd333044d1abe132875704c6182c302876502161aba4b5ce2f24c63c9a440c75704c60694440876492a70c844a9431392d625dc1894953862e254a51dca3b085929de6ee92631ad929c64a3857f14711fae3df861d14b1033606687ea94db0a8c7eb43818c2e0e044394a4b9496498c532487390e63962535c2a31bc9299e0f592631655299672b8f5305363eaa2b9c8dd00ea15cc8e64a618f760b1a412d03b25590dbe412836e94970a5c1518a3da4c63d824c8cca30532324a36ac6d502a925c64c8831712e128ee82f82ae946f00dc68b487390e63d52412c8251d220a5c7b646179b9e185c6b649f193e20b6c4884a359bb20a546d54a319d4205547904a2780663212278c4f101c6039463b4a219a4a3c540708cb4943f4bbc29646e78dce155a50cc7c10aad284e80a90489403007c06a810e8d7b137c35e49ffa65a3e842e68f9893d322b445382ad11151c2e06f870a86db3c7c78e85c91e3100a61b68028935b192c05348b9884e0f120c7d0c10a1622e40c7850b0c560b3c1cc860727d522e63fc818e912734040708d9e831f063c860470b914a4ba44534361914a229c91188ac831f0e64285818f06220d84064870b0a820f34229920311491c2e45c818f8732063c2a0824d06c21c2c06483cd0792026c44984710155224e3138a3708d21b9e81992a8831f0e6428586e6815702ac0c788928dcf1b9c7c08cd31f26131c39b92630d8e392c395824320923b8a373c6e719a2262666b84c70ffe0dc428b86cd194e19e4121922119291b9e1c98989017a0d8407289ff07821b9c31389ac8dcf039405e80c90dce27a47bd46e781ca03243738f731f06173c45646e7a4c6131c01992750dce145c70182431d3127fe06483c508de1c2c4f4c8a511160c7c45649899e0232cc74e8f0d1dfe3c1c781803321261b0c36386310e562a4c2968f050b9e0f047844361a1822d1c28583230c560e642ab853906c2065c819900d11720f24916824b212a005441548b9848e09144c488b91c8e3e1c7588bf11dc122e645c92631ca5271e01b9274937b145c93a409d834a02720bbc19702ed1de63bc83cc93030a646d441b586f206d43374959817a4d2243cc1b311051d860e081b710f1116622c8a48805300a438286ab0ec2256483189528ec326043b0436d88b60db24d6c0c900ce1f6c8c749a9833a067c03146e18b061b82481c90310f526267868f0110623b4a4c1c98305420a546494983999a0a4c65149499e96391c14d8f8886030c04122830a8e173dd47578ccf1dfe3dcc3858f7a9207240c13688fc928b270413689a2927702ec023493380864252491d12103bd22e693188b90ffd) (q (ReplayFast.packedGroup 6 0x19c0208a770c1a2d743b58b06920b090c2f2824707ee2c5424f812718060aec97684070ebe43f412890fb1a6e42940868b63059212848548055169e019c020809f0c3217e44828a770c1a2d743b588f3128e27a44ec4a7787820f0c1f2476b8c1a0eec5ae845914ee15fc7e18fc51dca1dac7d54b5d9f4a3eec6708b311f79241612185e5048e0fdc58a849f024e300c15d92ed080e1d7c2fc861921fa43ec69b90a5021a2d8c10082c909422d3c0338041084e183448283bb078a0fac4b6c76f026a0c5c190857f0ec2195c4b649059a6e1d264a38135120a246a093d11f06b62bdc93e85fb024d0fde85490fb0486091c02082eb0ff20fdc05e927d0e910fde02a83f7017a2d6e4b28f791ee63dec5988cce81f703ec3614b57817a0c4a5aac291053e10125a7d0c122a2010484a48679696219a5a6c0b10c452d2e0858b13817a4292433c0bd16c626840f18243048e019c0208867077e10a469b8a4101562c4c10787dba14a041c3ed82e49627019c5a58b1290cf101c21383c51342078c1238067008210a469b8a41169a083c10e821b05ca0e844338a60969b22bc4ff4b4b812e208a589ca33206a15fc7be4969848e25a22f2c42703d62c4c04f8a9f169610a43048601068a0cfc12385e501722d345208b4f18b62ecc14c8be2969f0d0419f818d17da17245f44b4d973e2e1c14c8b8e9697184c3008553169646144b44b4b8c2618042ab820503ce0e740c74b4386860d1419f8bbf206a2e3a5a0c20506820d0c1a2833f126a2d041298b6f04f22844136926096830d0c19f8345126a081459d827914ea2edc5da8b3f897a4c3259dc341068a27aa174c2e918bd27fe4ff8f7d1eee17247bd443fa46608fa09ec13d087d110e80d924484bb08dc12e860b088607843ef4af3a2f20c4c235817c8cb702f432d45ffa4c6325472485ff1ca9266e4cd8c951ca2391c5798e029337266c9318cd1187a3ac20b4c10902d12ce666c829b19852cde28b904f20912bf67078e5318aa392251ec14b216d23162ca82e682830cb419b81c702322bc405781408e8b460c3a245738ae649f237bc8c515f912ee072874c88671bdc0c88081086505e6261817916c101be026806e880b101451e8e44880b3d842028d331ee2090c4188ede880b101466684bb04223ab48828f6f188a3d8225dd1051ede444c7b084bb006e0de43628635072a49347b24405805e3dc47b084051ede2cdc75684191b692cde7b88efd1ec22cce06f93a492a3084c4a891288c5f03843174b31806610124c5c21d2129101625e898b092e47aa0b6c21b00a9014e20380530026059c0b68404965b12f459c4b2b84364f12594c62b05d516066cc85811abd2c7e01b8d0c93e3083c175498187960fd494a4915898e3d2227fc9811b9111b62d89142884727c416c82d712290cce81e8333017a093423a84ff084611b458f929516470fd41e64b1f817a4b3258eca33145a4fcc1eb93f4851f00ac0fd828e87ef17ec1fb47f398e21fca535ca6b1b9521e610e88789247132449146ff8dfe0de258dc22500a91fd619b87f4963334647458e731d12301c64e4a8d951a41fa58bcccb198a172c6664b0d8946127c9144aada0be479c8ab40fb86d203ea53bcfaf0b923ec2014c0c9005116360de858d0cbd28ae899805501ed27a60de84a50662123c4ab818724a1272e99d89d49323010401e90ee8a9707242a5486590c621920f7c4e303dd179e2fe85e68d6f0cbc35b492b87fe2682467c21500a922260e682b70a5121e6109821f031d01be018806e819b067c066433980be0ce2080c58d02011e1e52685490f0d213621383ca907f0cb4127481791020b923edc097058d1e9624f84a30f49021e0438e748fab3ed47d18eb91332337a30fc5cd0c3e3d1a3e9cf3f0b963d02319c365009a18ca0f7c25300a207ba3d6c43901d91e7e26284bd1e8916fe23785bf259917860aa8cb88b7f1e7c2df85e08717477c1c547a7841e090c131434b869637fa3bec7a72115168e7a782991f35075e0eb8061005504462b58110897f168c25f8fe3098a3f8225fc4bd097e3f9237acc9713220a5c1518ccc8de31bc42b14685907e35c22f1c5fb0c0645dc21585e28c2b479c3d645519d1a3fcc14d8f6a8a77207c30a88208a0f4ba42834523866e0c2c342884c8a0f28ac4bf44678cb21bd4893934723dd06fe0df877c822b06fc49581b9119d03360d2811501991046444933d120d0ad60d88878847b08f412440958fb63da2014d1510052107c1ff806705d60b9c0e186b90e6615545b185390a76141c8c2877509721f4c141935680530ffc04a802881cf1f6c2a840958c4e4b442ab402987fe155428582eb0d7210441ff85550a160bac315903318e2181c91381cd00520f341e28091255100a61ff85550a160b9c175862b18e2181c91381cd00ce141c3ea82b505661f04140827708a6070c81984110a720e4c1648095013e24cc1e0923904920c4453b8aad13d2205c07383ed0052272a04acb0d079220ac1a98523012a06b2208c06707fe1554283850b05d618ac6388607244e07343e0841108cd2c5602181e4925706fc3be892a8e9f16343a740839dda020c6a64b118ffe3e92586c70304992c0e7ef82991eb905160a28e2509863ca2580c2971b292bfe0fa8a4c81d703ac2164a658612299257dd30b11a1) (ReplayFast.packedGroup 6 0x3f62051c15903363b14795820f048e353406f81d31bc6098410780a302a6423487d8b0d008a181421393b102d246841a987f083a7445c321419b848e35340ac8f2b1fc2012c0178eed01be18f494140a38146091c6a640a383363cac10d8ced041e3b140ac8fe1048200bc06f809f1dda020c94186490145066e0ac8fe1048e35346f1908d048201547958eed010633b406f802f0146191480892831d8a2c347af841f1fb2074c02688451f9506263d18d2b01c21daa0acc159043a262c0168933230a44146458de31a16369406f8189014d056610e8933230a44146458d0b02b2037c6d24159a30a4414645898b005a05646bf804b119a378a0acd18502b20e4c6f44159a30a1e9c6c8821d09a6262c00983d322521aec0cd84931b66441464589331a16375c0ac8df91b4a378c016837b009a10142348deb010a15c412b86450996074c00785691be911a610e898b002644a40cd8933230a134c94a83bd08d22bcc0e190ce880b10148e447a7843a24cc8b08493843a24cc8c28d0b1bc64414645898b002609046d28d9101be124c1288253225235fa3d1c3990a9d1dae1cc8f368a9f037c0728d528a9b153c2a687b88c8743044544559809a138c94040bfa56e1b3432186c320221384025925b248a15648f680bf00d9183e4c083cc8c130fd48e4452f8b9a4f7a177c2ef0a5d11b6506908483470d940d1441788da35b21c3c6050782105c954413d8b5a04f219cc3371479074e1b481d280a7179402941bf8c1e0ce2010c021070d059e0cf8166822b06fc08a42b5836e0ad2062c60901891d7e0cf87a28e930d0c41941b5897a06d207cc32d01f102769a9809c8e77203c115438780260e1a158c2d505611b56920880a8d77076442544b58daa07ca235c46b017a12d230fcd1324c634d2096c12d01be1aea2f5cab1115512de28484b68bc707648f3922d089515ce53082e4899f2d8c311446d80623222230c4611d06130473344618986133c7e94403849e100c125400f88c237f46f2846d191a003c93d8d7488db37fc2368461873e32346d38de51bfe131c2308d0d01be15ca230c39f191a37fc2308de48b47037c2c4c4c10ae50ee681783b888db11b46fe4573954e49922a1c4c71001127e026874c88db2cc46f24461898e00cc8f585171b26090c9318d7480fb130c8148b7c801f37946d3839f1bfa13046ff800f163e090c6c984612091003e1cf8dfd1bfe003c6f984c106f247ac36385170a2a1cac6c98ded0a5a09046ec85cf077a37ea007cdff073e37f46d383eb098211b46868b1f01c64a9c8f583ab1e261b0c28b8515079e003c03e86e91b2637b4220840f1bed11b61cf8dfd1b4e13041218d930a2e41248f584618e4e4084808901f046209443cc8d80880b0ef42f543f7852610121b6c0e12289016e0d282c300b50b1e30292ad255109ae894818e84170c3c52341d383a6495207dc36d0c3e1f4a065c4270196043458940cb848e032c02080af028610a407d420184023c241488ef8840311644b788f3142e0b6c5c9414385be42c45b1927d024d03ee12382430ae603ea093c2df04d6208a07dc247015e2d3c07d9317024e168c8c2820f0436231c581814319ea26647f8414382860a647b58b311991050e7f98b3119ed049e7bb918504362d7207dc24704862d3c05780cb040202f485285e91412049c0a18f1d1e223bcc26382c7230a083c07d41438bd2050a093c247019602f45a785e90486080450490a5024e050e3b7830f08260ebc3f0885510f9049e5a7824701964c5c2f48243040202f45048127061e091c05780cb017a429408485e9169e113420983af0bf20efc1ad9185041e086c3ea80e514e2339a093c25911324d7447440cb815e049c10781e3169e090c03380410286219c3d390fd15161aa43ab8265019602f40cf842b200e40bc95487da82571b0c808812a8287050c057812705ca083c1218247017a22042f18964828702bc093821b048e32d48c2820f05ca091c78d8e9f013e0aa4922820b0d01049e2148247024e050c5a58ef3058f091c78f82951dfd050e5a58243048e0b1c0a18aa2858f091c69b8b5684171b2c95b909082e7150c2364127969e219c05e8247024e10a469b4127824e082c05781e30486091c0208b5b083205ca105c0af0486078c020871902e710a43574127815e090c8ac8916815f43ec5a78247015e049c0b985e904160b8450189ff13b9082e17390b0824f2c5425180af00ea127c854805521f62d3c12182471546101c1058d37024e27744da89ab04f23aa458b8f5913323d4a07dcf1b1e3a3c7c76a8f111e2e3a7c1b884e101f5049e69b8aa3058d02be87d8b4f0486091c03383f70e9202bc5518d37024e0b1e4a989dc824f091c1fb874900ce02bc44086030b12090c58a849f024e43ec69b90a5021a101c16490a900aa2d3c02084270c1a2d7458381dd0c1a2d7422c92f90afe313439d40af8486091c02080af21ca1eec2fd85f9058e47342304749817a091c1fb8243162a127c0938c0304020aec97682c9094243ec5a780670bca01048528b63080e04343af8d3721fa24141af819704ce18143b584270c1a0eec1e283eb12da1dbc3df87488ed7090c2f2824707ee2c5424f812718060aec97684070ebe24141af819704ce181487e825121f634dc852810d16c612848548055169e))) (q (q (ReplayFast.packedGroup 6 0xe3c632452988fe11f488e451b8a4215043bf84eb0726146c9318f871efe3e0426484bb809a12ea290c38f093f1dfc30f84eb01be127c28dce471c924ee4729449fa4c63e1c7bf84c9093d13ae66884cda4c63252259c39304c20e7c0c7416188b60582253c315104d128e10191de892725dc11544758b6a1982008c0110a9911c6008854a88d30044444444380221e1a087c011021d10ee008888e887300444044435802220d20e4c0110391103e0088520880b00443dc416f802205ba1f8c0110f41017e008805e87a700442a3437b802213aa1bbc0110a51022e008808a86d30044266435d8022129a12ac01104a907a600881e8839b00440e641ad802206b21a4c0110192019c82b835d0dc109ae84a801304d50d161c683c48687013401143418542003a19fc01106ee009450043078532003a0b1c01502c5058638390790e0a1aac183816082c7009455d401b95a6006a096c45b064204b41db80e302c50cde16f8b2e860f44bc8aa42e983a60c4a165c1a915ad0a16563899283b3076442b42618a7a472445d407d80fa45ac51442579b960a1412b8c8504c20aae4cb871884f3131c341869884c335ec6eb84c704f237541308d6511624882130cd991bae09e46ea8d7b098e09846c490450e3608c681090110461098613c8dd51af61384328826084f309e4142cd650072488433b86cb2126375a13dc337097208fc2dc828484f3095c8828c8484af375c12b8b311ba9095e12b83991b9d095e6eb92631aca00cc93a85171b12095c130c2431a09095e6eb80331b3249d428a8dcd0a2e362407284c70e6e1b1437283f1079e026c1f586cd0c9a1b0c374809f014a11042078dd0840b084c86741f1846a28820f5c0410799074e11a8307033e1d120a9c4e1088503d60fb8970810b031c36f88f0802300449088256802348440a980f5013e179491a8a9f04c2004427b86130c020d0c1a2833f048e154c49a8085040a2efc1558ba482a703d404f85e5246a2a7c13080c9048e02140e940f5a42203d403c815283a70d0c19f88f9177d054e1a2834102a648b40e986130c02004427b855324220cfc12083cb16864e2c0c684751481074e90881d282a7054c12541d3802213dc10281e7163603d20a9c15301ea01e40a981d3067e004410284e106860d1481a8bd5165a2dca0e9c01109ee184c300855281eb004427b820503ce0d1419f8229031e03d44d04153802207ac0b6815314de2cc45c1415382da184c300801109ee154c102825309c207ac260836306820d0c1a2833f01ea2cec49a827902a6297454a8a75228e1a2a0a9c6130c02004427b855303d6081496280df153e2d02042c2cb15b500460f5801103e20d240e98b7f04c22b2401b8c5f05d212cc00881f10692074c1a08be7067e0c4c0f5801103e20d240e98b7f18be131c1a28341245a30ec1308ac9010a054c21a41d386d2074c130c5e517b9074e130837b07a6299c0e98b59177e09ec5d243d395de0dee1a28341245a09841a08345067e0f241ff837b06660634520437b86820cfc966831286d3093404f85e5153e48d405c8368869300445cd8ae10bca0d248c2824e86932e3c5708b8b16b20a445c341f1845a00440f885e5049907c61168011049207c40e98b0883e308b4008825703e2027c54f8aef059708141298aeb040a0d0c1a2833f0692278c1558ae484af0d0c19f8b5083e30934008c20503ce07c40088257246a134c0e9824704c20b2c43c9113031d0da60e98b6f04f62dca165c1d306860d1419f903515d509ee1028343068a0cfc155893510f2269c46d88a084af004457041d3843a489a008c1d303e2004446541d383e200445ce824116da4414539883903d500462f2826116b207ac1b1820506860d1419f825709a646148469105048221e449a827b03a6004415582cb16de29d412980df116500461028ba116e6004453c427b840a2acc557426180f203d212bcb5903d60d0c19f926316420b941028343067e2c9c1558a03040a079c1a18345067e088c03c850b126907c60f58b9b03e2095c9318b4884af00dc12b401184f6004212bc20506820cfc1208c5f16fe131c5f286892042192c3939215240e42120f8c9691591074e102922f176d02be274886081470c8405340839a56038479b4075a0da005c94340499bc6028c84693430092020c7d482991ebe0934036c0af016a49f2024c0a301063ea40ac8fe1048635340368fd10136074c6768de3008a423425193431e56037c14c8f5f161a01d43118ec50552012427081f10d0249f40a989ac83a7028c02a406d8146090c6a6805519da00bc79580df03a6191c31f869100da012c0268ec51f962894128827283a7353404285708147378c21480a2833702e406540a39bc6086c6768f2b01063ea47f28b2b0196353406f80a3084e3f742f4852e8147020c81b8de301063f947d480a305323d7a051c21b19da2cac0658d4d1e56037c0418fe51f52028c47585cd08e23f72051c10b02a6020c59580cb049a08b410d8ced1e56353406f8159097e3f947f0820f1d8a13840e78fa91826303c2cc859b083e3f6421383690abe3f7441285cd135a237c340866d087610e492d85350a361c92041c241010605b46764083848e35340178eed03a2020c0cd8ec5041e3cac06f80a3154a28941598fcb1ebe18cc0828de3083e) (ReplayFast.packedGroup 6 0xe4c6dd400b9b8e002c641804d01c200dc04f83eb098e424c93a806b079a1fec36186c7092e114c318872b241a4a8c296400b88d2371401b809f07d62ba46e384c71b2e038c2a18d87254e49d43fd83ab1e261b0c36686c7092e126c2888513079e002c03f86310c9a1cac1cb8441014e14b46dd8dc1036e18741c1842f06d210c41be4469949e1b1c3958dc708d236dc296847101c6365a238ca4f0d9a19340514469949e1b1c39590ad1b0e090422e44659b7235e427084650ca2340a232cdb91af214646b182431b2e1a346c3445da4c6358a227c581242e03ca224c933079110ce63e83411905106e7a3859d1e85102e7f485cb1fd510261fd853d0e650fc692388a687b7042c93343a9838206cc47a4391a1ee13443138a1886f713e44244175849e092c1948175249d0d763f48586868717242e78faa867f00c464340838a9e020a0d0c89301ca0682171ca9d1c690b1685f8525104215da15ece2519220d0c71342b7876a1122145c0df2771060e4d08235049105ce18d8256824b147c0e640d78cf64792056c125051615ac0c181db02e6035c05683f081af176c145812502e6091c06480d7058a081c15b82bd0b2a4b640bd807920e61fe44cd42c58bb6177c09285d7051605cc123858500f215ac0ed87d70f860b1415982e3044e0e84175837b20e10b8e30580c908e20f12162c07926ca182c06482c505c641d20b9c1730bbe0f32145c32b242d05ce20081258bbe04941e5856b0306176c2eb8b2302e6485c1458aad05ee00941ed83bb095212020b9c1250bbe0f341ff8b23079615ac0c185db066610740b9902b06560a3401283bb065e072c27c833e85130ec434e41c994720b6457d4125865604920b9c5db0bae076c17182bd039104961ae856b051a0e441df82450512049400f85db0bae076c1d4817308120b142c2809682e70e442b583bf0512176c2eb81db02e6140437043a987220ccc2b5828d07ea0cbc1448125003e060c2ed85d703b611a43e783a888130b8c104435d87220ccc2b5828d065e0a2409285df048e060c1ae840903ea007c0e583f5011510261df8747044d0d76199856b051a0e441df832f048a0a24092801f0306176c2eb81db09a20d7404b84b9040e05cc3eb83a98396022a1c8c56b051a0cbc12280250bbe40c414482470bb6175c1e286e70722081c23482bd04ca05ec4d083a78ff21dfa1c8c56b051a177c1e29031004a076c28e92a90a8a1b821bfd2631c6502fe06480670f81001600280be86fb001421940d9800a03620c8c00503210da6002871684cf001438942078bb6175c0e641c983921b820eacd5f0072366a086c50b044d03ce6cc8b011abd03c6311882281df3e6c727829b1e9d02d629f8add040e063a038c4df1d45016e02d8267015d00362688369097100160068393000a01c42148af8801b00140068bf3016a001400680ef16690036006838d0f250036078838d0f1602d40068782816b04342278005016a0e3457c40f1800a03c4542838d0f1903c6002839507361db2077d27b184902d60788041019603cc07780b504a90036260803306f21b3433c8b60800b00140ea800d01e20df41df8c3286fb00140ea8c01189e11fc23e84c7074e0ea4367853483ab1074038400d8f2603c4006839f00f21e2c8a986310d8648241c8400d8f261e3401985290c621b0c1bc84c70ef50016002810d15e9001623f847b08fa07542058409000a00320eac47f08fa1bac31b86d10d920df41bf849108ed003600684950c720dfa078c6d307ea03c2086c42900e103c6038844f08560f32038c10d00e214bc0ea4071821a01c420d845d01e107560868071083603c40ea845d9572304c60286db077e2fe20eac45d0a8e0434038846518ae2c140658b45007207542a544658a8e1174038846508f2032c1cd8a6288f301c41cd8a6888cb01c4078803908f20e6c54b445d81e2132c086841b159a2b14232845c8a8f151c05c841b00f2297a2a3c10d00e2106c032852f15722bd407980ef00824ea412a452f8a8e00cc03880f10a5e075423c854b877e30da23cc4cb08f1151e5878547083e313a2a3d0e301e114be07884cb08362b3456284798dfe11720ead29d074d0436038841b01e20f0c1de8acd157e0e9c36e86371542459c56140718f2601c4078877b098a106c3c0810d0f0600e40ea410d80e2106c3c0877b01e204343c68033098a07560ea8378821b043422741d58d861b3c1d383c10eed043620d878100f2032a038c0f10ef6131420d87810f121e4c376845d0ee61bf438086cf0d920e9c1bc92090eee00cc3c1844f01221e340ea80cb021a01c402a441b81e214bc3bd841b0f12172423c8792883714bc078877b0a8e106c3b945478f2600dc8ae452f8a5e0e641c6839b18262fcc6058a81180e2e52297c547071a03c401b854b0a5e30a22a5c4cb0dae00dc84986c30d9218c43809153183a0ef422e8c228a8f0e3401b8399073630946308a912126414429445358d8611dc1bf447988f611e4502879a8a5f4acc828915287231e0c065844e81e331a407887710a5e0e4454d452f8ee203c460c8b310a5d03c66168547153614d431886c3183203c41ba8ad08a6b152c3b840f18a8e2a6c29a8b530ee203c4065800e8a97454c1ce8c648a8f11fc23e804d06fe18c43618669183114d69318c188a5f)) (q (ReplayFast.packedGroup 6 0x5547e3406f87f2109c02084ad007a03141d083eb002201144b5841f0082092c214824f005a005c30783cb23ce48b4037832f150e124c1d3406f849648b421b822d01f20b24460818b00fe01bc1438a7d11ca2bb41d640f98456088c3bf407f828a2ad403f8e251dea3c9437886fa818b0e340f5406f80de498c15e406f9c4a32dc7958f21099201ba03fc37924c61b0c70f84731c59006609f81a710a238d2008c07f01f2011401e8041002a006400882df14fa093c125823507f20e64081401180fe0bac022804100fe093c00c888d06aa031429f9059002200a2062c427018a182c00c807f01f20aec134819f008a010412783550c06110c1258239002a0f2c1dd841f0899031603f80450082093c1a9883f0032092c11a80f9002e00540868605018a048408e816b02a2111c1e54121834a1e4208ec269057206b2086c07f0082011412780f906aa00641258239002a110c41583eb00fe26440208045107e223400c824b046a0b2401e8429049608b4127831112361044356895d02c20b8c170857f010b04844e8401980fe01140208015021a093c12582ff003202144c889a10eea0d540924085807a4f1403f8041008a0434127801504960bfc00c80a1039a18640ba80f905be00f4042812914f607f408e412985be4fcc51982c909ee48dc9fa40198082011403f8175049603e401e80190576164c2ca812905be089c28484b7217e4b341d241298082011408681751322092c116824f1342276c434888d06460f2c4ee84530afe26d418c895c821b01fc0228041002a093c12582ff021a211c12581cd0a3e45443ba82ea821b0054020804500fe0324127817501f200f41aa8627066a0bf408681290ea6072c1fd8748821b0434594412985d601fa08ec04500820054214841f084e135c16283ca820715b41e68335047e0c142ec85dd088501fe020810300fe1d72081c041008a040c07c803d002e005425484ab0b2a21ac16082c3040613cc96d8775120621bc217407f87d60104022824b045a093c08180f9007a005c00a801300fe21ac17b84af0252047488f8b2f02fe104411184eb0862058208ec103008200f402287f9049e0fac18881c509d61c2c30f407f857e040c3fc8399057e011401e810308820104125822d01f20aa400c801309d6266c104823908421b8426b894902b61f44931811d00fd0afe1f58041008a092c116824f0206447c597832304460e3421742238d5a0b6c48d412984121dd4410818f057e4b6c4d0410381f2011401e804100320054111822b03ea142c28480a10496040c1cc856c8207093c12582ff0eea1e54201862c81f300f4081804508ba089c1fb8991008200b400b80150026093c12583db05ca20fc1978323087e096c2148427083e0f341f582f305c60e3409480f9086e14dc58c84650ac638ec6498d111c82301c72144658dd618dc31a86c92566398c73591e51cd90b8e44d926305c6328a22ec04107ee040c10b845d149a13e400a839910551176020804504961174292884c88bb0fdc0208045002a1dd417243f9803200540098af087ef040c022803d0082004c111822b09d208341fb80f702fe245c29043f7807a0114081822b0082146c98d803d008a040c11580410a36004c11184e9041a092c11a8017050e011401e804107ee10ac02084ac87ef069c4c180df05c60b3e14a8d108207011401e804102060b9c127824b064608b4597911f059e0fdc1f590a720de17aa1fbc2cf1026246c35688c326620ab44d742e181b226e409689b282070b841fc8041008a092c01e8017140607144d08235050e10a408188a8838b011401e804107ee07140ba4441808a010401e84eb0863037c30f442f808a00f40208429020617fc4a444218082011412582351556093a1fcc045008200f4170818f2016280c24f43f780820114125803d258e093c07b8427083e18541e583f925290ede2818806873b069c42c4397872e00e401a8d48872f28dc733417790ca218c6b340ef82ee03ba1c7cca124c633b2008c0110d410e0e3b7813510fa1d5418a8321125102762d586651731025e04b809c869f21d41c18d9f084e15e41a788fb01820f321c1cd9f06fb109c0cd83cc817302e45154369a662283a17ace3305363bea0bbc2c9034e4c420abc29f001d04f601784bd0c5d04ee09d89428207029433380df1a5e0a6c68940a59672325203fce5301be00bc72a8e370ac23d445928e4706ea1b0c36686c701fa1ba4326872b014e040c052857104fa01fc0ab80ef027a10842b18e4c82af055c3a5851302ed0bbe01c8aa885170a8c00742538fd6123a0d3c2a107ed024e8e4809283233edc2e48fb282c3229c44588ad114605841db41778272064435882f481db067c0bb40e18e9e247c2c8893680d7301c7d0400b9b72371c035800b1b7e03841e18d0281c301ac0058dbf077a24c46de406b9b2e36e46e384c700d6340c01b83790d8a1b1c31a872b01c2305c6e240e1801636fc1ce838f19060a2c6dd406b9b8636e46e384c7001636fc1df8dbd08ba090c1238d871b6e173c17780ed0f5a36a421b906b1b81002e6dc800b1a0601ac6c3824308b901ae22e806b1906371c26385170a561c9c8108d9701c2371493a901f04a2094c0d38d7881c3371c28b84c708ca47ac80f82510f3101ae01989bd1b8d002e2348dc50016) (ReplayFast.packedGroup 6 0x20520b0c31303e202aa0a7cd97052a36520a4c2bf1421051624380c1003104fe2448264823305f408c87f4825f17ec9f440db87ea08b2066c21d05d502660378254809f28b4519865727e90036268800d013208744cb806707260e640278063095e15ac10988710c1210740f080db084a10a409783cd12b20334121824707ce428c2fe80a102d60d6c8cb40db932e019c0068399009e0e4c268858300c502662148098816b1b0c28b81a281330034268899700ce0e4c1cc804f00c615ac304839f083a24ec06683e701424c02031c289096d013e1cf8399001a142c4cb80670af213dc03180db017a10a4027813f096e43dc28785c3016a105c04c8df0827f013c06d80bb0162018c1cc800d0a16265c033856b0aca08043a189170852024440c404f81b602ec058839f073210740068393132e019c109804f095e159c09f8425078a0eec4d4844c809f003410e82130852018c02783990a16265c26885790eae024458e834e827f12bc2b384250c220f1206dc39925ed02d60e48a3915f621542d093c30d3d018e027800d00c60cbc597821d0491018e0068505073e0e6420e850b0726265c03384d10b0e10948ec84290ace0f341e280b101760eec2e8860d033a067c03187d9042e05fc04893171031026649187591ccd024651c813b05b6002a02dc855059a251a027c425073e0e6420e800d0726265c03384d105fe0f341e284af0ace15ac047824510ba0eec22680bb033a067c5e98098801b10741c98399009e265c268800d084a41cc8f180ff219e0d9c27383c5079a026c1218245012202ec05a805b077604fc0a4892c816b024c192818305d60e9a048d0ed001b140c1cc804f073e265c0338091095e15ac2b280db031e02d425980af001a070c313842508520f141e6809b048a196c174825681b710941c9839901b60734048856b009e0f141e68245051e217206dc091095e15ac1c98399009e0e7c21283c5079a036c1d780930a7a1d7c17d40db848a051442e40918a060e6402784d1217e10941e2405b8776200c4d08853069d013e1cc8429084a0e7c4cb806709a215e427b8207095612bc2b5858301fe0f141e680f904060e8c04885d10776053c8cd805b05920bac0278533021a10442d081610e821c3437182e1060a036c07283d518222712182c38f190e0bbc93189bd191d0b860ea8d9b24c60b8202dc4ab031e02d402d420789a2081c2c3405b8c0e016a103c425079a24cc268830520e6478c273820704910c164cb806707210bfe1cc85050ecd05160c79039048a051217ec56d04950b8e7e78c5d1d7d0b867198e0d137a389216ac88b114e116c45642cf89b2194a166c32104ad0ad615a87610fb90b161f383bf07d10b0e48489d505862774162895d059a04344df82c313ba265c454873f139d0b360e382cd0f6626d2166c10d058627742bf89d5132e22a40e085ab062e17dc22a846b13a50b2e33186b520961c7489242c392124c644cb833313aa0b0c199895d13aa272c175866108ea16cc4da89d308ae08f2161c00b21f20b0a162d3b702190b0e086931923d2273a160d1d712f90afe4f5826d11910af63de862920cd08be8e4822e857746742de915884bb09748ac42038a1612cc5949032817f0ffc05f8249184e093c14780c900ce142c17582e70c560d7c39981932756080c3ce40bf851e142c4c584d3126600541ff850b017d0ae62578281047d02fe638824d05d60b9c315835f0e66064c29c93ab017e0a049c7428f805205160a2853f080a142c59441458192019c0a24287a2b208dc1bd40799fca0a1c74b910500f20e6c7f74079850e3a5c0078f471fea01e40658d59006e038c61c864304223b3a143d2631fc909861668884847b06f4245907b094d08b6165884e844721641ce92f0834b069451a420985b60432102c517243208c43934203850208f41db4201842e15ca0c8c1911f7107ae1838d9883b70c1c12b4171849205c412541bf876623fa01cc033007232420aac1bf02a9074616a885e839b142c13041c58992412207ac01301e9068e0e781a2834b055c27f418780720cfa0bfc4d30409008600f802082cf01040b34175881e12e20b5c311040105760e88b36828701140a1415b83b60a3a0aac373087105464718918827f16941a8412f875e104c3cb8ad901760f1a090c195034a10d208ec15b034e0b3c68e410d93ae276c08e812f12be04344db815113be18ac09f9320823b27044ed8121025e054447289df023a257a086c12f02a223944ef895f021a05544e089db019222ac4a2811c82ab0c8c0978151021a268c4ed916f032618ac4ef895f0fda10241ff9345027e27243998c710aaa15bc3e0830b074615ac14081550892185a0aac06f11b904360978ffb13b6032408688aa82a3276c0a889c10c4a04bc4af8155065626dc3fc81392312027c1ff87ae82ab05444e0812f12be1fe4175831b02423bfa0a8c7ed065e05161ff86270fe6155c2c18810827f032445583eb07da40cc4e4412f93b604a409783ff069d04be35c8121138104a61f58958824b1c24383865920f204bc0c3815c8243242c1a380c9115625144eb862507fe25648c3895f11ca1cf208ec31f219504364ed853f0f52277c4e0895f063e08d487e89c90ff2275c47283ed2205040e203806f099d03e64998554818b0a846b9407f9d7e)))) (q (q (q (ReplayFast.packedGroup 6 0x181c1a4419d8be6456a0c8cf2d0b923c9a0c7ce311c0230e4712401383062cc42298037097a027c93a9277143e125c66e83bd002613c420687fb09fa06dc39a418384ae063c7e0819d19c6060c4cb80cb1a860e347d38fad009a06449c6419d8736060e7d38183132e06746a180cb04ad067604f875d04ad064606f8f1a831f39749318fa68307498c72e416b9cba194c72b40f98086262a00ac00324c615543a980f9002a3a1207cc555001a000c0c18753001e05ac2e58a1f006e26c407c80c282d705ac12b401581f200520c1c16b031e060c127418f80060324065818f24c63a120c7c003031e03241e080cb032214543ff80028323498c73c418f80060324065816b0aaa1d4c0068055007700ec9318e85193600cc50f416b8aaa06440b5818f105e00340c68e851d02326c74390170f621cb436592b30005063e0019263000609140c88e85106238520b5c18d032215540c7816b001a092c1e4922d05ee00a4111418f8322000c742882f048a0f040c78e14832315541238014831f145c1e4824708a2326a0c6d263000500ee01d819082d705ac0c1c0150aa905f650992b482d7461c2aa839305fa092c11b81c32392196c4364015802a4414061816b12a205644c5802d000649d428b834f017e090474d8b33195905ae00a812fa20a142c1354015825e005401680030386142c06687f91f2612cc4699274825f142c84a40c38eba342205cc4df09c23af2057c6b31ce1023e29d824b04762f6203fc1e103c607d41434069862a036202cd33101ca0742028c4ab09d24a22025c62d081d011e1ba873718e900fe03780468077126420540318b6e1832009ccf1100a337a003c06f0c45000e00183930aaa001c6a480131fa600c47e984bd1fa900c61618251069e00c4733804b1f0200ec1208fd51dd20b4c0f680df1d7e0844674403b807e3e02018c2511596434433a8673068e1a4c31a8273208a13ec06f8ebf09b233a40fa90c511f23e02003c01304a23f4c7ea803b058601441218e670062085475f84e1257a1c6c39190110cf2001c37d403180a209147d182431cce004c11a8fd3069e3f5425e825119d200c454181810ce618d427d8347092e063449140519fa6004c161803b1faa12f41288ee90096399c33581c48097086c1078ce9261a3afa01dc0690075004e6ee804b0026093c7d180bd00de399c14b8b0b1eb5004e0258013079a0f24125922d103e13942158ddc8027012c7ea800300a20164327801309c901661228ee91fa60d3c1028ebe80a3012c01dce670586000c7c0822b00b200ec1498ddd169a3d6a025c34f1faa0b0c7e980b900960d1c028821b041e0b7c6748ebf00fe3ba41218d4901be221447388bf2662238203fca8f04621a3a028c34f00a201fc67480df00d2352201fc03f1f4501fe7c0879903060d6c1ac812f262d014688f8b2f1f0202e4474889911c200fc9908fa306462322025c2c3069e3f4c05c804b1f46091c1208d491dd201447c0818319d2037c46882d727e5014610d820f19d205ac75f404b858600fc7c0821b041e3afc6ee8ce9069e3f4c05c80cb085235248418fd701be1f8a01fc29f034d004e2148ddc800700fc028803f002603fc05c8003069e276c0068fd7134215fc4ee832f165e0c9c02583808027004c029c00d0051004e1cf8f81001a3f5c00984d30339004e0069089031e00fc0019129003a004c30380af217213a46748fc7009a3f5405c806700a612e428787690a56399c0be872c80a73f5401f800305723ba484a85170ed2399a01fc75300a600fc98a8f80807f00fc7e3821b044208547e98461249a1c6c80880c300fd014e01f8fc7069e068c7c0821b044208547ea8e671fa6118475f924d0e361c8c6ee82310cf201bc7748acb1a92091404780531f46188c2148308834700fc00181a30306399c15081a79bba10a47eb41a3859200fc7d1835b06b24c5c2fd8195279a0a747334183869e1e6410f824704823afc7ea8fd31a9207b4774417d8c8205f201fc03f01723774065875c807f3f547e38ce9009a0d3c73384c9007e037c3a6403f9faa399c264834f19d200c40ef867120220e847e38d49007e091477485591d7e003410b81a31f0100fe73383a11f460034536400384a2000c01f8fd50306087410d820f1fa633a459f8ebe83070144001803f009746146ee403f8006012c01f83a12152377201fc04b000600fc84a805080d302e40658ddc80a31554161404b9f02000c8e482511f8e0d3c0f081e300a2084c10f8ebf02c633a40258c810d0219fc32086870d2601a4121897104c61d5c13282e3033e0e1a034c34f1a92420c06f806905ae09ba0bec0b9069e377406592491a9101467e3825100063f4c26f83a104223afc64090110e364af47ea40038306399c1288fc71faa13240018f8100a2233c1108ebf25fe3f4a028cfc719d20e8454182170ce249bc75f40039cce000c14e8fa28007399c7ea84c9030605f41288fc7069e091477485170cd6069c67481c904323afc271805103de000c8d741c99faa0914774851724323f4a0d3c2c91cce01941158ddd001a03040d341839cce060c7c08055074200340d1c2a11fad06761508e6683070bac1288fc71cce01546748fd509922a0c3389011190219cc31a91e51ff6070c7e9800d1d7e433c95f84e482fb4724379416b81be) (ReplayFast.packedGroup 6 0x1fe20a2c3ff002a4d22065ce571cde172c73640c58682031474b40c9a38a178200ac8430029014e0cd8248802b005402990c0814738cc71185cb1c69005686080c90406028c8a8800d07320054065862b06b6091c0a240cb860a206c1f683d08193028c7868f01098e076c39b86c70e560324121891c81934304051800d0195028e86080a322a201a41cc81c30ff1028e8a88069218203240ed8399002a03940e180bd063501c6270807080fb01f47e5405784362ad2003c1db01463e147238f8707361554161822500ae01f469a80b10016001c21489488147076c0f28f871e02028c77080550422087c75882051f09028e001824305563c047c38d3501c63ac41208f7300aa087c7c284e1257a1c8438f864b0e56028c29641e58736076e6688cd7131213340ed82410026131c02386c70e56002c2c5904719aa10ac66c41db994e334463a8517138d05ce02492b71e8500fe00d81e1007d044617e817306e500960128386815b02b408841b98af2076a087c4a1037103d6250810e803f007c07a41b180f233ea050c0a100d100160198004824b06c409241cd804a09ea052c983014906e62578288821f12a415b408f8496043c04741b3864e15fc13941ab9b7e0a446d7419f88b203ba099c2db04c104360e581ac81b3165400b802503ca07f43ef40bf875e0d8204ec3411acd01a603490c1058501a6161809500d202fa04ac095013a09b403482c3168e080c4dd819f07da0e9204ec069021a02741a38b47223e06cc099409d85a6027406480d9021a08b4034800d2591027608681ab013a4304116911f0367275411893b7121106ae04e8133839a2cbc116409d868e43041694095821a267c04a82c301921ae447e89a5276e253a04ac99f04760b4c0cf83ed04062672042c2cb0ea101a61618069010a02741998329012902764a7895504da08c204ac085066a0dec4ac408580d2043406486b912c223b42bf82db0d7208c40dc810d0192258430d895b12ae1634072813280d304341888221012a032419181b300d215fc042861b120e0b6c1314085821a15fc0d98621276e116c0f78901121e038c0d54069921a07343fb89b9010a01a204ac09d0442043418883a50c420c5c3fc93b726a20364005845308520252101c3fb0405027604e82ea81b3270c4d2826d0399027611082c906220324191809d121a07344dc808501b10276191810d013a24049db89b2813b043430d857f03660b24188809d08b6241c131d253139906ce0d881b303dd0886169832f06462774086857f136a156c4ea410f821e097c1bb419f85a60dec00a40c790e6185c05dc10b18d502d62858287016a085c0b190fd04ca14243ab8263033e0874125824901761d941c3800d0d5e1aa405e831104420b2412884f70732061c1d3837304de0bf438780c7260d0e9e00182efa4c63a1470a82791cf102d60068393073e0e64285828722b243f428486a305de05ec3ab81e10aba1abc0488cd31f023e4c7718f8b21123acc05a873685df142c143915903ce05fc12483110b2d080e1018554830f0bbc0c38d66852f0a5c6d6428586fe3caa03fc967132a0a144b9406780ce01fa018c067006102ce03380b28123265c048406380ce018a0a4c9970291013e4cb804e82c3265c0b0405b932e016a15ac99705690b564cb82d482eb019c0ba42bd80ce0af215dc0670575025e03380968513019c14442f1932e0bc2076c06701d90ade03382b6874b265c1f840db80ce036a1cec067096d0e4603387c48297019c0a542c1932e0b021c7c06707710e060338a6086f7265c4954115932e04521b9c99715f50666033819886c3019c225435f80ce18321a8c06708750d264cb875a84b3265c12c433f932e22ba193c99714810bce4cb82f2864b019c3fe413b932e04ea18fc99714e102ae4cb80aa8637265c1b04319932e1d820d4c06703510c5e4cb89028613019c3704305932e22da17fc997128d0bf64cb885485ef019c42442e980ce1742171c0670ec50b864cb86a685af019c1e940c7932e031a045c99701150b4e4cb89a0857f265c49a429f932e4b7a14ec99711210a4e4cb93f4851f265c9f94287932e28b2139c997146509be4cb8a3884d7019c3de40d5932e03520e5c997039509864cb88848057019c015423b932e227a118c997111508b64cb88a48447265c464421980ce12e2103c99711ad08064cb88e083e3265c46841ef932e21ea0f6c997117907464cb8882839b265c45641c9932e22620dbc997112d069e4cb88e68287265c45f40f7932e23a2073c9971169019e4cb8066819705143c2406d89a61432009ccdb0026109c12b401399c2004c63b8ce506ea1b1c395806d0f62339a036c42904ad004e00980e7192e339420080cb048632a466d8a271379004e0738c9700da004c8c28256802701b400980e7192e333c07b8143168e1fe20a1c0e7192e004c0368ccf058603de109850b262e13b498a401381ce325c12b801300da46146678b4b0a1603dc2788261117e050c46882d7110901b612b8ce50306039c64b8cdb034600dc0cd8c768027039c64b8257008a425487d8ce519b6060c673806d18ee293c01b86c718c61cac24b87b109fa33842ce80131969068e84986c70e564b0c33740e7a4c6336a064c46f01cd02560648067012a415a073c3ff0192019c07390c10a06)) (q (ReplayFast.packedGroup 6 0x64c2fc830d017e1d1c11440bf802a02ac08980fc80e700540f18073003e0584189802b03f202fa04fc01501ea036c06580bd0162009c01e81e30486010c123819b01560d641ad81930bf20c3404f8103002a02ac089923f0355044e3a181270b0e044c0ad409f802a02ac1ac819306b617e418680a1013e114c1e0852707061d0c15381fd0431041600a80f501b602f40588027007a078c02182470336084c0b08103854e03f698b800a81eb091c0cd825681b700f410d820f0086262c06580270486066c06d83bf07860d1407a8deb1afe37a48098d9081eb03d46f08d7d040a362a07ac8410ffe145c6c640db8006363c64488391be1032e00a80bd004e00f40f182430086091c0cd809f07d6036c164898b041e086c12b816100e60b7c02d80a12356082c1d0819900420e1405f80cb1411036e05e8027007a078c12182470336095c00a83eb0086066c02d90fd015602841ac8ae70332064c0ca819707820d7406d84150859035602489991d75034619d858f2662099c49485ad1281030600a894b06d22962013c03d03c6090c02182470336027c05880bd01820f0c1e08257084a114c00a834f00b60f84068802b11aa0b2401382df017e04d4065c07f06321fac24581250f5502fe0a580be804f0c4c172827f004d0306123819b04ae090c0cd80291b42173c04140bfa276458c10c408b83d63652041cd9b1b06131c2364079802a4c52039c4b1041e2bda022cfc9097a0f3c8f2871b0e4618c433c901d03e6077c76082ab1cd10106034819b008201cc0e58045113901ce020819b0022046c0838b0b080e01a42148427078a072c0228ad5165e020c032839f272e02fc28783b50a4a067c0398007241e498c57e407380e629442a84073802a167403c87ff04161112020c0730022046c0848407020e022c0f4819b161601a42148427078a0ec41ef808300ca0e7c9cb80bf119e0e44172878f008102fe00a806902f61f4498b820d000e0b3c907408380320e82039c011080e046c084810707ea022a022c0830336109c20f8429008a02840cb8353049234dc05f82c5252a0f141cd839900e502fe034839507261cea041c0110236109c20f8045079a2134054825506a6020a054c3dd05e101ce0228073017a0cb4041c60f049901ce03482df0022237408d840716c6042408380731646183c06a824d06a606b2039c0110236041c084840700d2066c39d83a107ea022c1a9836f00a7005410540458022053423580f523ce046c203823f0212041c05f80d5035a0d4c029824c808310a4034939705be0b24050841f084e0e54467839b00e60f340a080bb02ce2d8c1e2804523560ed40204045879a059c1d08065008a0c8c17d8522808b0054504830f002a1fac09887aa80830ba41dd8505234a13d201ec015058500ee00c84290336135c05880bd00820b2455e822703ae00ec00a8251021210a400c842721c20e3c5438347057a09c410586951d1a39a436590dc8077005439d828f04e60a4c8f4828680330df43ae88b9007a091400c800d0efa0e4c1e0803b008a040c0414045801a0f042f4877d072601140609263068602a2060c0150726003429680f70e5a0394365801324120a8c0604045802a17a43be80450e5a1b2c1b88c990196039407b40458a5a01143d8858b1cc1011672d85cb1d2100ee006803b000500f6006803d0006109c0c68e8519363a1c70a80451d0100f62138019001a1df41c9803d01fa040e9318ced09763f2a07ec019001a1df41c980839cda32843e68e76807b027c00c824902e200f4006877d24c60e4c00680a90106030667784bb1f9902a667584bb1f91020e3d8872f0cf22a0c14d80c1198d00f600a800d0efa00f464c8e691cde03942e480f703920804197832b090a07c41118139053a462201ec3710d8e1cac8248e1d0f62385a00cc00d0052109c1e6803d048a030400c8c911c6a38947178e0d008b1724091403d802a0e4c213834f00520f3400685e901f60bfc1e7803d19223894713803325d6424c02684972255006601a8018807b02f4081803503ba10a400c40358852011401e8ac1072a00a49318d271e523c8401a925c807b00f40ee8082808b10a40ee80450082020e05e8b0b1531011654481dd008a0a843e4877f005228a433a872b054615e40ee9263067a3c44213896b0c763b5c1ed82270152040a022c1dd0852062a014cf2b06fe00a465f82ab005232fc6d2819b1a563cac01b816d1e1a3a9c1cf8f43028a4b5a014c2851b4a011426a8029229a0624786404583863bec0418da5050a01140978f4708361584786841f1e7604140b980290d86453410789f101fa1ba417391d1055210dc13e829905da3c740b4832f06aa0d4c2e0815483870a140c48f0d183e00a60978ea71b4a0a140cd8d2b00523d0a0c4c083025e36940a2c4290835020e0978f431e560a1495b86c50c6a482c7998da5033634ac2c4838d010504be1c984f71e663d0c0268f2b001a3d1c2659265025e3c346d282a11c66066c0c4412f82b238cc6d282f505460e640858f1d1dd6020a014c02f18723caa00ac3ff0aaa003401481d122a20ffc3998539038601a40a28015025e1dd45b1848683a3454417581450d8213dc1ff8203002a45441e483cd08a607943d78829252a01541268541062209641a48735101a0dac0e841e5a2a2) (ReplayFast.packedGroup 6 0xe541cf9263006e027c9078e931a360dd436686971c62028e0718149031a0b7413a409fa4c6109c0bb86b3034639da01bc05707360f3402a807700020e541cf8211006e08440518d3b1aa2347c04f819e8147436c2138cfe806f00dc0518c390d66068c76540a3806e078c1e480a300523c2c4de92751db6143c04d82f7033d028e1e6845301c605240c6813310b61ebc7ce87fb084a03dc7cf85cb0ca9027e1548427096a0f3c048405787360f2402a807700020e541cf8003018600dc02b821103c6027c7f68f91137a49d40cf8eef0a1e026c17b409f9d9219ba02bc00324c602bc7414033804e00ca000c05507360e7c10a821b0002000c93180331d0638241cb8c388003086c10a839507360e7c053800100522a4c02b91e5167a1c8c38f85170cf21cac04f852d03aa10a401a80a3048a3832000c39f07360e54053821b042a01dc03280b1107a000405c8429020e4e5c0638245017610a405e82c9008234dc8e484f902760ad40cc81fd04020e440d3861b03ae4c9a063c429017a031a05cc0b9048a035c7368e051cd6081470840d79ae2035c70d868d1c15035e6ae82051ab502e66b880b91ae6035c6b783c1034635a436c8d6a81af035c35e816a81af173c48a40b991b239b47028e631cd6395c59e90450a2a1c7c732872b0782162c734400191b2498c06b8001048a37840c7871f0e56378c12b858b051610946ef40019d8602e40c786f70e3600048fd9011250235f206bc0bd085202ec9cb8a4b048a031e3578040814f086c10a83cd018e109c46c82c902ee035c93181df0cee19d4339864b0d261cac31a818f1fc2352c29680e307e609d499b80a6831f02e427d40d782ee2364127831101ae1b3439183791c0a411473540d782ee1a5c6b880d71c0e30e473140d78d6634547368e0501c6035c0a4827505a20632063c21b042a00a4549805723ca1c8c33c842702ee027e46c81df031d00ce0018395006639c404f800d0d663a0a019c0331936027c21489b0813f027c063841f1cfd031e743855f072a3a14063839f1d05031e738800306c6137c86e86c3018e296c1228e14813f000c6f8800f0446009c061803706ea26f43638d8f0e56027a111cd6d24f60e7c6f741b58b9e17340d8418186ea0de40198c7280330e7c1cc8018827b0f3c377403b817a009c09e8429007a02ec1d08abd008200ec02e9263048a299209ec347017a009c1d088d9030e04f41e0803d044e1cec8708251235606040298e691d1a327c5988e8e827b00f411383e50e7501fe0da8cb7044606d403f802700520d3c01e820f1d4204f469342239e5206d603f8029098e0d3c013803d041e06d45988ca5188a31ca0daccbd1a520db4752407f869e0e841118c911c4a38c401c89991c0238c40148e2521261b1431a81b500fe13bc2bf84291c69088e93180351b3501fe01482c9212606d433786c509ba136c31a86e509de15fc30d859f0e821ce438690e1079e0eac1f781c11436171456f8266802b005403f4111802a0442099c015026506ce00a81b280db0054036404b802a012a048c0150121013e00a804e80b7005402d4221802a28220bac01502e9087e00a8a3e84270054129420d802a1eaa105c01511dd05fe00a817e840f00545714203802a0cfa09dc0150275080600a831e83ff00543f541fd802a0bfa07fc01501fd07ce00a87be83e300541b341ef802a25320f5c015057d079600a829e83af005450341d1802a0a4a0e4c015051d070e00a8286835b00549e141ab802a09ca0d3c0152609067e00a931683330054137418d802a09820c5c0150445062600a892482f7005450e4173802a27ba0b8c015122505b600a89f282cf00541034161802a26320adc0151285056600a89f482ab0054100414f802a07c20a6c01511ed052e00a89fa829300540d34143802a050a07bc01501ed039e00a80e6828b00545214141802a27e209cc01512c504c600a893c825f00544f34125802a294a091c015130d044e00a8994820b00544c94103802a252a07ec015148903e600a8a5481eb00544fe40dd802a296206dc01513ed032e1138069149a0e2c17340bfa61a3ad2056ccc10b9232ea055cf350b923cc2016c311049e23540168da30116307c6bb88771872366a030d10500c209dc01688d5048e09040148877001e01ce6cd8c7f1a0201cc6c1402d801e05644c5802d00c203e413b91051b3631fc68083750d8e1cac0398d83013f0904823825680e70dd4363872b0d9a19343619021098a467c5058233242a421406e91ac80c34414007808b1b36053c120815918fe20e46c140438492009e01382430b86010c014819b0105010e0138073259e009c123846f0bce090c0588d3700e6018413280430336027c23791770bce34dc00684f50952160c26a841d03520e241dd85b306bd027e69b858309aa0ccc13582190cc20ec400a8273002a0a1c2bc8293051e04441eb4061808641b42c184d50422084c96783a100c213cc10c913707624092039c015004e091c23785e7008634dc836858309aa0ccc12183bf00e6027c0ff81fd041e07e419c80ad221e05241608917057e0c545e1409f9a6e13542c1846f0bce01cc8bb906d0a0a13d4237834480e709ac2938218804f00541218043048e066c01e81e3004e02c405e80db01ea041403980ab013e0d641ad83bf0786))) (q (q (ReplayFast.packedGroup 6 0x12944f640a38296019c0b8862525e60b7438883330d7e4dbc09c406781ce0fac033814b00b2288c0b980db22fe04e422b869a80b3006c07a8171007a0ccc19b87b501ce04e40a3803d066e18840e0805913ca115c11e847513c10166310811f112a0ff42bc84530fcd006e073814b003601640b88173151a056202cc0a702e200f488f82df025e028c998401b814e00f400d911f02e20b7c2bf8059025d006e05385c302e6028c00d82d925d1028e0518066814f04e40a593b702e10296008883680cf0fb40b64051838206f40c6404f80c2121a024c25d05750106171838080670944916402389ce0484028401b81ea0c740b94019879617c430740118032012400d8041107e093c2138023079a0e6c12583cb0a4a004408d8107064648b4585840716c610a40b4888d09ae013c1a9835504aa00cc12d825f05d20eec11380cb118a0d42027c01b004603bc115811d014a037c16a4041809202f40118041009e091487e8429065e109c12880111616101c20f80010032006c024877d017a0d1c011801109ae031c87083a1077e0d84033837101331b3434b827080cf014c222404f817a008c0088b0b003610a453280190002498c43f86f516623a5c72f82991c850126024803d0036000400c822a8093000400d8023003200d654380ac8037006c055841903ce008c213819b07960f341c683eb0092006c20f8429000200448528b63080e0424027800703b600d41fa80d3165e43342f4902b0b7e1b0407883110776186428780670132037c0c682e105624b940f640999a6a4bac69e40679752141c10f81bb145d001e000800705b6040c59787f9014e080a003c0dd165e001c3fc404f880e10641f5819b00020044027809901522ea41048067033d02a62e1800105b615fc0c68d5511e6479c48d81e303f200c204cd27d16aa170c852810916c60e8c1f5819b0002004403480a903c602640d781cb033e049c06c8323016601ac16d857f11e635540c6406b8b8611640828a1502be197483c86f90e0e44948ad8a48809f170c0ed806b006a15fc2e492d304b1012600d84270002008c008911f009200f402780ad838607240e881ab040647a2027c117033603b403381f7110e05bc01b40498156006e011842703360f2c20f801100920ccc08b804f00360bac17391b90bfa033a00dc20f003629340b182c6809f066c21383cd071a01a4107842703360004027832d038e0462027c42703360f341f582c9022a06cc02740498046109c0cd83cb079a00444c5841f24fa42945b184070212041c02480690152083c0f1810d05ae0d4c1ab80a1006e178c916852507b210f42914049884e066c01183cd07d600444c5842904a202e40568b23009203e406e80fd1076040a024c3cd07d612fc164800100923f8c67c8ff51aae3fcc3ff80df0a22059c0aa85c701ae16840c287408093000402480bb19ee31ec0da817d0026090465740bba61a2cc401e820f1d8d012602481b10b463562056c427004600444c5819b01724294084927d085212fc20f80ad04822a2c9cb803c815f02bc06b40ad84a2000401b81d30176060c00980ad04b6035459880be81770f341f582c9026a1dbc0ff80af8afe0312056c60f089a1814134820f007902ae00c807780ee00f2035cf8f1f3e01ac69f40359f1a3e5c69c8c071f31008e21380af0176038c01a838d08521fbc014800120ba02b405584df009a008c60481908047167416d80231e5900d61be803481c700d40cd8427079a00a405780350002066c1c687ef0a5a1cb439486cb0c6a06049268f20817700d400080af084e006420f807f071a02ec2f7842900521e7c00080fb015a02ac26f824101c617242be815d1db1038e79688391db9035e0928145094a2ea205dc0bb0002006403f83eb0592034e06180c5820603e425280fc818707cc06e40bb806a109c05cc429066643342f4832f13e2205a01ac001006a006401cc22b007900d62138429006a00a487880011c4a00e450f40af8002006455a80191e52066c01484c703021b1c395842700323cf421487b11e89029e164891703ea08a2015c20709a6092a012d0fd003e142410b802b04ca00943ab40a387ea256204fc4f50431021e360897b12fe195c4bc4085818a002a03ec5a9064202148594077800208a203ac02703c60ba41e5406f861201d425140658b0a160c3e3405f865e425c0cb86611a6e16bc2c287c680ab00dc02a824e80af08d401b405583c20762022c00103b5010e05881be806f010c126403380de15240698a4d03d2017c3e540098e2a04fa003c1ab00ce245a000c39f07360e5401b80270002498c019800711b2011402a8e8d0782021c0048e7a80ab498c01387ff06e2125c28b86c71c321cac122858b02d501161cf8395006e009c00080070ffe125c3294007a4c63a4c73b84df0ca50006000839b073e01940038003006e02f41ca80570e8e01e45978055075e014c7ed80451fb9015e1e0800700f20f8c02ac13b05b6066201bc05500ee00041ca839b073e01941e68057006e001c03e821103c6067c21380912562043c17b407d80020e6c1cf8065006e001c02b83cd072a027c03e8e6d1cc634548f287230d2e028c712407d91b2029c3398635249a01f46a340a783be109c0bb409f91b239ac6a592bb0cea1a4c0518f28806f015c1cd83cd0002) (ReplayFast.packedGroup 6 0x54051807c800b00ec013801f007a078c000807f000a109420e800f0416006401b400fa3b201ec1fa8130800b00ec000807f071a009c43b8029005e007c01e8051056a0b7c10784bf005a003c6d180530116367474f80131a4a3c440dc905f030201340e780051e2e0204361405387d60b241918014803f00ec0138001003e01ec8ec8425083a1354947803d041e078409481030242183c1e6807500620e344d4401f805e02a401d82c9007a083c16f8103003e016c00a87311752016407082570426197c183870912721a94490401f805e00ec01e820f03c2078c16f80a900020b24188824101da007c08f8533021e10b41d0845308c60fac00a8731175201640ff848d0e6a1c140688920802b005411082ad0181011e057800e808b1e3c0cb806527f6029a020c113024604142c68160807700040178301007a010401780b10076017c197866108ea04ac01b403b807a089c01782df0082011482f803b0152046c09283a1251e4e0201dc02f007a0b7c0208227017e485c2278a3b078600ea022c187005e0114212841d008e479c19180e30d0a014c0d180ca808f00f401782df0592011c08d805107420fac11081a703fe0cc2023c187005e23641a3804701e6038c04c8378808f01040c3804500f6091402e83a1077e021a020c02f049e223441f83230082011c212803d05be0f341f582f32602019c00a8221025a0302020c24f06aa0d4c191808f05be00f2017c079005d00d601382c9001e235443b8295048201ca017c01100160044175803503c2078c4f8802700020b940178057006e012c06d808901b20b8c020870326aa0e340e583250212039c141809e80af0bac01a81e103c627c401382e5005e090408b80f701e203e408a80f500ae0fac1e68467026d015e07881ad01ea129407c4035805e000401a404b81ee03c407a87b701f1011e0bb8045a53229fc0d1834a805f00a402585c300ae0114000877f1e16009c25e8d23005e3c0402387590d92145c3808ed304823bfc237860f1e1210dc22f405780960ccc0388579085202b40008027010601fc21283eb01d2015a041c04b00e210a405685c30052090404140ad8b8600a448a80d480e30044038404b809600446cb404b80220bac05b81e103c627c400082e500e24764046909f008204a403f83f5009501c605b89f1004e00041728029001e1e7c016807f071a21dc03882411e223a7c05692b280e321dc1548da300e202e495986c3202203246bb40b980e232dc7908ea114623b5c1b281cf02a619f428b857b093902de0089300810f034c06b80bb04f2038a02bc0b70172021a00dc057003500ae015801a80a309440284025804a006a00cc25100310126024801a80df01bc00d406580ca006a02fc05f00350026004801a80d30944034409584a2025201fc03f0035012e128804a826309440ba412f84a20ae2095c25122c9007e00f801a8253058c00d412784a20732092c2510f49022657f801a8007000c04441218906006a08fc9750035047612882028237094439d4119800624fa08bc6a90035043e181801a821b000c416410b8a62006a084c7650035041e27c801a8207293400d40fd8006249a07dc25103d5028612880a081f309440e840f784a2072207ac251038503c612881aa81df17b400d405d80ba006a076c2650035039e12f801a81c7000c6b340df8006391a06dc2390035036611b801a81af000c6b940d580063892069c0031ab9033e0018e008197000c74740c784a208fa062c549003502ee0018d6a816f02dc04340b9836e263c1528984815b060c0958012815706a41d98742814b4c8409240038022000c0ee80a50156498c6f040a5801a0292055c00303ba02b40558429149502ae00180aa815b0044056842503ba00040c386fb0cea1cac33b86cb098602e412283791bc642b46c540b983ba000400881870df619dc36580bb24c602e205dc4c302f21cdc0088ddb071a0f32056c003125d02969318a7e800700f4056800d014a000c00081dd14fa015c90b40ad80060774056810b18d6093a052c03d0022000c052800d015902960ee8001030e029411388d90c9e077c33992630c6a376c6f191e51bc102ce0f285ba814b00f40ee8003000208ac01cc00d0149000e0088003001a00e4059803d0ad600040ee822706462e02059c00d019500e6001800d0071000e05980c5048a07743be8001030e077c93186750172366c39580030176033c15980be80070e641c98003018e12ec0e28fca819f02cc065d0010175031e0008cab09763b9a062d263018e077405980b90efa000406283991afa000c0a88c3c818f02cc05d80c58566400405fc35306aa0c8c36a40bb83ba0004113803c8173000464340398002077401c40b38682002a055d263015502b69318a6a81570a5c12b4061801a461403040a99ff6006a053c6b70035028e1f581a114ad01f60a4814301ee2b1c0c5405180a200f202cc3a90319014602c810302b62ea4033832300fa014455b814c80a315fc028845b064217d42e9819d0262169c2318b1080fb040c0ad83eb027604a48d5814d11e601f4098406782b62ea4081857f0312083416f911f0ab6053202cc32f006e11d40a3866108de16c491c860e8037006c07a80590281006e00d814080b300f402c8423066e1ed202cc0a300ce052c31080591222)) (q (ReplayFast.packedGroup 5 0x2c0bf800900a2067c16d80dd04ae000c002800103c2142488f832307320e4c00c809100861d0c031400b800e000c000804f0866021404e83990fca0244072813c800f000c005400580020e7c0088001001a0004001800f02fe134c0138005006e013c0d2801303c2001c0d28277009e13dc1cc85410ada0f240c6839d01361d0c00a80f1016603ea00ac1030e05004e000800301fe01b404a801b0045003e0028001000600e2003c917023a0122002c011000e00140138241000205fc0008399079a114c00784f7016a004c07880f7023a040407c4013820e040c094882a801f000400180950055001e000800d0002061c002800309ee021421983990fca039414e818d029e052406f836b143d00160008003001a013a001c001158200140008003043a134c84a81ef02fe01840f880ff00d2005c08580a9051a0e44173400380220014000800d0006093c2c083990726185c01e82df0a0a142451d82bd017a0f04117805a800700040c3800d0efa0014191832f06aa0e641c98007048a02c449d803d05be085c009800f05f20ddc05080c5004a000c1bc86c32042046410082ee802703ac1e0810c801f05941a58a7f10720d32003c24b01261c0a002c001073e004400080cd000e20740024007800203340028329017a000412583990726024c3bc400580020034175821d042e001c1c98005000200341cc821d0c2e0abc1c98c27006e1424282821705ca0444081822f025e42fa003c00105d60b94006821d042e0e641c980050a121414003804b0002003408382190aea0a0492b8334800f1df40b28a7f253e03f49734005830e1df406a80cf1b3a0de427186c320220b9415480c8800300440178005223e00040028077000a00bc597803d0456009c0f181e1000e003c01b835906b601ec8ec808d213e064c0ca85f90bfa1f4418587e9007e2b3c00e80c6801f0014017803d002a014415a822b04820c8c188800703c2078c0138b2f00f602349ed800b05b6037400981fb012e0e8c21283cd00620fac0354007800e003c0ab8256801f00140054007807a0014017822b06460054028801303c2078c013800b001e0b6c003801f07ea0e8405583c8803f024400cc105014a05ea00ac005005e00f40778013833e002a007c0350051001601783010076009c0178005065e00dc0078d370cc216d42ea80330795003e0178005065e425c0ca8037007602a406d800f05ce01bc69b400f841e0112002c03b004e0004164802f003e00f416f81e300a20014050800f006e00540098425083a006200ac03707d6016c1d083c90ada00841c28033024e0152009c041008e0b34061400f8646) (ReplayFast.packedGroup 0 0x41cf8001001a00440028001000600f4597800702ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26684 : (runProg 6 (evenMask 217) (s26684,get4 s26684 0) p26684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h26 h56 h86 h88 h90 h100 h102 h106 h108 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26684 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4424,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,(R Z5605 u56 56),Z960,Z960⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z6547 u98 98),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u127 Z3252 127),(R Z7174 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4740 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1274,(R Z5991 u98 98),Z1274,Z1274⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6735 u10 10),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3505,Z7274,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4925 u20 20) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1483,(R Z6144 u10 10),Z1483,Z1483⟩,⟨(R (R (R Z2673 u20 20) u36 36) u56 56),(R (R Z6887 u10 10) u88 88),(R (R (R Z2673 u20 20) u36 36) u56 56),(R (R (R Z2673 u20 20) u36 36) u56 56)⟩,⟨Z3746,(R (R Z7502 u88 88) u98 98),Z3746,Z3746⟩⟩,⟨⟨(R u15 Z726 15),Z5147,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1788 u36 36),Z6340,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2986 u42 42),(R Z7067 u10 10),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨(R Z4044 u124 124),(R Z7645 u98 98),(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4504 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1016,(R Z5707 u124 124),Z1016,Z1016⟩,⟨(R u106 Z2169 106),Z6575,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3270 63),(R Z7203 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z249,(R Z4771 u20 20),Z249,Z249⟩,⟨(R u26 Z1303 26),(R Z6031 u10 10),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u113 Z2526 113),(R Z6762 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3572,(R (R Z7310 u88 88) u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z519 15),(R Z4990 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1519 26),Z6182,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2743 113),(R Z6946 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3799,(R (R Z7522 u88 88) u98 98),Z3799,Z3799⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5219 u20 20) u56 56),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 (R Z1867 u98 98) 100),Z6402,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨(R Z3095 u44 44),(R (R Z7091 u10 10) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨(R (R Z4106 u76 76) u112 112),(R Z7687 u118 118),(R (R Z4106 u76 76) u112 112),(R (R Z4106 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4552,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1107 86),(R (R Z5859 u107 107) u112 112),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2326,Z6631,Z2326,Z2326⟩,⟨Z3357,Z7224,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z309 15),(R Z4836 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1389,Z6075,Z1389,Z1389⟩,⟨(R u49 Z2544 49),(R Z6805 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3620,(R Z7358 u98 98),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z646 79),(R Z5050 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6212,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2846 127),Z6985,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3863,(R Z7563 u88 88),Z3863,Z3863⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5266 u20 20) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1959 102),Z6452,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3175,(R Z7112 u10 10),Z3175,Z3175⟩,⟨(R Z4168 u107 107),(R Z7730 u118 118),(R Z4168 u107 107),(R Z4168 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4706,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1174,Z5956,Z1174,Z1174⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6703 u118 118),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3454,Z7247,Z3454,Z3454⟩⟩,⟨⟨Z366,(R (R Z4898 u56 56) u112 112),Z366,Z366⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z6114 u10 10) u88 88),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2598 49),Z6835,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3684,(R Z7424 u98 98),Z3684,Z3684⟩⟩,⟨⟨Z695,(R Z5072 u20 20),Z695,Z695⟩,⟨(R Z1657 u88 88),Z6260,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2921 49),(R Z7040 u10 10),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨(R Z3976 u76 76),(R Z7596 u98 98),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u86 Z902 86),Z5431,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2024,Z6500,Z2024,Z2024⟩,⟨(R Z3224 u118 118),(R (R Z7134 u10 10) u98 98),(R Z3224 u118 118),(R Z3224 u118 118)⟩,⟨(R (R Z4232 u20 20) u107 107),(R (R Z7766 u98 98) u118 118),(R (R Z4232 u20 20) u107 107),(R (R Z4232 u20 20) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4456 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z966,(R (R Z5647 u56 56) u112 112),Z966,Z966⟩,⟨(R Z2104 u42 42),(R Z6558 u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3256 127),Z7181,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4750 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1283 u90 90),Z6003,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2476 u44 44),(R Z6741 u10 10),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3524,Z7280,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4934 u20 20) u56 56) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1495,(R Z6158 u10 10),Z1495,Z1495⟩,⟨(R u100 Z2689 100),(R Z6894 u10 10),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3760,(R Z7508 u88 88),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z732 15),(R Z5184 u56 56),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1801 100),(R Z6352 u88 88),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z3018,(R Z7071 u10 10),Z3018,Z3018⟩,⟨(R Z4052 u76 76),(R Z7651 u98 98),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1021 u88 88),(R Z5744 u56 56),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6595 u118 118),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3294 127),(R Z7207 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4781 u20 20) u56 56),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1341,Z6040,Z1341,Z1341⟩,⟨(R u113 Z2530 113),Z6782,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3579,Z7321,Z3579,Z3579⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z5001 u76 76),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u86 Z1534 86),Z6188,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R Z2775 u22 22) u56 56),(R Z6956 u88 88),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,⟨Z3811,(R (R Z7528 u88 88) u98 98),Z3811,Z3811⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5243 u20 20) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1893 u38 38),(R Z6410 u98 98),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3127 63),(R Z7095 u10 10),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R (R Z4116 u76 76) u124 124),(R (R Z7695 u98 98) u118 118),(R (R Z4116 u76 76) u124 124),(R (R Z4116 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨Z88,(R Z4640 u56 56),Z88,Z88⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R Z5864 u112 112) u124 124),(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2342,(R Z6647 u118 118),Z2342,Z2342⟩,⟨Z3375,Z7229,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z335 79),(R Z4846 u56 56),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1394,Z6090,Z1394,Z1394⟩,⟨(R u49 Z2548 49),Z6814,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3637,Z7363,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5054 u56 56) u76 76) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1617,Z6222,Z1617,Z1617⟩,⟨(R u127 Z2852 127),(R Z6994 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3873,Z7567,Z3873,Z3873⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5290 u20 20) u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z6460,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨Z3194,(R Z7117 u10 10),Z3194,Z3194⟩,⟨(R Z4178 u56 56),(R Z7737 u98 98),(R Z4178 u56 56),(R Z4178 u56 56)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4716 u112 112) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1180 u88 88),Z5963,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2382 102),(R Z6711 u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3462,(R Z7253 u98 98),Z3462,Z3462⟩⟩,⟨⟨Z375,(R Z4902 u56 56),Z375,Z375⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z6121 u10 10),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u113 Z2624 113),(R Z6841 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3697,(R Z7446 u98 98),Z3697,Z3697⟩⟩,⟨⟨Z703,Z5126,Z703,Z703⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6288 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2946 113),(R Z7044 u10 10),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R Z3984 u20 20),Z7617,(R Z3984 u20 20),(R Z3984 u20 20)⟩⟩,⟨⟨Z935,(R Z5441 u124 124),Z935,Z935⟩,⟨Z2029,(R Z6526 u118 118),Z2029,Z2029⟩,⟨(R Z3228 u118 118),(R (R Z7143 u10 10) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩,⟨(R (R Z4242 u20 20) u56 56),(R Z7828 u118 118),(R (R Z4242 u20 20) u56 56),(R (R Z4242 u20 20) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4470,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,(R Z5660 u56 56),Z999,Z999⟩,⟨(R u106 Z2115 106),(R (R Z6562 u98 98) u118 118),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3260 127),(R Z7192 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4756,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1289 26),Z6019,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u49 Z2509 49),(R Z6750 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3546,Z7289,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z449 65),(R Z4955 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,(R (R Z6164 u10 10) u118 118),Z1500,Z1500⟩,⟨(R u49 Z2701 49),Z6904,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3764,(R (R Z7512 u88 88) u98 98),Z3764,Z3764⟩⟩,⟨⟨(R u15 Z741 15),(R Z5189 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1851 100),(R Z6360 u88 88),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z3037 63),(R (R Z7080 u10 10) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4074 u76 76),Z7670,(R Z4074 u76 76),(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4536,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1046 u22 22),(R Z5749 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2204,Z6603,Z2204,Z2204⟩,⟨Z3318,(R Z7212 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4801,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1366,Z6052,Z1366,Z1366⟩,⟨(R u113 Z2535 113),(R Z6793 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3595,(R Z7333 u98 98),Z3595,Z3595⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z5011 u76 76),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1542,(R Z6196 u98 98),Z1542,Z1542⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6961 u98 98),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3823,(R Z7535 u88 88),Z3823,Z3823⟩⟩,⟨⟨(R u15 Z759 15),(R Z5253 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1900 102),Z6428,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z3152 127),(R Z7104 u10 10),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R Z4124 u20 20),Z7711,(R Z4124 u20 20),(R Z4124 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4678 u107 107) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1129,(R Z5868 u124 124),Z1129,Z1129⟩,⟨Z2347,(R Z6668 u118 118),Z2347,Z2347⟩,⟨Z3395,Z7235,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z344 79),(R Z4856 u56 56),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1400,Z6099,Z1400,Z1400⟩,⟨(R u113 Z2569 113),(R Z6819 u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3644,(R Z7398 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z669,(R Z5060 u20 20),Z669,Z669⟩,⟨Z1631,Z6230,Z1631,Z1631⟩,⟨(R Z2906 u118 118),Z7006,(R Z2906 u118 118),(R Z2906 u118 118)⟩,⟨Z3878,Z7577,Z3878,Z3878⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5302 u20 20) u107 107),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1978,Z6482,Z1978,Z1978⟩,⟨Z3200,(R Z7122 u10 10),Z3200,Z3200⟩,⟨Z4186,(R (R Z7746 u98 98) u118 118),Z4186,Z4186⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4724 u56 56) u124 124),Z173,Z173⟩,⟨(R (R (R Z1204 u20 20) u22 22) u56 56),Z5972,(R (R (R Z1204 u20 20) u22 22) u56 56),(R (R (R Z1204 u20 20) u22 22) u56 56)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6716,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3488,Z7258,Z3488,Z3488⟩⟩,⟨⟨Z392,(R Z4910 u76 76),Z392,Z392⟩,⟨Z1469,(R Z6128 u10 10),Z1469,Z1469⟩,⟨(R u113 Z2635 113),(R Z6867 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3704,(R Z7489 u88 88),Z3704,Z3704⟩⟩,⟨⟨Z714,(R Z5134 u112 112),Z714,Z714⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6300,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2955 113),(R Z7050 u10 10),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z4008,(R Z7632 u118 118),Z4008,Z4008⟩⟩,⟨⟨(R Z941 u20 20),(R Z5462 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),(R Z6534 u98 98),(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨(R u63 Z3237 63),(R (R Z7156 u10 10) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩,⟨(R Z4250 u20 20),(R Z7849 u118 118),(R Z4250 u20 20),(R Z4250 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1006,(R (R Z5702 u56 56) u112 112),Z1006,Z1006⟩,⟨(R Z2135 u107 107),(R Z6567 u98 98),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3264,Z7199,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z238 65),(R Z4765 u56 56),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1295 26),(R Z6024 u118 118),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u49 Z2518 49),(R Z6754 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3553,Z7295,Z3553,Z3553⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4985 u76 76) u107 107),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1510,Z6174,Z1510,Z1510⟩,⟨(R u49 Z2719 49),Z6911,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3774,(R Z7518 u88 88),Z3774,Z3774⟩⟩,⟨⟨(R u79 Z745 79),(R Z5209 u20 20),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z6388 u88 88),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z3073,(R (R Z7084 u10 10) u88 88),Z3073,Z3073⟩,⟨(R Z4092 u76 76),(R Z7683 u118 118),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4544 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1053 86),(R (R Z5835 u56 56) u124 124),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2300,Z6616,Z2300,Z2300⟩,⟨Z3325,(R Z7217 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4827,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1375,(R Z6063 u98 98),Z1375,Z1375⟩,⟨(R u113 Z2540 113),(R Z6797 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3615,Z7346,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5046 u76 76) u107 107),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6202,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2834 127),Z6978,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3858,(R Z7551 u88 88),Z3858,Z3858⟩⟩,⟨⟨(R u15 Z763 15),(R Z5257 u20 20),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,(R Z6444 u118 118),Z1911,Z1911⟩,⟨(R u127 Z3163 127),(R (R Z7108 u10 10) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨Z4146,Z7717,Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4694 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,(R (R Z5872 u56 56) u124 124),Z1154,Z1154⟩,⟨Z2358,(R Z6696 u118 118),Z2358,Z2358⟩,⟨Z3434,Z7241,Z3434,Z3434⟩⟩,⟨⟨Z356,(R (R Z4891 u56 56) u107 107),Z356,Z356⟩,⟨(R u26 Z1407 26),(R Z6108 u10 10),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2594,Z6828,Z2594,Z2594⟩,⟨Z3663,(R Z7407 u88 88),Z3663,Z3663⟩⟩,⟨⟨Z691,(R Z5068 u20 20),Z691,Z691⟩,⟨(R Z1653 u88 88),Z6246,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2910 u88 88),(R Z7036 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3882,Z7585,Z3882,Z3882⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5309 u20 20) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2004,Z6490,Z2004,Z2004⟩,⟨Z3213,(R Z7127 u10 10),Z3213,Z3213⟩,⟨(R Z4208 u20 20),(R (R Z7757 u98 98) u118 118),(R Z4208 u20 20),(R Z4208 u20 20)⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4733 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u26 Z1236 26),Z5982,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6721 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3496,Z7265,Z3496,Z3496⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4919 u76 76) u124 124),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1479,(R Z6135 u10 10),Z1479,Z1479⟩,⟨(R (R Z2669 u20 20) u56 56),Z6882,(R (R Z2669 u20 20) u56 56),(R (R Z2669 u20 20) u56 56)⟩,⟨Z3733,(R Z7497 u88 88),Z3733,Z3733⟩⟩,⟨⟨Z720,(R Z5142 u107 107),Z720,Z720⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6312 u98 98),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2965,(R Z7056 u10 10),Z2965,Z2965⟩,⟨(R Z4034 u112 112),Z7640,(R Z4034 u112 112),(R Z4034 u112 112)⟩⟩,⟨⟨Z950,(R (R Z5503 u56 56) u112 112),Z950,Z950⟩,⟨(R u102 Z2060 102),(R Z6539 u98 98),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3248 127),(R (R Z7168 u10 10) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4356 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4440,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,(R Z5606 u124 124),Z961,Z961⟩,⟨(R u102 Z2072 102),(R Z6548 u98 98),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z3253 127),Z7176,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4747 u76 76) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1277,Z5994,Z1277,Z1277⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6736 u10 10),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3517,Z7275,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4926 u20 20) u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1490,(R Z6148 u10 10),Z1490,Z1490⟩,⟨(R u100 Z2679 100),(R Z6889 u10 10),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3756,(R Z7503 u88 88),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z727 15),(R Z5169 u56 56),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1789 u36 36),(R Z6342 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u106 Z2997 106),(R (R Z7068 u10 10) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z4046,(R Z7648 u98 98),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4506 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1017 u88 88),(R Z5729 u56 56),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u106 Z2172 106),Z6587,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3271 63),(R Z7204 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4772 u20 20),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u26 Z1306 26),(R Z6032 u10 10),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u113 Z2527 113),Z6763,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3574,(R Z7311 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4998 u76 76) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1528 86),Z6184,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2744 113),(R Z6947 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3800,(R (R Z7524 u88 88) u98 98),Z3800,Z3800⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5220 u20 20) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,Z6404,Z1871,Z1871⟩,⟨(R Z3096 u44 44),(R (R Z7092 u10 10) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨(R (R Z4108 u76 76) u112 112),(R Z7690 u98 98),(R (R Z4108 u76 76) u112 112),(R (R Z4108 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4634 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1108 86),(R (R (R Z5860 u56 56) u107 107) u124 124),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2331,Z6639,Z2331,Z2331⟩,⟨Z3359,(R Z7225 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z320 15),Z4837,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1390,Z6079,Z1390,Z1390⟩,⟨(R u49 Z2545 49),Z6806,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3632,(R Z7359 u98 98),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5051 u56 56) u76 76) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6218,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2847 127),Z6989,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3864,(R (R Z7564 u88 88) u118 118),Z3864,Z3864⟩⟩,⟨⟨(R u15 Z768 15),(R Z5267 u20 20),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1965 102),(R Z6454 u98 98),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z3177,(R Z7114 u10 10),Z3177,Z3177⟩,⟨Z4170,Z7731,Z4170,Z4170⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4710 u56 56) u112 112),Z139,Z139⟩,⟨(R Z1176 u88 88),(R Z5959 u10 10),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6704 u118 118),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3456,(R Z7248 u98 98),Z3456,Z3456⟩⟩,⟨⟨Z369,(R (R Z4899 u112 112) u124 124),Z369,Z369⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z6116 u10 10) u88 88),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u49 Z2610 49),Z6836,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3686,Z7427,Z3686,Z3686⟩⟩,⟨⟨(R Z696 u10 10),(R Z5099 u56 56),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6264,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2932 49),(R Z7041 u10 10),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3978,Z7601,Z3978,Z3978⟩⟩,⟨⟨(R u86 Z903 86),Z5432,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2025,Z6518,Z2025,Z2025⟩,⟨(R Z3225 u118 118),(R (R (R Z7135 u10 10) u98 98) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩,⟨(R Z4236 u20 20),(R Z7767 u98 98),(R Z4236 u20 20),(R Z4236 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4458 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z967,(R (R Z5648 u112 112) u124 124),Z967,Z967⟩,⟨(R Z2105 u42 42),(R Z6559 u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3257 127),(R Z7186 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4751 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1285 u90 90),Z6008,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2477 u44 44),(R (R Z6746 u10 10) u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3525,(R Z7281 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4935 u20 20) u76 76) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1496,(R Z6160 u10 10),Z1496,Z1496⟩,⟨(R u100 Z2692 100),(R (R Z6899 u10 10) u118 118),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3761,(R Z7509 u88 88),Z3761,Z3761⟩⟩,⟨⟨(R u15 Z734 15),(R Z5185 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1817 u107 107),(R Z6354 u88 88),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z3023 63),(R (R Z7072 u10 10) u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨(R (R Z4056 u20 20) u76 76),Z7653,(R (R Z4056 u20 20) u76 76),(R (R Z4056 u20 20) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4524,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1022 u88 88),(R Z5745 u124 124),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u106 Z2181 106),(R Z6596 u118 118),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3299 127),(R Z7208 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4782 u20 20) u124 124),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1343,Z6044,Z1343,Z1343⟩,⟨(R u113 Z2531 113),(R Z6783 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3589,Z7328,Z3589,Z3589⟩⟩,⟨⟨(R Z586 u10 10),(R (R Z5008 u76 76) u112 112),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u86 Z1535 86),Z6190,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z6957 u88 88) u118 118),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3813,(R (R (R Z7529 u88 88) u98 98) u118 118),Z3813,Z3813⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5244 u20 20) u56 56),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),(R Z6412 u98 98),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3128 63),(R Z7096 u10 10),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R Z4118 u76 76),(R Z7696 u98 98),(R Z4118 u76 76),(R Z4118 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4644 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z5865 u112 112),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2343,Z6651,Z2343,Z2343⟩,⟨Z3378,Z7231,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z340 79),(R Z4847 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1395 26),Z6092,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2549 49),(R Z6816 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3639,(R Z7368 u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5055 u56 56) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1627,Z6224,Z1627,Z1627⟩,⟨Z2855,(R Z6998 u98 98),Z2855,Z2855⟩,⟨Z3874,(R Z7568 u98 98),Z3874,Z3874⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5291 u20 20),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),Z6464,(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨Z3195,(R (R Z7118 u10 10) u98 98),Z3195,Z3195⟩,⟨(R Z4180 u56 56),(R (R Z7739 u98 98) u118 118),(R Z4180 u56 56),(R Z4180 u56 56)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4718 u112 112),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1181,Z5964,Z1181,Z1181⟩,⟨(R u102 Z2383 102),(R Z6712 u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3463,(R Z7254 u98 98),Z3463,Z3463⟩⟩,⟨⟨Z377,(R Z4903 u124 124),Z377,Z377⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z6122 u10 10),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2632 113),(R Z6844 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3699,(R Z7450 u98 98),Z3699,Z3699⟩⟩,⟨⟨Z707,Z5127,Z707,Z707⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6292,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2947 113),(R Z7045 u10 10),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z4000,Z7627,Z4000,Z4000⟩⟩,⟨⟨(R Z938 u20 20),(R Z5451 u56 56),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2030,(R Z6528 u118 118),Z2030,Z2030⟩,⟨(R Z3229 u118 118),(R (R Z7150 u10 10) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩,⟨(R (R Z4244 u20 20) u56 56),Z7829,(R (R Z4244 u20 20) u56 56),(R (R Z4244 u20 20) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4472,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1000,Z5662,Z1000,Z1000⟩,⟨(R u106 Z2116 106),(R (R Z6563 u98 98) u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3261 127),Z7194,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4757,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1290 26),Z6020,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u49 Z2510 49),Z6751,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3547,(R Z7290 u118 118),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4963 u56 56) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1501 26),(R Z6166 u10 10),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2705 49),Z6905,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3765,(R Z7514 u88 88),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5190 u56 56) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z6362 u88 88) u98 98),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z3057 127),(R Z7081 u10 10),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4076 u76 76),(R Z7671 u118 118),(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4538 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1048 u22 22),(R (R Z5750 u56 56) u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2212 u44 44),Z6607,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3319,(R (R Z7213 u88 88) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u102 Z286 102),Z4802,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1369,Z6054,Z1369,Z1369⟩,⟨(R u113 Z2536 113),(R Z6794 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3596,Z7336,Z3596,Z3596⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5033 u56 56) u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u86 Z1546 86),Z6198,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2806,Z6970,Z2806,Z2806⟩,⟨Z3830,(R (R Z7537 u88 88) u118 118),Z3830,Z3830⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5254 u20 20) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1901 102),Z6434,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z3153 127),(R (R Z7105 u10 10) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4140,Z7714,Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4682 u56 56) u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1130,(R (R (R Z5869 u56 56) u112 112) u124 124),Z1130,Z1130⟩,⟨Z2348,Z6672,Z2348,Z2348⟩,⟨Z3397,(R Z7236 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z346 79),(R Z4857 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1401,Z6100,Z1401,Z1401⟩,⟨(R u113 Z2571 113),Z6822,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3645,(R Z7399 u88 88),Z3645,Z3645⟩⟩,⟨⟨Z671,(R Z5061 u20 20),Z671,Z671⟩,⟨Z1644,Z6231,Z1644,Z1644⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7020 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3879,(R Z7578 u98 98),Z3879,Z3879⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5304 u20 20) u56 56),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,Z6484,Z1989,Z1989⟩,⟨Z3203,(R Z7124 u10 10),Z3203,Z3203⟩,⟨Z4188,(R Z7751 u98 98),Z4188,Z4188⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4726 u56 56),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),(R Z5974 u88 88),(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨(R u106 Z2393 106),(R Z6717 u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3489,Z7259,Z3489,Z3489⟩⟩,⟨⟨Z394,(R Z4916 u76 76),Z394,Z394⟩,⟨Z1470,(R (R Z6130 u10 10) u98 98),Z1470,Z1470⟩,⟨(R u113 Z2636 113),Z6868,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3716,(R Z7490 u88 88),Z3716,Z3716⟩⟩,⟨⟨Z715,(R Z5135 u56 56),Z715,Z715⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6302,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2956 113),(R (R Z7051 u10 10) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z4020,(R Z7633 u98 98),Z4020,Z4020⟩⟩,⟨⟨Z943,(R Z5485 u56 56),Z943,Z943⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),(R Z6535 u98 98),(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨(R u63 Z3239 63),(R Z7157 u10 10),(R u63 Z3239 63),(R u63 Z3239 63)⟩,⟨(R Z4252 u20 20),Z7850,(R Z4252 u20 20),(R Z4252 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4498 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1010,(R Z5704 u112 112),Z1010,Z1010⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6568 u98 98),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3265 63),(R Z7200 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4766 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1297 26),Z6027,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u49 Z2520 49),Z6757,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3563,Z7300,Z3563,Z3563⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4987 u76 76) u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1512 26),Z6176,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2724,Z6914,Z2724,Z2724⟩,⟨Z3793,(R Z7519 u88 88),Z3793,Z3793⟩⟩,⟨⟨(R u79 Z746 79),(R Z5210 u20 20),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z6390 u88 88),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z3082,(R (R (R Z7085 u10 10) u88 88) u98 98),Z3082,Z3082⟩,⟨(R (R Z4098 u76 76) u107 107),Z7684,(R (R Z4098 u76 76) u107 107),(R (R Z4098 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4546 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1057 86),(R Z5836 u56 56),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2301,Z6618,Z2301,Z2301⟩,⟨Z3326,Z7218,Z3326,Z3326⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4832 u107 107),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1376,(R Z6064 u98 98),Z1376,Z1376⟩,⟨Z2541,(R Z6802 u88 88),Z2541,Z2541⟩,⟨Z3616,(R Z7351 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5047 u76 76) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6204,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2837 127),Z6979,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3859,(R (R Z7555 u88 88) u118 118),Z3859,Z3859⟩⟩,⟨⟨(R u15 Z764 15),(R Z5260 u20 20),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1923,Z6446,Z1923,Z1923⟩,⟨(R u127 Z3164 127),(R Z7109 u10 10),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z4148,Z7727,Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4696 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z5942,Z1167,Z1167⟩,⟨Z2364,Z6698,Z2364,Z2364⟩,⟨Z3437,Z7244,Z3437,Z3437⟩⟩,⟨⟨Z359,(R Z4893 u107 107),Z359,Z359⟩,⟨(R u26 Z1410 26),(R Z6110 u10 10),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2595 49),(R Z6829 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3665,(R Z7408 u88 88),Z3665,Z3665⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z5069 u20 20) u112 112),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1654 u88 88),Z6248,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7037 u10 10),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,⟨Z3883,(R Z7590 u98 98),Z3883,Z3883⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5310 u20 20) u56 56) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2006,Z6492,Z2006,Z2006⟩,⟨Z3216,(R (R Z7128 u10 10) u98 98),Z3216,Z3216⟩,⟨(R Z4210 u20 20),(R Z7763 u98 98),(R Z4210 u20 20),(R Z4210 u20 20)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4734 u20 20) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u26 Z1238 26),Z5984,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6730,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3498,Z7269,Z3498,Z3498⟩⟩,⟨⟨(R Z404 u88 88),(R Z4920 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1480,(R Z6136 u10 10),Z1480,Z1480⟩,⟨(R (R (R Z2670 u20 20) u36 36) u56 56),(R Z6883 u118 118),(R (R (R Z2670 u20 20) u36 36) u56 56),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩,⟨Z3739,(R (R Z7499 u88 88) u118 118),Z3739,Z3739⟩⟩,⟨⟨Z721,(R Z5144 u112 112),Z721,Z721⟩,⟨Z1765,Z6316,Z1765,Z1765⟩,⟨(R u26 Z2969 26),(R Z7057 u10 10),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨(R Z4036 u112 112),(R Z7641 u118 118),(R Z4036 u112 112),(R Z4036 u112 112)⟩⟩,⟨⟨Z951,(R (R Z5506 u56 56) u124 124),Z951,Z951⟩,⟨(R u100 Z2062 100),(R Z6540 u98 98),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z3249 127),(R Z7169 u10 10),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4358 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4448 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z964,(R (R Z5639 u107 107) u112 112),Z964,Z964⟩,⟨Z2083,(R Z6555 u98 98),Z2083,Z2083⟩,⟨(R u127 Z3254 127),(R Z7178 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4748 u56 56) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1280,Z5995,Z1280,Z1280⟩,⟨Z2468,(R Z6737 u10 10),Z2468,Z2468⟩,⟨Z3519,(R Z7276 u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4929 u20 20) u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1491,(R Z6155 u10 10),Z1491,Z1491⟩,⟨(R u100 Z2683 100),(R Z6890 u10 10),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3758,(R Z7504 u88 88),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5179 u107 107) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1797 100),Z6348,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u106 Z3008 106),(R Z7069 u10 10),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z4048,(R Z7649 u98 98),Z4048,Z4048⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4508 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1018 u88 88),(R (R Z5740 u56 56) u107 107),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6591,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3274 63),(R (R Z7205 u88 88) u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4773 u20 20),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 (R Z1311 u10 10) 26),Z6034,(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R u113 Z2528 113),(R Z6765 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3575,(R Z7317 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4999 u56 56) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1529,Z6185,Z1529,Z1529⟩,⟨(R u113 Z2745 113),(R Z6948 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3803,(R (R Z7525 u88 88) u98 98),Z3803,Z3803⟩⟩,⟨⟨(R u79 Z751 79),(R Z5221 u20 20),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1887,Z6406,Z1887,Z1887⟩,⟨(R Z3097 u44 44),(R (R (R Z7093 u10 10) u88 88) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨(R (R Z4110 u56 56) u76 76),(R Z7693 u98 98),(R (R Z4110 u56 56) u76 76),(R (R Z4110 u56 56) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4636 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1110 86),(R (R Z5861 u56 56) u107 107),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2339,Z6640,Z2339,Z2339⟩,⟨Z3372,Z7226,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z328 79),Z4838,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1392,Z6087,Z1392,Z1392⟩,⟨(R u49 Z2546 49),Z6807,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3633,(R (R Z7360 u98 98) u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6219,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2849 127),Z6991,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3866,(R Z7565 u88 88),Z3866,Z3866⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5288 u20 20) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),(R Z6456 u98 98),(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨Z3185,(R Z7115 u10 10),Z3185,Z3185⟩,⟨(R Z4174 u112 112),(R Z7732 u118 118),(R Z4174 u112 112),(R Z4174 u112 112)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4712 u56 56) u112 112),Z141,Z141⟩,⟨(R Z1177 u88 88),(R Z5960 u10 10),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2380 106),Z6707,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3458,(R Z7249 u98 98),Z3458,Z3458⟩⟩,⟨⟨Z372,(R Z4900 u112 112),Z372,Z372⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z6118 u10 10),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2621 113),(R Z6837 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3690,Z7443,Z3690,Z3690⟩⟩,⟨⟨(R Z697 u10 10),Z5115,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6272,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2940 113),(R Z7042 u10 10),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3980,Z7604,Z3980,Z3980⟩⟩,⟨⟨(R Z914 u90 90),Z5438,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2027,Z6520,Z2027,Z2027⟩,⟨Z3226,(R (R Z7136 u10 10) u98 98),Z3226,Z3226⟩,⟨(R (R Z4238 u20 20) u112 112),(R (R Z7768 u98 98) u118 118),(R (R Z4238 u20 20) u112 112),(R (R Z4238 u20 20) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4464 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R (R Z5650 u56 56) u124 124),Z969,Z969⟩,⟨(R Z2107 u42 42),(R Z6560 u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3258 127),(R Z7188 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4753,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1286 u90 90),Z6016,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2478,(R Z6747 u10 10),Z2478,Z2478⟩,⟨Z3536,Z7287,Z3536,Z3536⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4936 u20 20) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1497,(R (R Z6162 u10 10) u118 118),Z1497,Z1497⟩,⟨(R Z2695 u124 124),(R Z6900 u10 10),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3762,(R (R Z7510 u88 88) u118 118),Z3762,Z3762⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5187 u56 56) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6356 u88 88),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u63 Z3024 63),(R Z7074 u10 10),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z4064 u76 76),Z7656,(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨Z35,(R Z4532 u107 107),Z35,Z35⟩,⟨Z1023,(R (R Z5747 u56 56) u112 112),Z1023,Z1023⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6599,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7209 u88 88),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4783 u20 20),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1362,(R Z6048 u88 88),Z1362,Z1362⟩,⟨(R u113 Z2532 113),Z6786,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3591,Z7331,Z3591,Z3591⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R (R Z5009 u56 56) u76 76),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u86 Z1540 86),Z6192,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z6958 u88 88),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3816,(R (R Z7530 u88 88) u98 98),Z3816,Z3816⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5245 u20 20) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),Z6416,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3140 63),(R (R Z7097 u10 10) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z4120 u76 76),Z7702,(R Z4120 u76 76),(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4648,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5866 u56 56) u124 124),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2344,Z6664,Z2344,Z2344⟩,⟨Z3380,Z7232,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z341 79),Z4851,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1397 26),(R Z6095 u118 118),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2550 49),Z6817,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3641,Z7394,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5056 u76 76) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1629,(R Z6226 u118 118),Z1629,Z1629⟩,⟨Z2891,(R (R Z6999 u98 98) u118 118),Z2891,Z2891⟩,⟨Z3875,Z7571,Z3875,Z3875⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5299 u20 20) u107 107) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),Z6468,(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨Z3196,(R Z7120 u10 10),Z3196,Z3196⟩,⟨(R Z4182 u124 124),(R Z7740 u98 98),(R Z4182 u124 124),(R Z4182 u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4720 u112 112),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1190,Z5968,Z1190,Z1190⟩,⟨Z2384,(R Z6713 u10 10),Z2384,Z2384⟩,⟨Z3465,(R (R Z7255 u98 98) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z378,(R (R Z4904 u20 20) u76 76),Z378,Z378⟩,⟨Z1447,(R Z6124 u10 10),Z1447,Z1447⟩,⟨(R u113 Z2633 113),(R (R Z6846 u98 98) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3701,(R (R Z7451 u98 98) u118 118),Z3701,Z3701⟩⟩,⟨⟨Z708,(R Z5132 u107 107),Z708,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6294 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2952 113),(R Z7046 u10 10),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z4004,Z7629,Z4004,Z4004⟩⟩,⟨⟨(R Z939 u20 20),(R Z5458 u107 107),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2039,Z6530,Z2039,Z2039⟩,⟨(R u63 Z3233 63),(R Z7151 u10 10),(R u63 Z3233 63),(R u63 Z3233 63)⟩,⟨(R (R Z4246 u20 20) u124 124),(R Z7830 u118 118),(R (R Z4246 u20 20) u124 124),(R (R Z4246 u20 20) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4482,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,(R Z5700 u124 124),Z1004,Z1004⟩,⟨(R u106 Z2119 106),(R (R Z6564 u98 98) u118 118),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3262 127),Z7195,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4763,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1292 26),(R Z6022 u118 118),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u49 Z2511 49),Z6752,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3550,Z7291,Z3550,Z3550⟩⟩,⟨⟨Z455,(R (R Z4964 u76 76) u124 124),Z455,Z455⟩,⟨(R u26 Z1506 26),(R Z6168 u10 10),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2706 49),(R Z6907 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3767,(R Z7515 u88 88),Z3767,Z3767⟩⟩,⟨⟨(R u79 Z743 79),(R Z5191 u56 56),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z6363 u88 88) u98 98),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z3062 127),(R (R Z7082 u10 10) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4078 u76 76),Z7672,(R Z4078 u76 76),(R Z4078 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4540 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1051 86),(R Z5751 u56 56),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2214 u44 44),Z6608,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3320,(R Z7214 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u86 Z287 86),(R Z4810 u56 56),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1370,Z6056,Z1370,Z1370⟩,⟨(R u113 Z2537 113),(R Z6795 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3613,(R Z7343 u98 98),Z3613,Z3613⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R (R Z5034 u76 76) u124 124),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R Z1549 u90 90),Z6199,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u63 Z2821 63),(R Z6972 u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3847,(R Z7538 u88 88),Z3847,Z3847⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5255 u20 20) u56 56),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1905 102),Z6438,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3154 127),(R Z7106 u10 10),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4142,Z7715,Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4684 u56 56) u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1141,(R (R Z5870 u56 56) u112 112),Z1141,Z1141⟩,⟨Z2351,Z6692,Z2351,Z2351⟩,⟨Z3432,Z7237,Z3432,Z3432⟩⟩,⟨⟨Z349,Z4858,Z349,Z349⟩,⟨Z1404,(R Z6102 u10 10),Z1404,Z1404⟩,⟨(R u113 Z2576 113),Z6825,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3649,(R Z7400 u88 88),Z3649,Z3649⟩⟩,⟨⟨Z679,(R Z5062 u20 20),Z679,Z679⟩,⟨Z1645,Z6232,Z1645,Z1645⟩,⟨(R (R Z2908 u88 88) u118 118),Z7033,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3880,Z7581,Z3880,Z3880⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5307 u20 20) u56 56) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2001,(R Z6486 u118 118),Z2001,Z2001⟩,⟨Z3209,(R Z7125 u10 10),Z3209,Z3209⟩,⟨(R Z4194 u20 20),(R (R Z7752 u98 98) u118 118),(R Z4194 u20 20),(R Z4194 u20 20)⟩⟩⟩,⟨⟨⟨Z179,(R Z4728 u56 56),Z179,Z179⟩,⟨(R (R (R Z1208 u20 20) u22 22) u56 56),Z5978,(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R (R Z1208 u20 20) u22 22) u56 56)⟩,⟨(R u102 Z2394 102),Z6719,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3491,Z7262,Z3491,Z3491⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4917 u76 76) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1471,(R (R Z6131 u10 10) u98 98),Z1471,Z1471⟩,⟨Z2645,(R Z6879 u118 118),Z2645,Z2645⟩,⟨Z3719,(R (R Z7491 u88 88) u98 98),Z3719,Z3719⟩⟩,⟨⟨Z716,(R Z5136 u124 124),Z716,Z716⟩,⟨(R (R Z1735 u36 36) u38 38),Z6304,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2958 113),(R Z7052 u10 10),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4028 u107 107),Z7636,(R Z4028 u107 107),(R Z4028 u107 107)⟩⟩,⟨⟨Z948,(R (R Z5496 u56 56) u107 107),Z948,Z948⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z6536 u98 98),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u63 Z3241 63),(R (R Z7161 u10 10) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩,⟨Z4328,(R Z7852 u118 118),Z4328,Z4328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4500 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1011,(R (R Z5705 u56 56) u124 124),Z1011,Z1011⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6571,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3267 63),Z7201,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z244,Z4767,Z244,Z244⟩,⟨(R u26 Z1299 26),Z6028,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u49 Z2524 49),Z6758,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3564,(R Z7308 u88 88),Z3564,Z3564⟩⟩,⟨⟨Z512,(R (R Z4988 u56 56) u76 76),Z512,Z512⟩,⟨(R u26 Z1513 26),(R Z6178 u88 88),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2738 113),Z6916,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3794,(R (R Z7520 u88 88) u118 118),Z3794,Z3794⟩⟩,⟨⟨(R u79 Z747 79),(R Z5214 u20 20),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1863 100),(R (R Z6394 u88 88) u118 118),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z3086,(R (R Z7086 u10 10) u88 88),Z3086,Z3086⟩,⟨(R (R Z4100 u76 76) u107 107),(R Z7685 u118 118),(R (R Z4100 u76 76) u107 107),(R (R Z4100 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4548 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1058 86),(R (R Z5853 u107 107) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2302,Z6620,Z2302,Z2302⟩,⟨Z3351,Z7220,Z3351,Z3351⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4834 u112 112),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1382,Z6068,Z1382,Z1382⟩,⟨(R u49 Z2542 49),(R Z6803 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3618,(R Z7353 u98 98),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5048 u56 56) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6206,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2840 127),(R Z6980 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3860,(R Z7561 u88 88),Z3860,Z3860⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5264 u20 20) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1952 102),Z6448,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z3165 127),(R Z7110 u10 10),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨Z4160,(R Z7728 u118 118),Z4160,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4698 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,Z5954,Z1168,Z1168⟩,⟨(R (R Z2369 u38 38) u42 42),Z6700,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3451,Z7245,Z3451,Z3451⟩⟩,⟨⟨Z364,(R Z4896 u124 124),Z364,Z364⟩,⟨Z1413,(R Z6112 u10 10),Z1413,Z1413⟩,⟨(R u49 Z2596 49),Z6831,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3666,(R Z7410 u88 88),Z3666,Z3666⟩⟩,⟨⟨(R Z693 u10 10),(R (R Z5070 u20 20) u56 56),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1655,Z6252,Z1655,Z1655⟩,⟨Z2912,(R Z7038 u10 10),Z2912,Z2912⟩,⟨Z3885,(R Z7593 u98 98),Z3885,Z3885⟩⟩,⟨⟨Z864,(R (R Z5311 u20 20) u56 56),Z864,Z864⟩,⟨Z2007,(R Z6494 u98 98),Z2007,Z2007⟩,⟨Z3219,(R (R Z7130 u10 10) u98 98),Z3219,Z3219⟩,⟨(R Z4222 u20 20),(R (R Z7764 u98 98) u118 118),(R Z4222 u20 20),(R Z4222 u20 20)⟩⟩⟩,⟨⟨⟨Z194,(R Z4738 u76 76),Z194,Z194⟩,⟨Z1261,Z5988,Z1261,Z1261⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6731 u10 10),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3500,Z7271,Z3500,Z3500⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4922 u20 20) u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1481,(R Z6140 u10 10),Z1481,Z1481⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6884 u10 10),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3742,(R Z7500 u88 88),Z3742,Z3742⟩⟩,⟨⟨Z722,(R Z5145 u56 56),Z722,Z722⟩,⟨(R Z1786 u36 36),Z6336,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u26 Z2972 26),(R (R Z7058 u10 10) u98 98),(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨(R Z4038 u56 56),Z7642,(R Z4038 u56 56),(R Z4038 u56 56)⟩⟩,⟨⟨Z952,(R Z5507 u56 56),Z952,Z952⟩,⟨Z2066,(R Z6543 u98 98),Z2066,Z2066⟩,⟨(R u127 Z3250 127),(R Z7171 u10 10),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4360 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4452,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z965,(R (R Z5640 u56 56) u107 107),Z965,Z965⟩,⟨Z2096,(R Z6556 u98 98),Z2096,Z2096⟩,⟨(R u127 Z3255 127),Z7179,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4749 u76 76) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1282 u90 90),Z5996,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2475 u44 44),(R (R Z6738 u10 10) u98 98),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3521,Z7277,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4933 u20 20) u76 76) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1494,(R Z6156 u10 10),Z1494,Z1494⟩,⟨(R u100 Z2685 100),(R (R Z6891 u10 10) u98 98),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3759,(R Z7505 u88 88),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5180 u56 56) u107 107),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1798 100),(R Z6350 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7070 u10 10),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,⟨(R Z4050 u76 76),(R (R Z7650 u98 98) u118 118),(R Z4050 u76 76),(R Z4050 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4510,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1019 u88 88),(R Z5743 u112 112),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6592,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3292 127),(R Z7206 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4780 u20 20) u112 112),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 (R Z1314 u10 10) 26),Z6036,(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨(R u113 Z2529 113),Z6781,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3578,(R (R Z7318 u88 88) u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5000 u76 76) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1530,Z6186,Z1530,Z1530⟩,⟨(R Z2750 u118 118),(R (R Z6949 u88 88) u98 98),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3810,(R (R Z7527 u88 88) u98 98),Z3810,Z3810⟩⟩,⟨⟨(R u79 Z753 79),(R Z5236 u20 20),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1892 u38 38),Z6408,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3126 63),(R (R Z7094 u10 10) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨(R (R Z4112 u56 56) u76 76),(R Z7694 u98 98),(R (R Z4112 u56 56) u76 76),(R (R Z4112 u56 56) u76 76)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4638 u56 56),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u86 Z1119 86),(R (R Z5863 u56 56) u112 112),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2341,Z6643,Z2341,Z2341⟩,⟨Z3373,(R Z7228 u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z334 79),(R Z4845 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1393,Z6088,Z1393,Z1393⟩,⟨(R u49 Z2547 49),(R Z6808 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3635,(R Z7361 u98 98),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5053 u76 76) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,Z6220,Z1606,Z1606⟩,⟨(R u127 Z2850 127),(R Z6992 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3868,(R (R Z7566 u88 88) u118 118),Z3868,Z3868⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5289 u20 20) u56 56),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z6458,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨Z3191,(R (R Z7116 u10 10) u118 118),Z3191,Z3191⟩,⟨(R Z4176 u112 112),(R Z7734 u98 98),(R Z4176 u112 112),(R Z4176 u112 112)⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4714 u112 112) u124 124),Z152,Z152⟩,⟨(R Z1179 u88 88),Z5962,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2381 106),Z6708,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3460,(R Z7250 u98 98),Z3460,Z3460⟩⟩,⟨⟨Z373,(R (R Z4901 u56 56) u124 124),Z373,Z373⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z6120 u10 10),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2622 113),Z6838,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3691,(R Z7444 u98 98),Z3691,Z3691⟩⟩,⟨⟨Z702,(R Z5124 u56 56),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6284,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2943 113),(R (R Z7043 u10 10) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨(R Z3982 u20 20),Z7608,(R Z3982 u20 20),(R Z3982 u20 20)⟩⟩,⟨⟨Z917,(R Z5440 u56 56),Z917,Z917⟩,⟨Z2028,Z6522,Z2028,Z2028⟩,⟨(R Z3227 u118 118),(R Z7138 u10 10),(R Z3227 u118 118),(R Z3227 u118 118)⟩,⟨(R (R Z4240 u20 20) u112 112),Z7793,(R (R Z4240 u20 20) u112 112),(R (R Z4240 u20 20) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4468,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z998,(R Z5651 u56 56),Z998,Z998⟩,⟨(R Z2108 u42 42),(R (R Z6561 u98 98) u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3259 127),Z7190,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4755,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1287,Z6018,Z1287,Z1287⟩,⟨(R Z2479 u44 44),Z6749,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3545,(R Z7288 u118 118),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z446 65),(R Z4953 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,(R (R Z6163 u10 10) u118 118),Z1499,Z1499⟩,⟨Z2700,(R Z6903 u88 88),Z2700,Z2700⟩,⟨Z3763,(R Z7511 u88 88),Z3763,Z3763⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5188 u112 112) u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1850 100),(R Z6358 u88 88),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u63 Z3025 63),(R Z7075 u10 10),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4072 u76 76),Z7659,(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4534,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1045 u22 22),(R (R Z5748 u112 112) u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2203,Z6600,Z2203,Z2203⟩,⟨Z3317,(R Z7211 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u86 Z281 86),Z4800,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1364,Z6050,Z1364,Z1364⟩,⟨(R u113 Z2534 113),Z6792,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3593,Z7332,Z3593,Z3593⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z5010 u76 76) u124 124),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u86 Z1541 86),(R Z6194 u98 98),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6959,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3817,(R Z7533 u88 88),Z3817,Z3817⟩⟩,⟨⟨Z758,(R Z5246 u20 20),Z758,Z758⟩,⟨(R u102 Z1899 102),Z6420,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z3151 127),(R Z7100 u10 10),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R Z4122 u20 20),(R Z7710 u118 118),(R Z4122 u20 20),(R Z4122 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4676 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R Z5867 u56 56),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2345,(R Z6667 u118 118),Z2345,Z2345⟩,⟨Z3393,Z7234,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z343 79),(R Z4855 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1398 26),(R Z6096 u118 118),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2551 49),Z6818,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3642,(R Z7397 u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z660 79),(R Z5058 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1630,(R Z6228 u118 118),Z1630,Z1630⟩,⟨Z2902,(R Z7000 u98 98),Z2902,Z2902⟩,⟨Z3876,Z7574,Z3876,Z3876⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5300 u20 20) u56 56) u107 107),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z6472,Z1977,Z1977⟩,⟨Z3197,(R Z7121 u10 10),Z3197,Z3197⟩,⟨(R Z4184 u124 124),(R Z7741 u98 98),(R Z4184 u124 124),(R Z4184 u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4722 u56 56) u124 124),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5970,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6715,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3467,(R Z7256 u98 98),Z3467,Z3467⟩⟩,⟨⟨Z383,(R Z4909 u76 76),Z383,Z383⟩,⟨Z1452,(R Z6126 u10 10),Z1452,Z1452⟩,⟨(R u113 Z2634 113),(R Z6847 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3703,Z7471,Z3703,Z3703⟩⟩,⟨⟨Z709,Z5133,Z709,Z709⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6298,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2953 113),(R Z7049 u10 10),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z4006,Z7631,Z4006,Z4006⟩⟩,⟨⟨(R Z940 u20 20),(R Z5461 u56 56),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),Z6532,(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨(R u63 Z3235 63),(R Z7155 u10 10),(R u63 Z3235 63),(R u63 Z3235 63)⟩,⟨(R (R Z4248 u20 20) u124 124),(R Z7832 u118 118),(R (R Z4248 u20 20) u124 124),(R (R Z4248 u20 20) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4484,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,Z5701,Z1005,Z1005⟩,⟨Z2128,(R Z6566 u98 98),Z2128,Z2128⟩,⟨(R u127 Z3263 127),Z7198,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4764 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1293 26),(R Z6023 u118 118),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u49 Z2514 49),Z6753,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3551,(R Z7292 u118 118),Z3551,Z3551⟩⟩,⟨⟨(R u106 Z492 106),(R Z4980 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u26 Z1507 26),Z6172,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2707 49),Z6910,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3773,(R Z7516 u88 88),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z744 79),(R Z5192 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1854 100),(R (R Z6364 u88 88) u98 98),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z7083 u10 10) u88 88),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,⟨(R Z4080 u76 76),Z7682,(R Z4080 u76 76),(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4542 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1052 86),(R (R Z5824 u107 107) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2295,Z6615,Z2295,Z2295⟩,⟨Z3324,Z7215,Z3324,Z3324⟩⟩,⟨⟨(R u102 Z288 102),Z4812,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1371,(R Z6062 u98 98),Z1371,Z1371⟩,⟨(R u113 Z2538 113),(R (R Z6796 u88 88) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3614,Z7344,Z3614,Z3614⟩⟩,⟨⟨Z618,(R (R (R Z5045 u76 76) u107 107) u124 124),Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6200,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2826 63),Z6975,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3854,(R (R Z7550 u88 88) u118 118),Z3854,Z3854⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5256 u20 20) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1906 102),(R Z6442 u118 118),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3162 127),(R Z7107 u10 10),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4144,(R Z7716 u118 118),Z4144,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4688 u107 107) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1153,(R (R Z5871 u112 112) u124 124),Z1153,Z1153⟩,⟨Z2352,(R Z6695 u118 118),Z2352,Z2352⟩,⟨Z3433,(R Z7238 u98 98),Z3433,Z3433⟩⟩,⟨⟨Z353,(R Z4880 u56 56),Z353,Z353⟩,⟨(R u26 Z1406 26),(R Z6104 u10 10),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z6827 u118 118),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3661,(R (R Z7401 u88 88) u98 98),Z3661,Z3661⟩⟩,⟨⟨Z686,(R (R Z5067 u20 20) u107 107),Z686,Z686⟩,⟨Z1651,Z6244,Z1651,Z1651⟩,⟨(R (R Z2909 u88 88) u118 118),Z7035,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3881,Z7584,Z3881,Z3881⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5308 u20 20) u112 112) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2002,(R Z6488 u118 118),Z2002,Z2002⟩,⟨Z3210,(R (R Z7126 u10 10) u118 118),Z3210,Z3210⟩,⟨(R Z4206 u20 20),(R Z7753 u98 98),(R Z4206 u20 20),(R Z4206 u20 20)⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4730 u124 124),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1235,Z5980,Z1235,Z1235⟩,⟨Z2401,Z6720,Z2401,Z2401⟩,⟨Z3495,(R Z7263 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4918 u56 56) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1478,(R (R Z6132 u10 10) u98 98),Z1478,Z1478⟩,⟨Z2647,Z6880,Z2647,Z2647⟩,⟨Z3722,(R Z7494 u88 88),Z3722,Z3722⟩⟩,⟨⟨Z719,Z5137,Z719,Z719⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6310 u98 98),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2961,(R (R Z7054 u10 10) u88 88),Z2961,Z2961⟩,⟨Z4032,Z7639,Z4032,Z4032⟩⟩,⟨⟨Z949,(R Z5500 u56 56),Z949,Z949⟩,⟨(R u102 Z2059 102),(R Z6538 u98 98),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z3247 63),(R Z7162 u10 10),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4348 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4502 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1012,(R Z5706 u56 56),Z1012,Z1012⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6572,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3268 63),(R Z7202 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z247,(R Z4769 u20 20),Z247,Z247⟩,⟨(R u26 Z1301 26),(R Z6030 u10 10),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u113 Z2525 113),Z6760,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3566,(R Z7309 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4989 u76 76) u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1516,(R Z6180 u88 88),Z1516,Z1516⟩,⟨(R u113 Z2739 113),Z6929,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3795,(R Z7521 u88 88),Z3795,Z3795⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5218 u20 20) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6398 u88 88),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z3094 u44 44),(R (R Z7088 u10 10) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨(R Z4104 u76 76),Z7686,(R Z4104 u76 76),(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4550,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1075,(R (R (R Z5857 u56 56) u107 107) u112 112),Z1075,Z1075⟩,⟨Z2319,Z6628,Z2319,Z2319⟩,⟨Z3352,Z7223,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z308 15),(R Z4835 u56 56),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1388,Z6071,Z1388,Z1388⟩,⟨(R u49 Z2543 49),(R (R Z6804 u88 88) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3619,(R Z7355 u98 98),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5049 u76 76) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6207,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2841 127),Z6981,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3861,(R (R Z7562 u88 88) u118 118),Z3861,Z3861⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5265 u20 20) u56 56),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1954 102),Z6450,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z3166 127),(R Z7111 u10 10),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R Z4166 u107 107),Z7729,(R Z4166 u107 107),(R Z4166 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4704 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,Z5955,Z1171,Z1171⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6702 u118 118),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3452,(R Z7246 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z365,Z4897,Z365,Z365⟩,⟨Z1425,(R (R Z6113 u10 10) u88 88),Z1425,Z1425⟩,⟨(R u49 Z2597 49),Z6832,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3680,Z7422,Z3680,Z3680⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z5071 u20 20) u124 124),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1656 u88 88),(R Z6256 u98 98),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2920 49),(R (R Z7039 u10 10) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3886,(R (R Z7595 u98 98) u118 118),Z3886,Z3886⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z5312 u20 20) u124 124),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2016,(R Z6496 u98 98),Z2016,Z2016⟩,⟨Z3222,(R (R Z7133 u10 10) u98 98),Z3222,Z3222⟩,⟨(R Z4224 u20 20),(R Z7765 u98 98),(R Z4224 u20 20),(R Z4224 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4739 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1273,(R Z5990 u98 98),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6734 u10 10) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3501,Z7272,Z3501,Z3501⟩⟩,⟨⟨Z406,(R (R Z4924 u20 20) u76 76),Z406,Z406⟩,⟨Z1482,(R Z6143 u10 10),Z1482,Z1482⟩,⟨(R (R (R Z2672 u20 20) u36 36) u56 56),(R Z6885 u10 10),(R (R (R Z2672 u20 20) u36 36) u56 56),(R (R (R Z2672 u20 20) u36 36) u56 56)⟩,⟨Z3745,(R Z7501 u88 88),Z3745,Z3745⟩⟩,⟨⟨Z723,(R Z5146 u124 124),Z723,Z723⟩,⟨(R Z1787 u36 36),Z6338,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u26 Z2978 26),(R (R Z7066 u10 10) u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨(R Z4040 u56 56),(R Z7643 u98 98),(R Z4040 u56 56),(R Z4040 u56 56)⟩⟩,⟨⟨Z953,(R Z5604 u112 112),Z953,Z953⟩,⟨(R u102 (R u100 Z2068 100) 102),(R Z6546 u98 98),(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u127 Z3251 127),(R (R Z7172 u10 10) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4364 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26684 ok26684)
