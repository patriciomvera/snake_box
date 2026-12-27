import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s25768 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131954482479200) (lf 90117) (lf 90117)) (node (lf 1035927981531652230) (lf 138550679928886) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295802005) (lf 1098986074036666436) (lf 14295802005) (lf 14295802005)) (node (lf 139105067180253) (lf 7748515307749944885286) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1206980094170578948) (lf 783709901133512728) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466517) (lf 1135020364117311566) (lf 1466517) (lf 1466517)) (node (lf 778319) (lf 7674593206973476683784) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 1044942872669356080) (lf 3375385) (lf 3375385))) (node (node (lf 10537345173) (lf 7084333436405832597532) (lf 10537345173) (lf 10537345173)) (node (lf 35738222010417) (lf 122605479002132) (lf 35738222010417) (lf 35738222010417)) (node (lf 1639378441399517284) (lf 9003001974662858768392) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293523) (lf 8560226100085774745656) (lf 3293523) (lf 3293523))) (node (node (lf 121506840682645) (lf 954868679756480552) (lf 121506840682645) (lf 121506840682645)) (node (lf 113813078204559) (lf 115461539381296) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675407238955417700) (lf 1098959680723877908) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 878301993096364056) (lf 9003074085033454960744) (lf 878301993096364056) (lf 878301993096364056)))) (node (node (node (lf 4630683653) (lf 837748699420753936) (lf 4630683653) (lf 4630683653)) (node (lf 12550791339) (lf 113262180548666) (lf 12550791339) (lf 12550791339)) (node (lf 9076798001593970114710) (lf 1004418179583852624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105591) (lf 1044928579018031146) (lf 2105591) (lf 2105591))) (node (node (lf 13892706443) (lf 7084369463003828371480) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 105012487749640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990891) (lf 909801896485978120) (lf 1990891) (lf 1990891)) (node (lf 3260715) (lf 1062964968028782640) (lf 3260715) (lf 3260715))) (node (node (lf 12282159239) (lf 105563585773596) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 1004423673115541524) (lf 680003) (lf 680003)) (node (lf 16175194319) (lf 882782497342357516) (lf 16175194319) (lf 16175194319)) (node (lf 3514795) (lf 990900775847247932) (lf 3514795) (lf 3514795))) (node (node (lf 1319055) (lf 1080980466318344232) (lf 1319055) (lf 1319055)) (node (lf 62128917192721) (lf 1004418177570586674) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 7305793440084505690132) (lf 7986667575) (lf 7986667575)) (lf 107214061027368))) (node (node (node (lf 13745036271623) (lf 7822239221555506102288) (lf 13745036271623) (lf 13745036271623)) (node (lf 96218744414351) (lf 138551351017536) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410684874907) (lf 1099008064269221996) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067553) (lf 9003056036550084984874) (lf 8658067553) (lf 8658067553))) (node (node (lf 114909770817673) (lf 864774697781821464) (lf 114909770817673) (lf 114909770817673)) (node (lf 1581241) (lf 1099000913752653832) (lf 1581241) (lf 1581241)) (node (lf 15638257831) (lf 7305739390291907379208) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 7453367409167124955186) (lf 3391803) (lf 3391803))) (node (node (lf 12416393365) (lf 954848889352650780) (lf 12416393365) (lf 12416393365)) (node (lf 963883583311200390) (lf 1062972118746890278) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 111225898279995991998988336) (lf 8560172032700990390284) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3457393) (lf 9002902928456405270596) (lf 3457393) (lf 3457393))) (node (node (lf 4362346525) (lf 9297996778346138517550) (lf 4362346525) (lf 4362346525)) (node (lf 133604958691475) (lf 945860937456959544) (lf 133604958691475) (lf 133604958691475)) (node (lf 2105589) (lf 8560226080294565445652) (lf 2105589) (lf 2105589)) (lf 927848737299611694))) (node (node (node (lf 2885804043) (lf 9664462864) (lf 2885804043) (lf 2885804043)) (node (lf 62126769446929) (lf 13825212494) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332555767837) (lf 6567707497755597504520) (lf 53332555767837) (lf 53332555767837)) (node (lf 3293443) (lf 1044936275599491120) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 981868288093667352) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998013082) (lf 1004410478438940684) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7181262891) (lf 8117450172732132589576) (lf 7181262891) (lf 7181262891)) (node (lf 3260741) (lf 891813885987225656) (lf 3260741) (lf 3260741))) (node (node (lf 14698373275) (lf 1135002771930857512) (lf 14698373275) (lf 14698373275)) (node (lf 1663051) (lf 1062954526829281322) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 7453250299084138692628) (lf 1990771) (lf 1990771)) (node (lf 3506557) (lf 9003074065242245660740) (lf 3506557) (lf 3506557))) (node (node (lf 352291) (lf 9298239972726016966702) (lf 352291) (lf 352291)) (node (lf 51132995510293) (lf 129755190755388) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 990883183661023270) (lf 16846315739) (lf 16846315739)) (lf 14631329882)))) (node (node (node (node (lf 1138823) (lf 684626310882066448) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 963870382258569270) (lf 31338833174537) (lf 31338833174537)) (node (lf 134705007206549) (lf 1004418178912763974) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445872513900345131228) (lf 9002893904764476096550) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537246859) (lf 927825091356852248) (lf 10537246859) (lf 10537246859)) (node (lf 2007225) (lf 1135024762163822678) (lf 2007225) (lf 2007225)) (node (lf 12986944728738600452128) (lf 765686706665242632) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391773) (lf 945864778902454320) (lf 3391773) (lf 3391773))) (node (node (lf 954848893111279762) (lf 8855220867485170778140) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 96716463925156082222497824) (lf 1004403881905946644) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16980484331) (lf 666609713886167052) (lf 16980484331) (lf 16980484331)) (node (lf 3424599) (lf 8707854095871248138296) (lf 3424599) (lf 3424599))) (node (node (lf 8117288054694580748428) (lf 1135012667535654952) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8781650092566125265038) (lf 127556167467056) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1675407238955302996) (lf 7674647256766074994708) (lf 1675407238955302996) (lf 1675407238955302996)) (lf 927848735823216664))) (node (node (node (lf 4765048839) (lf 79171279978512) (lf 4765048839) (lf 4765048839)) (node (lf 1053944579064422538) (lf 138550948364346) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14363033752) (lf 990907379560972370) (lf 14363033752) (lf 14363033752)) (node (lf 2056439) (lf 882798990016872490) (lf 2056439) (lf 2056439))) (node (node (lf 7600842263877932630150) (lf 8855256894083166552088) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 891817738707189768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315726437) (lf 1044909887320358920) (lf 7315726437) (lf 7315726437)) (node (lf 3440943) (lf 1098999263142838320) (lf 3440943) (lf 3440943))) (node (node (lf 1253401) (lf 864776896805077020) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 1099000914557960212) (lf 1728707) (lf 1728707)) (node (lf 16040911055) (lf 1062926485121531916) (lf 16040911055) (lf 16040911055)) (node (lf 3260771) (lf 1044949469739221052) (lf 3260771) (lf 3260771))) (node (node (lf 1269903) (lf 138546787385384) (lf 1269903) (lf 1269903)) (node (lf 131955422773392) (lf 1044957721042681906) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023607) (lf 8117450179329202356244) (lf 2023607) (lf 2023607)) (lf 105557613084712))) (node (node (node (lf 1677860873) (lf 9297996761853464100880) (lf 1677860873) (lf 1677860873)) (node (lf 1071961176664260750) (lf 954868680561950784) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191345281055680184474) (lf 6567671468958578475016) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657838145) (lf 936846584397054000) (lf 8657838145) (lf 8657838145))) (node (node (lf 936836693155233928) (lf 116558433779736) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 33539064487979) (lf 1004393985764278284) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577781927) (lf 882780298319200264) (lf 16577781927) (lf 16577781927)) (node (lf 3244349) (lf 8707746006181656166450) (lf 3244349) (lf 3244349))) (node (node (lf 1269787) (lf 9298140883638609985564) (lf 1269787) (lf 1269787)) (node (lf 5436399685) (lf 122606955397162) (lf 5436399685) (lf 5436399685)) (node (lf 132507192107217) (lf 8560280119092047478796) (lf 132507192107217) (lf 132507192107217)) (node (lf 3178869) (lf 8560226106682844512324) (lf 3178869) (lf 3178869))) (node (node (lf 6509830169) (lf 7896071250339426730030) (lf 6509830169) (lf 6509830169)) (node (lf 8043744303020015894674) (lf 1098983324787834936) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248886969) (lf 8560235087493820203028) (lf 17248886969) (lf 17248886969)) (lf 927848737836482614))) (node (node (node (lf 11476770955) (lf 8855391997673941401616) (lf 11476770955) (lf 11476770955)) (node (lf 11289920813158002606098) (lf 131955623329876) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733455517) (lf 7453151213295266594824) (lf 121510733455517) (lf 121510733455517)) (node (lf 3244301) (lf 108856349261872) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 9298239960631389061144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311901) (lf 1004418175020449804) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906726059) (lf 7674737322161552801800) (lf 15906726059) (lf 15906726059)) (node (lf 3424585) (lf 1062950674377441336) (lf 3424585) (lf 3424585))) (node (node (lf 33537050976269) (lf 954863182198259752) (lf 33537050976269) (lf 33537050976269)) (node (lf 981897982089117834) (lf 105015306240048) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577896691) (lf 8560054943508725055508) (lf 16577896691) (lf 16577896691)) (node (lf 3539327) (lf 8707908146763358076998) (lf 3539327) (lf 3539327))) (node (node (lf 30239724199943) (lf 8855274924974350483510) (lf 30239724199943) (lf 30239724199943)) (node (lf 14832804051) (lf 891820491177246788) (lf 14832804051) (lf 14832804051)) (node (lf 16846119099) (lf 828753594928267302) (lf 16846119099) (lf 16846119099)) (lf 954876383787122766)))) (node (node (node (node (lf 1597579) (lf 684626314640162832) (lf 1597579) (lf 1597579)) (node (lf 57728186064937) (lf 105565599039546) (lf 57728186064937) (lf 57728186064937)) (node (lf 12618104422856248672326) (lf 1044957722384859206) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1139548161054703836) (lf 9002956955159259398182) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3154255887) (lf 1080947480969150488) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 1135039055815114848) (lf 1499191) (lf 1499191)) (node (lf 876645) (lf 8560054936911655288840) (lf 876645) (lf 876645)) (node (lf 3440927) (lf 1044946171204288560) (lf 3440927) (lf 3440927))) (node (node (lf 3691175955) (lf 819740900531290140) (lf 3691175955) (lf 3691175955)) (node (lf 106115624272032) (lf 1004410478975811604) (lf 106115624272032) (lf 106115624272032)) (node (lf 7584211051) (lf 8559955859918876213260) (lf 7584211051) (lf 7584211051)) (node (lf 3440987) (lf 909834881834975292) (lf 3440987) (lf 3440987))) (node (node (lf 990879889489035404) (lf 14630469672) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7583965263) (lf 134155384815664) (lf 7583965263) (lf 7583965263)) (node (lf 139104664576213) (lf 9002812830075578630164) (lf 139104664576213) (lf 139104664576213)) (lf 107212853018652))) (node (node (node (lf 13355786375) (lf 95667175669776) (lf 13355786375) (lf 13355786375)) (node (lf 1941645) (lf 1135009369001033786) (lf 1941645) (lf 1941645)) (node (lf 104576584825608357357895706) (lf 1099000918718709842) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023663) (lf 7748515309948968140842) (lf 2023663) (lf 2023663))) (node (node (lf 82209907429036952849072140) (lf 8043618169236979400728) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772715033) (lf 1004418174752014344) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315693637) (lf 7231925392399170682888) (lf 7315693637) (lf 7315693637)) (node (lf 3227955) (lf 9002839868166017318962) (lf 3227955) (lf 3227955))) (node (node (lf 10330428900450345598984) (lf 116558702215196) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1614018) (lf 860288695038050342) (lf 1614018) (lf 1614018)) (node (lf 70926084186217) (lf 828739301277106188) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260777) (lf 1044956066809086012) (lf 3260777) (lf 3260777))) (node (node (lf 1564823) (lf 100067235512366) (lf 1564823) (lf 1564823)) (node (lf 50033618231379) (lf 1099000916571226162) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 7748524305053594992660) (lf 16577781943) (lf 16577781943)) (lf 116561319460904))) (node (node (node (lf 83572548509830) (lf 7896071233846752313360) (lf 83572548509830) (lf 83572548509830)) (node (lf 26941189333009) (lf 8855401031261475225664) (lf 26941189333009) (lf 26941189333009)) (node (lf 1810525) (lf 7453115184498247565320) (lf 1810525) (lf 1810525)) (node (lf 2105585) (lf 1098976173398310960) (lf 2105585) (lf 2105585))) (node (node (lf 3422724115) (lf 131951596797976) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 122604942131212) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258153) (lf 990866690986704904) (lf 7047258153) (lf 7047258153)) (node (lf 3408193) (lf 8560226096787239862322) (lf 3408193) (lf 3408193))) (node (node (lf 10537361555) (lf 819750793317302312) (lf 10537361555) (lf 10537361555)) (node (lf 5436399625) (lf 882810541734133802) (lf 5436399625) (lf 5436399625)) (node (lf 141303419347153) (lf 6567788569145960087572) (lf 141303419347153) (lf 141303419347153)) (node (lf 3342709) (lf 8560235113882099269700) (lf 3342709) (lf 3342709))) (node (node (lf 10805813401) (lf 116559910174766) (lf 10805813401) (lf 10805813401)) (node (lf 1744981) (lf 108864469516348) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 8707908119275567382548) (lf 2056315) (lf 2056315)) (lf 954870335869190202))) (node (node (node (lf 11476885643) (lf 702645107438092312) (lf 11476885643) (lf 11476885643)) (node (lf 16308953267) (lf 131955757547606) (lf 16308953267) (lf 16308953267)) (node (lf 121510666338460) (lf 8559955857719852957704) (lf 121510666338460) (lf 121510666338460)) (node (lf 3457297) (lf 127550328635440) (lf 3457297) (lf 3457297))) (node (node (lf 83418980732527781374738436) (lf 864776894657396764) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516155) (lf 1062972117002059788) (lf 516155) (lf 516155)) (node (lf 16846250155) (lf 9002902895471056437256) (lf 16846250155) (lf 16846250155)) (node (lf 3293515) (lf 7748515317645549535288) (lf 3293515) (lf 3293515))) (node (node (lf 85837127663781805736280084) (lf 1135007169977434152) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1695823) (lf 14965768240) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 81367887380500) (lf 16577880275) (lf 16577880275)) (node (lf 878301992559493136) (lf 8117513262709334491216) (lf 878301992559493136) (lf 878301992559493136))) (node (node (lf 100617059360903) (lf 7822284278442500816950) (lf 100617059360903) (lf 100617059360903)) (node (lf 134705007206611) (lf 1004417079266902084) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329366077) (lf 8117396146029278461990) (lf 68727329366077) (lf 68727329366077)) (lf 963886881576763476)))) (node (node (node (node (lf 1409359877) (lf 85771570872336) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 8043645209526441345082) (lf 1400875) (lf 1400875)) (node (lf 16577650899) (lf 1004423676739420234) (lf 16577650899) (lf 16577650899)) (node (lf 1007727) (lf 93462515286058) (lf 1007727) (lf 1007727))) (node (node (lf 9731956871) (lf 783709904489005080) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 1004393985495842824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106994141370981130044981282) (lf 828737101985349640) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424553) (lf 1044949469739221040) (lf 3424553) (lf 3424553))) (node (node (lf 12282175639) (lf 102265050841116) (lf 12282175639) (lf 12282175639)) (node (lf 1153027620231119008) (lf 1004417076045676564) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449927727) (lf 8560036924712169029644) (lf 7449927727) (lf 7449927727)) (node (lf 3408225) (lf 1044942872669356092) (lf 3408225) (lf 3408225))) (node (node (lf 188431) (lf 954876376337989672) (lf 188431) (lf 188431)) (node (lf 62127843434513) (lf 882810542271004722) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007253) (lf 882786895388966932) (lf 2007253) (lf 2007253)) (lf 981891931620196380))) (node (node (node (lf 13355901063) (lf 9297942718657935556624) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 117660629778496) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003542139083) (lf 1098999268176199772) (lf 138003542139083) (lf 138003542139083)) (node (lf 1958079) (lf 9002893906963499352106) (lf 1958079) (lf 1958079))) (node (node (lf 114908697059465) (lf 7600923333064909127704) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515703) (lf 1062972116733624328) (lf 1515703) (lf 1515703)) (node (lf 7047274535) (lf 8707664918298619166728) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 1044932977064640562) (lf 3359031) (lf 3359031))) (node (node (lf 10268893321) (lf 131951865233436) (lf 10268893321) (lf 10268893321)) (node (lf 127008023109831) (lf 1004411579695415334) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454063665) (lf 7305793435686459179020) (lf 62129454063665) (lf 62129454063665)) (node (lf 3260781) (lf 7748524331441874059332) (lf 3260781) (lf 3260781))) (node (node (lf 8191210140627507527822) (lf 7822257252446690033710) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410953392339) (lf 1004411580903374904) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023657) (lf 8560199058696801173524) (lf 2023657) (lf 2023657)) (lf 131954482479144))) (node (node (node (lf 10201727113) (lf 113259361976336) (lf 10201727113) (lf 10201727113)) (node (lf 62125695688721) (lf 1135012667535917120) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725718605909) (lf 8707493781512778776584) (lf 68725718605909) (lf 68725718605909)) (node (lf 3195139) (lf 909828284765110320) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 954846690329395224) (lf 10403094675) (lf 10403094675)) (node (lf 138001260044443) (lf 122604942229516) (lf 138001260044443) (lf 138001260044443)) (node (lf 16108036326) (lf 7305793433487435923464) (lf 16108036326) (lf 16108036326)) (node (lf 3522881) (lf 8707908135768241799218) (lf 3522881) (lf 3522881))) (node (node (lf 12550627475) (lf 954858784151683112) (lf 12550627475) (lf 12550627475)) (node (lf 7046995977) (lf 1004418177033715754) (lf 7046995977) (lf 7046995977)) (node (lf 1085498367919587536) (lf 765693303735009300) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3219847) (lf 8707854102468317904964) (lf 3219847) (lf 3219847))) (node (node (lf 12953329817) (lf 8855392014166615818286) (lf 12953329817) (lf 12953329817)) (node (lf 64327135158341) (lf 120959097602108) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 828753594659766310) (lf 16980599027) (lf 16980599027)) (lf 1080971125838446656))) (node (node (node (lf 1155085) (lf 8043483061248158040088) (lf 1155085) (lf 1155085)) (node (lf 133602945163411) (lf 138553095848026) (lf 133602945163411) (lf 133602945163411)) (node (lf 138553297895580) (lf 6789149491433807593480) (lf 138553297895580) (lf 138553297895580)) (node (lf 3227925) (lf 909834881834975280) (lf 3227925) (lf 3227925))) (node (node (lf 86321931657363) (lf 85768349745180) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564859) (lf 1004393986301149204) (lf 1564859) (lf 1564859)) (node (lf 68727060930661) (lf 9002947931467330224136) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457359) (lf 7674737348549831868472) (lf 3457359) (lf 3457359))) (node (node (lf 86322065875085) (lf 1080966172666970152) (lf 86322065875085) (lf 86322065875085)) (node (lf 131405666967755) (lf 122608834625584) (lf 131405666967755) (lf 131405666967755)) (node (lf 16309182643) (lf 945837291111579668) (lf 16309182643) (lf 16309182643)) (node (lf 107212048171024) (lf 8560280157574954451026) (lf 107212048171024) (lf 107212048171024))) (node (node (lf 100067236438150) (lf 9298023804341949300790) (lf 100067236438150) (lf 100067236438150)) (node (lf 14832804037) (lf 1044942878508122180) (lf 14832804037) (lf 14832804037)) (node (lf 114852675792889672658288700) (lf 936839987327369254) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1080981571400237142))))) (node (node (node (node (node (lf 155653) (lf 138551552344160) (lf 155653) (lf 155653)) (node (lf 31339370061863) (lf 7822347328837284118582) (lf 31339370061863) (lf 31339370061863)) (node (lf 16443416725) (lf 1099000917779185732) (lf 16443416725) (lf 16443416725)) (node (lf 141304224719069) (lf 8117450189224807006246) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1206980094371930116) (lf 837753097467265048) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 2007219) (lf 1080980466318442580) (lf 2007219) (lf 2007219)) (node (lf 1827035) (lf 8117315064743311228936) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 1062957271447273520) (lf 3424537) (lf 3424537))) (node (node (lf 117108525703317) (lf 95667980976156) (lf 117108525703317) (lf 117108525703317)) (node (lf 35738222010401) (lf 860285395295158292) (lf 35738222010401) (lf 35738222010401)) (node (lf 1639378441600868452) (lf 8707908112678497615880) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3342675) (lf 8560235107285029503032) (lf 3342675) (lf 3342675))) (node (node (lf 121506840682637) (lf 963875879145439272) (lf 121506840682637) (lf 121506840682637)) (node (lf 8781650092566125297862) (lf 122609640030256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1675407238955417684) (lf 7231925398996240449556) (lf 1675407238955417684) (lf 1675407238955417684)) (lf 10200834072))) (node (node (node (lf 1105927) (lf 864770297587630096) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 116560715481146) (lf 11745452171) (lf 11745452171)) (node (lf 1761493) (lf 1004423677142073424) (lf 1761493) (lf 1761493)) (node (lf 2105583) (lf 1098971775351783466) (lf 2105583) (lf 2105583))) (node (node (lf 11745222791) (lf 100065759117336) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 122604673794056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925315) (lf 936823494652854280) (lf 1925315) (lf 1925315)) (node (lf 3309867) (lf 1098993765584617520) (lf 3309867) (lf 3309867))) (node (node (lf 14429642887) (lf 7600923335263932383260) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 1044957719029415956) (lf 1614019) (lf 1614019)) (node (lf 16175194287) (lf 936825693676109836) (lf 16175194287) (lf 16175194287)) (node (lf 3539297) (lf 1044943972181000252) (lf 3539297) (lf 3539297))) (node (node (lf 1564833) (lf 1135023662652096552) (lf 1564833) (lf 1564833)) (node (lf 132505178595473) (lf 990896933328093234) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023667) (lf 7453367392674450538516) (lf 2023667) (lf 2023667)) (lf 107214597963816))) (node (node (node (lf 1140924423) (lf 7084387473004291375120) (lf 1140924423) (lf 1140924423)) (node (lf 131403384971431) (lf 927847082797678656) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407855771) (lf 1099008066416705644) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067521) (lf 828760191729549360) (lf 8658067521) (lf 8658067521))) (node (node (lf 720655664502898824) (lf 8855301930079440338968) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515673) (lf 860268902083624972) (lf 1515673) (lf 1515673)) (node (lf 16040911047) (lf 7674674271766769500168) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 7674728338052042227762) (lf 3506491) (lf 3506491))) (node (node (lf 10805780617) (lf 8855392004271011168284) (lf 10805780617) (lf 10805780617)) (node (lf 1035941177349128326) (lf 1098983323579875366) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 111225898279995991730552880) (lf 8707745985290935238668) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3482023) (lf 8560199085085080240196) (lf 3482023) (lf 3482023))) (node (node (lf 6509830173) (lf 105564793733166) (lf 6509830173) (lf 6509830173)) (node (lf 133605361377491) (lf 990896933730746424) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007273) (lf 8707800032884510294036) (lf 2007273) (lf 2007273)) (lf 963877534318641198))) (node (node (node (lf 5033517067) (lf 131951059927056) (lf 5033517067) (lf 5033517067)) (node (lf 11216124835161333678120) (lf 131955220676686) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 68725987057693) (lf 666607515668217864) (lf 68725987057693) (lf 68725987057693)) (node (lf 3318163) (lf 1062950674377408560) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 9298140881439586730008) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026781) (lf 1004411577950584844) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040960235) (lf 8560172030501967134728) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 936849882932019256) (lf 3293509) (lf 3293509))) (node (node (lf 8043618171440365453450) (lf 837769590141796392) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328513094792527882) (lf 1062972119015325738) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679251) (lf 7674611227969055965204) (lf 7852679251) (lf 7852679251)) (node (lf 3539325) (lf 8560226107782356140102) (lf 3539325) (lf 3539325))) (node (node (lf 417827) (lf 7084387493895012302902) (lf 417827) (lf 417827)) (node (lf 64327672045589) (lf 129757338239036) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315707) (lf 1044926379994775590) (lf 16846315707) (lf 16846315707)) (lf 1597536)))) (node (node (node (node (lf 1204359) (lf 6420151563962208682000) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 1080963973644025910) (lf 57728185999399) (lf 57728185999399)) (node (lf 134704470204565) (lf 990900782491205702) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153060609606975724) (lf 8560181054193896308774) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10537279629) (lf 954846689523728408) (lf 10537279629) (lf 10537279629)) (node (lf 16443187349) (lf 1080983764853325914) (lf 16443187349) (lf 16443187349)) (node (lf 12987084341976450695200) (lf 6567806576947399835656) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490077) (lf 990900775847247920) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 9297942725255005323292) (lf 1237015) (lf 1237015)) (node (lf 96718788228421268288241696) (lf 105013293056020) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16980517101) (lf 6567707499954620760076) (lf 16980517101) (lf 16980517101)) (node (lf 3473751) (lf 9003002001051137835064) (lf 3473751) (lf 3473751))) (node (node (lf 990879889489084564) (lf 13825065000) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8781650092016033906830) (lf 129755190755376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549875) (lf 7748434233061047418900) (lf 16980549875) (lf 16980549875)) (lf 963877532842246168))) (node (node (node (lf 9597689991) (lf 1080943082922639376) (lf 9597689991) (lf 9597689991)) (node (lf 1400973) (lf 927843784262795322) (lf 1400973) (lf 1400973)) (node (lf 1794139) (lf 1004423677276291154) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 990885382684377130) (lf 2056431) (lf 2056431))) (node (node (lf 1187857) (lf 9297978751853001097240) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 1004411577682149384) (lf 1515577) (lf 1515577)) (node (lf 7852597349) (lf 1062924286098276360) (lf 7852597349) (lf 7852597349)) (node (lf 3211569) (lf 1062977062656868400) (lf 3211569) (lf 3211569))) (node (node (lf 13745439023113) (lf 8855301932278463594524) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 860280998456541222) (lf 1613893) (lf 1613893)) (node (lf 16040911023) (lf 7231925394598193938444) (lf 16040911023) (lf 16040911023)) (node (lf 3309923) (lf 1062963868517138492) (lf 3309923) (lf 3309923))) (node (node (lf 1564827) (lf 1135039055815114792) (lf 1564827) (lf 1564827)) (node (lf 131955422773392) (lf 1062954527366152242) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880279) (lf 8560172037099036901396) (lf 16577880279) (lf 16577880279)) (lf 107215269134376))) (node (node (node (lf 2751602697) (lf 105562780467216) (lf 2751602697) (lf 2751602697)) (node (lf 1071961176664227982) (lf 8855392024062220468288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029675162) (lf 6789032397843495747592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105597) (lf 990889780730806320) (lf 2105597) (lf 2105597))) (node (node (lf 936836693155217544) (lf 117657945423896) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 67624059232307) (lf 860280996711710732) (lf 67624059232307) (lf 67624059232307)) (node (lf 15503777959) (lf 891787497708158984) (lf 15503777959) (lf 15503777959)) (node (lf 3277117) (lf 9002893911361545863218) (lf 3277117) (lf 3277117))) (node (node (lf 3959660571) (lf 1080949679992864796) (lf 3959660571) (lf 3959660571)) (node (lf 7047012421) (lf 860285396771553322) (lf 7047012421) (lf 7047012421)) (node (lf 132507192074449) (lf 8707908114877520871436) (lf 132507192074449) (lf 132507192074449)) (node (lf 3228021) (lf 8707800059272789360708) (lf 3228021) (lf 3228021))) (node (node (lf 4362346513) (lf 864786792409727022) (lf 4362346513) (lf 4362346513)) (node (lf 8929188018558074372242) (lf 1099000916973879352) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2105529) (lf 9002956945263654748180) (lf 2105529) (lf 2105529)) (lf 954870335600754742))) (node (node (node (lf 13624254603) (lf 9298113855443775946768) (lf 13624254603) (lf 13624254603)) (node (lf 11289920815357025861650) (lf 138552693194836) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 139103053766813) (lf 7674512142180183867400) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260685) (lf 114354578489392) (lf 3260685) (lf 3260685))) (node (node (lf 1220629) (lf 783712100156768284) (lf 1220629) (lf 1220629)) (node (lf 1423205656265465914) (lf 1004423672578670604) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16040943819) (lf 7748524298456525225992) (lf 16040943819) (lf 16040943819)) (node (lf 3457353) (lf 1098979471933276216) (lf 3457353) (lf 3457353))) (node (node (lf 51129237020685) (lf 963870381587218472) (lf 51129237020685) (lf 51129237020685)) (node (lf 1053955576127045770) (lf 122607492284464) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846332147) (lf 9002776801278559600660) (lf 16846332147) (lf 16846332147)) (node (lf 878285499884830736) (lf 9003056051943247773766) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 56628540203047) (lf 9297996782744185028662) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295916741) (lf 1004411581708681284) (lf 14295916741) (lf 14295916741)) (node (lf 9298289549712696230074) (lf 7231952430489609371686) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 963883583041880142)))) (node (node (node (node (lf 1597587) (lf 702640709391581200) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 7600923351756606799930) (lf 57727649128457) (lf 57727649128457)) (node (lf 12618104422856248672278) (lf 1062972120894373958) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609204256988) (lf 8560280133385698639910) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 5301739535) (lf 1134990677302902808) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 1004379691844468744) (lf 31339772796967) (lf 31339772796967)) (node (lf 942181) (lf 8707628889501600137224) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 1098989367538040880) (lf 3211559) (lf 3211559))) (node (node (lf 5838921751) (lf 8855256896282189807644) (lf 5838921751) (lf 5838921751)) (node (lf 140750441922744) (lf 891817739512496148) (lf 140750441922744) (lf 140750441922744)) (node (lf 7584211047) (lf 9002677717688710758412) (lf 7584211047) (lf 7584211047)) (node (lf 3490139) (lf 936856480001851452) (lf 3490139) (lf 3490139))) (node (node (lf 270363) (lf 786472) (lf 270363) (lf 270363)) (node (lf 5436465169) (lf 860288695843356722) (lf 5436465169) (lf 5436465169)) (node (lf 16980549875) (lf 7231952420594004721684) (lf 16980549875) (lf 16980549875)) (lf 13087506460))) (node (node (node (lf 11208351879) (lf 7822203192758487072784) (lf 11208351879) (lf 11208351879)) (node (lf 15839084684) (lf 9298239979323086733370) (lf 15839084684) (lf 15839084684)) (node (lf 121510733439179) (lf 1044956072647655516) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023647) (lf 8117450191423830261802) (lf 2023647) (lf 2023647))) (node (node (lf 82209907429036952849072136) (lf 8855274908481676066840) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 35737953443865) (lf 1004423672310235144) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852564549) (lf 7674647250169005228040) (lf 7852564549) (lf 7852564549)) (node (lf 3277107) (lf 882803388063383602) (lf 3277107) (lf 3277107))) (node (node (lf 10330428900450345582600) (lf 117658213859356) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 14228693186) (lf 1004403883113906214) (lf 14228693186) (lf 14228693186)) (node (lf 62129722695761) (lf 8560117989505461846028) (lf 62129722695761) (lf 62129722695761)) (node (lf 3178861) (lf 1062977062656868412) (lf 3178861) (lf 3178861))) (node (node (lf 1826967) (lf 8855256906177794457646) (lf 1826967) (lf 1826967)) (node (lf 50033618214931) (lf 105015708975160) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577650871) (lf 8117459186528457113620) (lf 16577650871) (lf 16577650871)) (lf 117660831105064))) (node (node (node (lf 83572548509830) (lf 864770299735310352) (lf 83572548509830) (lf 83572548509830)) (node (lf 62125695688745) (lf 9298122889031309770816) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332555817045) (lf 7748263089678137262088) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105537) (lf 101159096746032) (lf 2105537) (lf 2105537))) (node (node (lf 5570207763) (lf 138548666662936) (lf 5570207763) (lf 5570207763)) (node (lf 102816351084699) (lf 1004400582834143244) (lf 102816351084699) (lf 102816351084699)) (node (lf 7584161833) (lf 1044909887320457224) (lf 7584161833) (lf 7584161833)) (node (lf 3440961) (lf 9002956961756329164850) (lf 3440961) (lf 3440961))) (node (node (lf 10537361547) (lf 837765192095219752) (lf 10537361547) (lf 10537361547)) (node (lf 7047012361) (lf 1004410480452206634) (lf 7047012361) (lf 7047012361)) (node (lf 141303419314385) (lf 7231871355800711905300) (lf 141303419314385) (lf 141303419314385)) (node (lf 3252619) (lf 8707809066472044118084) (lf 3252619) (lf 3252619))) (node (node (lf 10805813393) (lf 11677728814) (lf 10805813393) (lf 10805813393)) (node (lf 51132995625029) (lf 122608834625596) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 9003056024455457079316) (lf 8389615707) (lf 8389615707)) (lf 1080971125435793466))) (node (node (node (lf 13624369291) (lf 6862891440528599253016) (lf 13624369291) (lf 13624369291)) (node (lf 12550824083) (lf 138552827412566) (lf 12550824083) (lf 12550824083)) (node (lf 1135028616763703452) (lf 8707529810309797806088) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3490065) (lf 129749620326448) (lf 3490065) (lf 3490065))) (node (node (lf 10182981044251920580612) (lf 10469310492) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 516151) (lf 1098983321835044876) (lf 516151) (lf 516151)) (node (lf 15772246187) (lf 9002920909869565952008) (lf 15772246187) (lf 15772246187)) (node (lf 3342667) (lf 8117450199120411656248) (lf 3342667) (lf 3342667))) (node (node (lf 85837127663781805736280076) (lf 864793387331960872) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535523139655) (lf 107764957872176) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 882786895388868628) (lf 16577880243) (lf 16577880243)) (node (lf 13087408144) (lf 8707854109065387671632) (lf 13087408144) (lf 13087408144))) (node (node (lf 127005875364007) (lf 7896071254737473241142) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510330785941) (lf 945863686705791044) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329235005) (lf 8560118003799113007142) (lf 68727329235005) (lf 68727329235005)) (lf 116561319559252)))) (node (node (node (node (lf 4630585349) (lf 7822122127965194256400) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380318601250) (lf 864793389479493690) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14430134423) (lf 1044957722653294666) (lf 14430134423) (lf 14430134423)) (node (lf 974959) (lf 882798990016774186) (lf 974959) (lf 974959))) (node (node (lf 11745239183) (lf 8855220865286147522584) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 105012487651336) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925351) (lf 74770817613832) (lf 1925351) (lf 1925351)) (node (lf 3162411) (lf 1062963868517138480) (lf 3162411) (lf 3162411))) (node (node (lf 14429659287) (lf 7822257242551085383708) (lf 14429659287) (lf 14429659287)) (node (lf 565315) (lf 945860935041040404) (lf 565315) (lf 565315)) (node (lf 7449731119) (lf 7231889365801174908940) (lf 7449731119) (lf 7449731119)) (node (lf 3440993) (lf 1062957271447273532) (lf 3440993) (lf 3440993))) (node (node (lf 86441664369572614215221262) (lf 1080977167783411752) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7584096337) (lf 1004410480989077554) (lf 7584096337) (lf 7584096337)) (node (lf 16980549845) (lf 936830091722719252) (lf 16980549845) (lf 16980549845)) (lf 107212853477404))) (node (node (node (lf 13356032135) (lf 6863008529720864587792) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169894) (lf 119859653066816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510733373595) (lf 1099000919389798492) (lf 121510733373595) (lf 121510733373595)) (node (lf 1827007) (lf 8560181056392919564330) (lf 1827007) (lf 1827007))) (node (node (lf 88520417976457) (lf 7822284261949826400280) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953526455) (lf 1098953083654234120) (lf 12953526455) (lf 12953526455)) (node (lf 6912794663) (lf 9002812823478508863496) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 1062947375842558002) (lf 3424567) (lf 3424567))) (node (node (lf 88520954912905) (lf 138548935098396) (lf 88520954912905) (lf 88520954912905)) (node (lf 118211393151111) (lf 1004417077253636134) (lf 118211393151111) (lf 118211393151111)) (node (lf 111225898279995991999184976) (lf 7453367388276404027404) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3309933) (lf 8117459212916736180292) (lf 3309933) (lf 3309933))) (node (node (lf 1318945) (lf 7896044228741662457902) (lf 1318945) (lf 1318945)) (node (lf 133605092925651) (lf 909832140437930040) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577798329) (lf 9002920916466635718676) (lf 16577798329) (lf 16577798329)) (lf 138551552344104))) (node (node (node (lf 1138699) (lf 116557896908816) (lf 1138699) (lf 1138699)) (node (lf 35737416572945) (lf 9298239982621621616704) (lf 35737416572945) (lf 35737416572945)) (node (lf 51133398294557) (lf 9002641686692668473352) (lf 51133398294557) (lf 51133398294557)) (node (lf 3219847) (lf 936849882931986480) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 8855392002071987912728) (lf 12013707411) (lf 12013707411)) (node (lf 855786745484361882) (lf 882782497342480396) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925227) (lf 7453367386077380771848) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 9003056040948131495986) (lf 3547567) (lf 3547567))) (node (node (lf 14698111123) (lf 981880382318559272) (lf 14698111123) (lf 14698111123)) (node (lf 7047094281) (lf 990896932791222314) (lf 7047094281) (lf 7047094281)) (node (lf 1153054011731837136) (lf 6567806583544469602324) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3375485) (lf 9003002007648207601732) (lf 3375485) (lf 3375485))) (node (node (lf 12953329809) (lf 9298140893534214635566) (lf 12953329809) (lf 12953329809)) (node (lf 46734814781461) (lf 122610311200828) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 91263492030502) (lf 16980599019) (lf 16980599019)) (lf 13826023502))) (node (node (node (lf 9887580933094851559428) (lf 702645111196188696) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376620322962) (lf 16107044960) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 794719) (lf 747672308961034248) (lf 794719) (lf 794719)) (node (lf 3277077) (lf 936856480001851440) (lf 3277077) (lf 3277077))) (node (node (lf 10268876947) (lf 1080949679992406044) (lf 10268876947) (lf 10268876947)) (node (lf 1564855) (lf 860280997248581652) (lf 1564855) (lf 1564855)) (node (lf 13429788193594314408036) (lf 8117513223126915891208) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162451) (lf 7748524324844804292664) (lf 3162451) (lf 3162451))) (node (node (lf 121506572230805) (lf 1135009369000722472) (lf 121506572230805) (lf 121506572230805)) (node (lf 114912858300559) (lf 111063492804656) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224480056519836713138) (lf 990873288056373268) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 1080971122617221136) (lf 9003002015344788996178) (lf 1080971122617221136) (lf 1080971122617221136))) (node (node (lf 126456052433063) (lf 116560447045686) (lf 126456052433063) (lf 126456052433063)) (node (lf 16443482325) (lf 1044957722250641476) (lf 16443482325) (lf 16443482325)) (node (lf 114852675792889672121417788) (lf 990883183661121574) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 119859854442586))))) (node (node (node (node (node (lf 155659) (lf 1135039060579942512) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 954863183003811894) (lf 26940786663433) (lf 26940786663433)) (node (lf 134705007206597) (lf 1004413780866187334) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304224653533) (lf 8560172046994641551398) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86321394720907) (lf 864774695634141208) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443138197) (lf 1135023662652194900) (lf 16443138197) (lf 16443138197)) (node (lf 1827031) (lf 8560036922513145774088) (lf 1827031) (lf 1827031)) (node (lf 3473689) (lf 1098986069003108400) (lf 3473689) (lf 3473689))) (node (node (lf 14295441557) (lf 7822203199355556839452) (lf 14295441557) (lf 14295441557)) (node (lf 35737953509409) (lf 1004400583371014164) (lf 35737953509409) (lf 35737953509409)) (node (lf 139104396091627) (lf 9003056017858387312648) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424597) (lf 9002956965054864048184) (lf 3424597) (lf 3424597))) (node (node (lf 121506572181645) (lf 105559559241768) (lf 121506572181645) (lf 121506572181645)) (node (lf 8191291231262545068174) (lf 120959097602096) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675403390463279188) (lf 7305712375291212873748) (lf 1675403390463279188) (lf 1675403390463279188)) (lf 10201096216))) (node (node (node (lf 2617319431) (lf 9664004112) (lf 2617319431) (lf 2617319431)) (node (lf 15772016811) (lf 12483035194) (lf 15772016811) (lf 15772016811)) (node (lf 1761433) (lf 1044957723055947856) (lf 1761433) (lf 1761433)) (node (lf 2105567) (lf 8560090984400371990570) (lf 2105567) (lf 2105567))) (node (node (lf 13892706439) (lf 7822239225953552613400) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 882810539452432392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990851) (lf 945830694041813000) (lf 1990851) (lf 1990851)) (node (lf 3326251) (lf 1044956066809086000) (lf 3326251) (lf 3326251))) (node (node (lf 14429905047) (lf 7822284264148849655836) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 1062972117538930708) (lf 1630403) (lf 1630403)) (node (lf 16040943823) (lf 990868890009862156) (lf 16040943823) (lf 16040943823)) (node (lf 3162467) (lf 1098987168514752572) (lf 3162467) (lf 3162467))) (node (node (lf 1826977) (lf 119853210615848) (lf 1826977) (lf 1826977)) (node (lf 16107839694) (lf 1004423675128807474) (lf 16107839694) (lf 16107839694)) (node (lf 2023655) (lf 7674728321559367811092) (lf 2023655) (lf 2023655)) (lf 107214866432040))) (node (node (node (lf 2751537157) (lf 102264245534736) (lf 2751537157) (lf 2751537157)) (node (lf 855780147877691534) (lf 8855365002464456196160) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003407790235) (lf 5460866824533992112136) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657969249) (lf 97860561813552) (lf 8657969249) (lf 8657969249))) (node (node (lf 936828446616682632) (lf 9298023787849274884120) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526425) (lf 1004384090159480844) (lf 12953526425) (lf 12953526425)) (node (lf 16040911015) (lf 8117396129536604045320) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 8117450195821876772914) (lf 3522875) (lf 3522875))) (node (node (lf 12416393353) (lf 9298113862040845713436) (lf 12416393353) (lf 12416393353)) (node (lf 1035945575395639430) (lf 1099000915765919782) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 111225898279994892218925104) (lf 9002893890470824935436) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3506545) (lf 8707773037675025088580) (lf 3506545) (lf 3506545))) (node (node (lf 2214797329) (lf 7600923345159537033262) (lf 2214797329) (lf 2214797329)) (node (lf 133605092909203) (lf 1044957721445335096) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007225) (lf 9002947938064399990804) (lf 2007225) (lf 2007225)) (lf 107214061436974))) (node (node (node (lf 9597722763) (lf 138548129792016) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914795094032) (lf 119860995244116) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 68725718556701) (lf 7231790284410349322248) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326211) (lf 1098979471933243440) (lf 3326211) (lf 3326211))) (node (node (lf 14161240211) (lf 1080947480969609240) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311931) (lf 1004413776973873164) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846266603) (lf 8707745983091911983112) (lf 16846266603) (lf 16846266603)) (node (lf 3342661) (lf 990893079265771576) (lf 3342661) (lf 3342661))) (node (node (lf 1286173) (lf 864791188308672552) (lf 1286173) (lf 1286173)) (node (lf 12175328519691862294538) (lf 1098983323848310826) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679219) (lf 7748398204264028389396) (lf 7852679219) (lf 7852679219)) (node (lf 3359103) (lf 8117513257211776352326) (lf 3359103) (lf 3359103))) (node (node (lf 1368103) (lf 102266795671606) (lf 1368103) (lf 1368103)) (node (lf 64327135043605) (lf 134153237332028) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 1098969576328527910) (lf 16846250203) (lf 16846250203)) (lf 16107724912)))) (node (node (node (node (lf 1597575) (lf 7084234350616960499728) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 1135007169977778230) (lf 57727112241161) (lf 57727112241161)) (node (lf 9003002017000365523092) (lf 1004423676470984774) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153060609606975708) (lf 8117504232420335550502) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85771571798154) (lf 963853888912687128) (lf 85771571798154) (lf 85771571798154)) (node (lf 2007189) (lf 1135026961187078234) (lf 2007189) (lf 2007189)) (node (lf 106390194929471084095471648) (lf 7231889363602151653384) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522845) (lf 1044943972181000240) (lf 3522845) (lf 3522845))) (node (node (lf 3691192343) (lf 7084369465202851627036) (lf 3691192343) (lf 3691192343)) (node (lf 96718788228421268288176160) (lf 122605479100436) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 138554573168874) (lf 7231790286609372577804) (lf 138554573168874) (lf 138554573168874)) (node (lf 3359067) (lf 9003074058645175894072) (lf 3359067) (lf 3359067))) (node (node (lf 990879889489084556) (lf 14227767336) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1712209) (lf 129757338239024) (lf 1712209) (lf 1712209)) (node (lf 16443662549) (lf 8117369114535909539860) (lf 16443662549) (lf 16443662549)) (lf 107212585041944))) (node (node (node (lf 10134560903) (lf 1134986279256391696) (lf 10134560903) (lf 10134560903)) (node (lf 1941675) (lf 9298113878533520130106) (lf 1941675) (lf 1941675)) (node (lf 51133398278219) (lf 1044957723190165586) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 7305793452179133595690) (lf 2056415) (lf 2056415))) (node (node (lf 26939175837705) (lf 7084387477402337886232) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737953558569) (lf 936853734980976648) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047258181) (lf 1098953083654111240) (lf 7047258181) (lf 7047258181)) (node (lf 3244337) (lf 1099005860212703280) (lf 3244337) (lf 3244337))) (node (node (lf 31337759285257) (lf 9298023790048298139676) (lf 31337759285257) (lf 31337759285257)) (node (lf 5704818693) (lf 105014500917286) (lf 5704818693) (lf 5704818693)) (node (lf 16040714415) (lf 8560090967907697573900) (lf 16040714415) (lf 16040714415)) (node (lf 3342691) (lf 1098992666072973372) (lf 3342691) (lf 3342691))) (node (node (lf 1826971) (lf 6863008546213539004462) (lf 1826971) (lf 1826971)) (node (lf 16107839632) (lf 1062972119552196658) (lf 16107839632) (lf 16107839632)) (node (lf 16577880247) (lf 8707745989688981749780) (lf 16577880247) (lf 16577880247)) (lf 1597480))) (node (node (node (lf 2751668233) (lf 7600923328666862616592) (lf 2751668233) (lf 2751668233)) (node (lf 8781505959233624260750) (lf 9298113881832055013440) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029609626) (lf 630578718649188360) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050865) (lf 1044932977064558640) (lf 17249050865) (lf 17249050865))) (node (node (lf 1204243) (lf 119856968712216) (lf 1204243) (lf 1204243)) (node (lf 94902964506261946789871642) (lf 1004396184787566604) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9076870068535266164902) (lf 936823494652952584) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 8560199075189475590194) (lf 3350935) (lf 3350935))) (node (node (lf 6107144219) (lf 1134992876326617116) (lf 6107144219) (lf 6107144219)) (node (lf 4765294601) (lf 860288695306485802) (lf 4765294601) (lf 4765294601)) (node (lf 141303419347177) (lf 9003056020057410568204) (lf 141303419347177) (lf 141303419347177)) (node (lf 3277173) (lf 9002947964452679057476) (lf 3277173) (lf 3277173))) (node (node (lf 6509830161) (lf 8855301942174068244526) (lf 6509830161) (lf 6509830161)) (node (lf 8929206032956583854226) (lf 107764957872188) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1908921) (lf 8560280123490093989908) (lf 1908921) (lf 1908921)) (lf 107214598307894))) (node (node (node (lf 11476787339) (lf 1134986279256850448) (lf 11476787339) (lf 11476787339)) (node (lf 12550856883) (lf 119861129461846) (lf 12550856883) (lf 12550856883)) (node (lf 139103053717661) (lf 7748299118475156291592) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293453) (lf 115454224334896) (lf 3293453) (lf 3293453))) (node (node (lf 46731190542357) (lf 819740897712603164) (lf 46731190542357) (lf 46731190542357)) (node (lf 1423205656064114716) (lf 1044957718492545036) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16040943787) (lf 8560181037701221892104) (lf 16040943787) (lf 16040943787)) (node (lf 3162443) (lf 7305793459875714990136) (lf 3162443) (lf 3162443))) (node (node (lf 51131384569877) (lf 100062001020968) (lf 51131384569877) (lf 51131384569877)) (node (lf 1053962173196812426) (lf 105015708942384) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662547) (lf 801722100888240148) (lf 16443662547) (lf 16443662547)) (node (lf 107212047712272) (lf 8117504252211544850506) (lf 107212047712272) (lf 107212047712272))) (node (node (lf 88859811084653856798556166) (lf 105565330604086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16443416787) (lf 909834889686761540) (lf 16443416787) (lf 16443416787)) (node (lf 2072701) (lf 7305739406784581795878) (lf 2072701) (lf 2072701)) (lf 113262784675918)))) (node (node (node (node (lf 106662426919046) (lf 6862891436130552741904) (lf 106662426919046) (lf 106662426919046)) (node (lf 57728185999369) (lf 7822284280641524072506) (lf 57728185999369) (lf 57728185999369)) (node (lf 12618104422856248573974) (lf 1099000917913403462) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056887) (lf 9003056034351061729318) (lf 1056887) (lf 1056887))) (node (node (lf 5301985295) (lf 7084333434206809341976) (lf 5301985295) (lf 5301985295)) (node (lf 93694038668630720082395158) (lf 1004384089891045384) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942183) (lf 9002776794681489833992) (lf 942183) (lf 942183)) (node (lf 3227943) (lf 945870276460675120) (lf 3227943) (lf 3227943))) (node (node (lf 10268893331) (lf 9297978754052024352796) (lf 10268893331) (lf 10268893331)) (node (lf 1153027620231119008) (lf 1004411578487455764) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584211023) (lf 6789149493632830849036) (lf 7584211023) (lf 7584211023)) (node (lf 3318163) (lf 945863679390810172) (lf 3318163) (lf 3318163))) (node (node (lf 221207) (lf 16107044904) (lf 221207) (lf 221207)) (node (lf 62128917192783) (lf 1004403883919212594) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549845) (lf 7748461254658811691028) (lf 16980549845) (lf 16980549845)) (lf 954870333855924252))) (node (node (node (lf 13355835527) (lf 7895990169053459496976) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 113262583201856) (lf 1433647) (lf 1433647)) (node (lf 138003542139091) (lf 1044957723861254236) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023615) (lf 8560172049193664806954) (lf 2023615) (lf 2023615))) (node (node (lf 79724190736521) (lf 9297996766251510611992) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526455) (lf 1044940126038065160) (lf 12953526455) (lf 12953526455)) (node (lf 7986815079) (lf 7748434226463977652232) (lf 7986815079) (lf 7986815079)) (node (lf 3309875) (lf 891810587452342322) (lf 3309875) (lf 3309875))) (node (node (lf 84122774184073) (lf 119857237147676) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630279) (lf 105014501015590) (lf 1630279) (lf 1630279)) (node (lf 62129722695729) (lf 882782497342455820) (lf 62129722695729) (lf 62129722695729)) (node (lf 3195245) (lf 1099005860212703292) (lf 3195245) (lf 3195245))) (node (node (lf 1564815) (lf 7084387489496965791790) (lf 1564815) (lf 1564815)) (node (lf 102158438002440724053245970) (lf 882810542673657912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896681) (lf 8560181044298291658772) (lf 16577896681) (lf 16577896681)) (lf 119859854393384))) (node (node (node (lf 9664798854) (lf 8855301925681393827856) (lf 9664798854) (lf 9664798854)) (node (lf 35737416622097) (lf 9298140903429819285568) (lf 35737416622097) (lf 35737416622097)) (node (lf 68725987057755) (lf 8117197971152999383048) (lf 68725987057755) (lf 68725987057755)) (node (lf 17248952513) (lf 882806686598234160) (lf 17248952513) (lf 17248952513))) (node (node (lf 5570453523) (lf 927825092565123096) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109995) (lf 860288693293219852) (lf 138001260109995) (lf 138001260109995)) (node (lf 13282160193960349040680) (lf 1062924286098374664) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473729) (lf 8707854092572713254962) (lf 3473729) (lf 3473729))) (node (node (lf 12550643867) (lf 864786790262095912) (lf 12550643867) (lf 12550643867)) (node (lf 7047094341) (lf 1004411579963850794) (lf 7047094341) (lf 7047094341)) (node (lf 9445818464107210014928) (lf 7748380189865518874644) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3449251) (lf 9002956971651933814852) (lf 3449251) (lf 3449251))) (node (node (lf 12953329821) (lf 131953073193006) (lf 12953329821) (lf 12953329821)) (node (lf 64327672045651) (lf 122609103093820) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 9003074038853966594068) (lf 8389615675) (lf 8389615675)) (lf 13087801408))) (node (node (node (lf 13624500363) (lf 7084252369413516525592) (lf 13624500363) (lf 13624500363)) (node (lf 16308986035) (lf 14630518874) (lf 16308986035) (lf 16308986035)) (node (lf 138553297944732) (lf 9002677715489687502856) (lf 138553297944732) (lf 138553297944732)) (node (lf 3522833) (lf 134148203708464) (lf 3522833) (lf 3522833))) (node (node (lf 10182981046450943836164) (lf 954848888546983964) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516143) (lf 1099000914021089292) (lf 516143) (lf 516143)) (node (lf 9224444023324234301610) (lf 7748569334452799012872) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359055) (lf 8560172056890246201400) (lf 3359055) (lf 3359055))) (node (node (lf 85837127663780156267462668) (lf 12482723880) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 100949364644900102929432590) (lf 122608700391472) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 891794094777827348) (lf 16846315731) (lf 16846315731)) (node (lf 927848735286345744) (lf 9003056057440805912656) (lf 927848735286345744) (lf 927848735286345744))) (node (node (lf 127005338427527) (lf 864791190456238134) (lf 127005338427527) (lf 127005338427527)) (node (lf 117112149942421) (lf 1004418178778546244) (lf 117112149942421) (lf 117112149942421)) (node (lf 68726792364093) (lf 882796790993616934) (lf 68726792364093) (lf 68726792364093)) (lf 1080980471888609364)))) (node (node (node (node (lf 1409392645) (lf 783705503087001616) (lf 1409392645) (lf 1409392645)) (node (lf 10994736874783047434250) (lf 8855301948771138011194) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16577650887) (lf 1062972121162809418) (lf 16577650887) (lf 16577650887)) (node (lf 115457138689183988937637950) (lf 936842186350526506) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13892722831) (lf 9297942723055982067736) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 860288693024784392) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990887) (lf 882780298319101960) (lf 1990887) (lf 1990887)) (node (lf 3195179) (lf 1098992666072973360) (lf 3195179) (lf 3195179))) (node (node (lf 12282159251) (lf 837755299040804892) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 1004418175557320724) (lf 581699) (lf 581699)) (node (lf 16175194347) (lf 828739301008605196) (lf 16175194347) (lf 16175194347)) (node (lf 3473761) (lf 1098986069003108412) (lf 3473761) (lf 3473761))) (node (node (lf 1319067) (lf 963886874261880872) (lf 1319067) (lf 1319067)) (node (lf 6510223377) (lf 1004411580500721714) (lf 6510223377) (lf 6510223377)) (node (lf 7986896951) (lf 1044916484390223892) (lf 7986896951) (lf 7986896951)) (lf 1080971123422527516))) (node (node (node (lf 7305658333200028598407) (lf 7084369458605781860368) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 12885688384) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 138003542139035) (lf 1062977070374420584) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445859000902036996286) (lf 8117504234619358806058) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 114908697043081) (lf 7896071238244798824472) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639129) (lf 1098983321566609416) (lf 12416639129) (lf 12416639129)) (node (lf 16040927463) (lf 828737102253850632) (lf 16040927463) (lf 16040927463)) (node (lf 3522871) (lf 1098976173398392882) (lf 3522871) (lf 3522871))) (node (node (lf 10805780629) (lf 8043708243428550230044) (lf 10805780629) (lf 10805780629)) (node (lf 127007486173319) (lf 1004423674323501094) (lf 127007486173319) (lf 127007486173319)) (node (lf 111225898279995991999184944) (lf 7748515293456293724172) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3342701) (lf 8560181070686570725444) (lf 3342701) (lf 3342701))) (node (node (lf 2214830105) (lf 837765194645454894) (lf 2214830105) (lf 2214830105)) (node (lf 133605361361107) (lf 936853738202202168) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023609) (lf 7748569341049868779540) (lf 2023609) (lf 2023609)) (lf 878301994572759086))) (node (node (node (lf 2885787659) (lf 117657408552976) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446953) (lf 116562057658446) (lf 62126769446953) (lf 62126769446953)) (node (lf 68725718605853) (lf 6124985639985762959368) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260675) (lf 945857082320945200) (lf 3260675) (lf 3260675))) (node (node (lf 14161191059) (lf 9298113859841822457880) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078634) (lf 882810539720867852) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315742795) (lf 7674728314962298044424) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 9003074055346641010738) (lf 3178821) (lf 3178821))) (node (node (lf 12550627467) (lf 95663954444328) (lf 12550627467) (lf 12550627467)) (node (lf 1477237857751449668) (lf 1004423674591936554) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 1153054011731804368) (lf 7231889370199221420052) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3391869) (lf 8707908145663846449220) (lf 3391869) (lf 3391869))) (node (node (lf 864779649611399312) (lf 1080959575597514798) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 64327135158293) (lf 127556167467068) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 882796790993518630) (lf 16980599003) (lf 16980599003)) (lf 14228676692))) (node (node (node (lf 9887580933094851559428) (lf 8855139800492854706200) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1515699) (lf 16912449632) (lf 1515699) (lf 1515699)) (node (lf 778331) (lf 7231871349203642138632) (lf 778331) (lf 778331)) (node (lf 3293461) (lf 945863679390810160) (lf 3293461) (lf 3293461))) (node (node (lf 10537312403) (lf 1134992876326158364) (lf 10537312403) (lf 10537312403)) (node (lf 1564847) (lf 1004396185324437524) (lf 1564847) (lf 1564847)) (node (lf 1639371844329750628) (lf 9002956938666584981512) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3227987) (lf 8560181064089500958776) (lf 3227987) (lf 3227987))) (node (node (lf 121506572230797) (lf 12885426216) (lf 121506572230797) (lf 121506572230797)) (node (lf 131405666967751) (lf 122609103093808) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007157) (lf 1044916484390125588) (lf 2007157) (lf 2007157)) (node (lf 107212584583192) (lf 9003056058540317540434) (lf 107212584583192) (lf 107212584583192))) (node (node (lf 126455515504774) (lf 12214599734) (lf 126455515504774) (lf 126455515504774)) (node (lf 14832803989) (lf 1062957277017636932) (lf 14832803989) (lf 14832803989)) (node (lf 139105067245805) (lf 1044926379994873894) (lf 139105067245805) (lf 139105067245805)) (lf 1080983770423492698))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 5756068777307456864272) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 9298113876334496874550) (lf 57727649128487) (lf 57727649128487)) (node (lf 121510330671253) (lf 1004417079401119814) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664527069) (lf 8707745999584586399782) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 9731940491) (lf 10200875032) (lf 9731940491) (lf 9731940491)) (node (lf 1515669) (lf 9298239993616737894484) (lf 1515669) (lf 1515669)) (node (lf 1827023) (lf 9002758780282980319240) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 936857579513495600) (lf 3490073) (lf 3490073))) (node (node (lf 14295474325) (lf 7895990175650529263644) (lf 14295474325) (lf 14295474325)) (node (lf 70922862534705) (lf 860288693830090772) (lf 70922862534705) (lf 70922862534705)) (node (lf 16175177963) (lf 9003074032256896827400) (lf 16175177963) (lf 16175177963)) (node (lf 3359063) (lf 8560280143281303289912) (lf 3359063) (lf 3359063))) (node (node (lf 720662262378037388) (lf 1080969471201902632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8781650092566125297806) (lf 122610311200816) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936101522781798484) (lf 7453286327881157722132) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 13087473688))) (node (node (node (lf 4764803079) (lf 954842291477217296) (lf 4764803079) (lf 4764803079)) (node (lf 12550758539) (lf 131953878499386) (lf 12550758539) (lf 12550758539)) (node (lf 1745049) (lf 1099000918584492112) (lf 1745049) (lf 1745049)) (node (lf 2105535) (lf 9002812842170206535722) (lf 2105535) (lf 2105535))) (node (node (lf 13892968591) (lf 819738701508034584) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 1004410478170505224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 133056612319426) (lf 990866690986606600) (lf 133056612319426) (lf 133056612319426)) (node (lf 3359023) (lf 1062970465587003440) (lf 3359023) (lf 3359023))) (node (node (lf 7896026202252887867526) (lf 7896071240443822080028) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1663171) (lf 1098983322371915796) (lf 1663171) (lf 1663171)) (node (lf 16040943791) (lf 1044912086343614476) (lf 16040943791) (lf 16040943791)) (node (lf 3228003) (lf 1044946171204288572) (lf 3228003) (lf 3228003))) (node (node (lf 1269911) (lf 131948912312360) (lf 1269911) (lf 1269911)) (node (lf 14027440272) (lf 1044940128856637490) (lf 14027440272) (lf 14027440272)) (node (lf 2023639) (lf 7748515297854340235284) (lf 2023639) (lf 2023639)) (lf 105557411561507))) (node (node (node (lf 22541666230281) (lf 837748701971038224) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664260774) (lf 9298086860234290741312) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675210) (lf 6124949611188743929864) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969217) (lf 882803388063301680) (lf 8657969217) (lf 8657969217))) (node (node (lf 936836693155233932) (lf 113259898847256) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1531963) (lf 860278797688422412) (lf 1531963) (lf 1531963)) (node (lf 16577781959) (lf 8560117987306438590472) (lf 16577781959) (lf 16577781959)) (node (lf 3178813) (lf 8560172053591711318066) (lf 3178813) (lf 3178813))) (node (node (lf 6789122479188201341064) (lf 981870487116922908) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8486466157489704943750) (lf 105014769352746) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192107241) (lf 9002956940865608237068) (lf 132507192107241) (lf 132507192107241)) (node (lf 3539313) (lf 9002920942854914785348) (lf 3539313) (lf 3539313))) (node (node (lf 4362346521) (lf 7822284274044454305838) (lf 4362346521) (lf 4362346521)) (node (lf 8929206034056162730178) (lf 1062954527768805432) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2105577) (lf 8117513229723985657876) (lf 2105577) (lf 2105577)) (lf 13087719478))) (node (node (node (lf 10403029131) (lf 954842292282884112) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 14227865684) (lf 1466419) (lf 1466419)) (node (lf 139103053766869) (lf 7305577260705321746440) (lf 139103053766869) (lf 139103053766869)) (node (lf 3178765) (lf 107756703416368) (lf 3178765) (lf 3178765))) (node (node (lf 14161436819) (lf 1134990677303361560) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860061) (lf 945860934504169484) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906726091) (lf 9002893888271801679880) (lf 15906726091) (lf 15906726091)) (node (lf 3375433) (lf 1044936275599523896) (lf 3375433) (lf 3375433))) (node (node (lf 33537051025429) (lf 12214255656) (lf 33537051025429) (lf 33537051025429)) (node (lf 1053962173398212802) (lf 1099000916034355242) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7718199347) (lf 8117333085738890510356) (lf 7718199347) (lf 7718199347)) (node (lf 3383707) (lf 9003002008747719229510) (lf 3383707) (lf 3383707))) (node (node (lf 30239724216359) (lf 837769592691966006) (lf 30239724216359) (lf 30239724216359)) (node (lf 12544308438262509879316) (lf 134155384815676) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846250171) (lf 9002812839971183280166) (lf 16846250171) (lf 16846250171)) (lf 16913031292)))) (node (node (node (node (lf 1204363) (lf 83572547584016) (lf 1204363) (lf 1204363)) (node (lf 31339370061833) (lf 9298239977124063477814) (lf 31339370061833) (lf 31339370061833)) (node (lf 1761367) (lf 1044943978019749958) (lf 1761367) (lf 1761367)) (node (lf 1153060609606910172) (lf 8560226090190170095654) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1171471) (lf 83569326489624) (lf 1171471) (lf 1171471)) (node (lf 134152768077972) (lf 9298239996915272777818) (lf 134152768077972) (lf 134152768077972)) (node (lf 12987084341976450596896) (lf 7305676339897124077576) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3359007) (lf 936859778536783920) (lf 3359007) (lf 3359007))) (node (node (lf 5838675991) (lf 100066027552796) (lf 5838675991) (lf 5838675991)) (node (lf 96718788228421268019740704) (lf 882810540257738772) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1957999) (lf 7748299120674179547148) (lf 1957999) (lf 1957999)) (node (lf 3391835) (lf 891820483057057852) (lf 3391835) (lf 3391835))) (node (node (lf 990878240020267148) (lf 14362001448) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6510223439) (lf 134153237332016) (lf 6510223439) (lf 6510223439)) (node (lf 2007283) (lf 8560090972305744085012) (lf 2007283) (lf 2007283)) (lf 1080971123154092056))) (node (node (node (lf 11208302727) (lf 7084333429808762830864) (lf 11208302727) (lf 11208302727)) (node (lf 15906201741) (lf 963872581281824826) (lf 15906201741) (lf 15906201741)) (node (lf 104576584825608357357961242) (lf 1062972121699680338) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056383) (lf 7453367404769078444074) (lf 2056383) (lf 2056383))) (node (node (lf 44533509398537) (lf 102264782405656) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953558553) (lf 1004417075240370184) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852630117) (lf 801715504489578504) (lf 7852630117) (lf 7852630117)) (node (lf 3162419) (lf 1099008059235991600) (lf 3162419) (lf 3162419))) (node (node (lf 10330428900450345598996) (lf 113260167282716) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11953940565910645915652) (lf 860285396503117862) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1974385) (lf 9002812825677532119052) (lf 1974385) (lf 1974385)) (node (lf 3211625) (lf 1044950569250865212) (lf 3211625) (lf 3211625))) (node (node (lf 1237135) (lf 7084369475098456277038) (lf 1237135) (lf 1237135)) (node (lf 1728595) (lf 1098983324385181746) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 9002893894868871446548) (lf 16577781975) (lf 16577781975)) (lf 113262784528424))) (node (node (node (lf 84122371432583) (lf 7822284257551779889168) (lf 84122371432583) (lf 84122371432583)) (node (lf 35737416622121) (lf 963875879816708160) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224371956382669815962) (lf 7231754255613330292744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050817) (lf 1062947375842476080) (lf 17249050817) (lf 17249050817))) (node (node (lf 1812111379) (lf 10201333784) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665754) (lf 105012756086796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908841) (lf 945830694041911304) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 9002920932959310135346) (lf 3375425) (lf 3375425))) (node (node (lf 6107389979) (lf 9298239962830412316700) (lf 6107389979) (lf 6107389979)) (node (lf 7047094343) (lf 105014769451050) (lf 7047094343) (lf 7047094343)) (node (lf 132507057856721) (lf 747678905225494548) (lf 132507057856721) (lf 132507057856721)) (node (lf 3309941) (lf 8117513256112264724548) (lf 3309941) (lf 3309941))) (node (node (lf 6510092321) (lf 9298023799943902789678) (lf 6510092321) (lf 6510092321)) (node (lf 8929206034056095482002) (lf 122608700391484) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153056760913526968) (lf 9003001981259928535060) (lf 1153056760913526968) (lf 1153056760913526968)) (lf 1080971125167358006))) (node (node (node (lf 13624270987) (lf 9298239956233342550032) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 14362083414) (lf 12282388627) (lf 12282388627)) (node (lf 138553297944788) (lf 8117233999950018412552) (lf 138553297944788) (lf 138553297944788)) (node (lf 3326221) (lf 120952453562416) (lf 3326221) (lf 3326221))) (node (node (lf 10182728842672787832836) (lf 837755296490520604) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 532543) (lf 1062954524816015372) (lf 532543) (lf 532543)) (node (lf 16846250187) (lf 8707754990291166740488) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 7674728341350577111096) (lf 3244363) (lf 3244363))) (node (node (lf 51131384569869) (lf 1080963973643681832) (lf 51131384569869) (lf 51131384569869)) (node (lf 8634058124478159274122) (lf 12818284592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 828743699055116308) (lf 16443662515) (lf 16443662515)) (node (lf 878297594512916496) (lf 9003056054142271029322) (lf 878297594512916496) (lf 878297594512916496))) (node (node (lf 88859811120682653817520134) (lf 7600923349557583544374) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295916693) (lf 1004413780731969604) (lf 14295916693) (lf 14295916693)) (node (lf 68727329366109) (lf 7674674288259443916838) (lf 68727329366109) (lf 68727329366109)) (lf 1080977173353726030)))) (node (node (node (node (lf 872488965) (lf 7084252365015470014480) (lf 872488965) (lf 872488965)) (node (lf 89464347826477860678582280) (lf 7896071256936496496698) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14430134471) (lf 1004418179181199434) (lf 14430134471) (lf 14430134471)) (node (lf 1056879) (lf 828755793683021866) (lf 1056879) (lf 1056879))) (node (node (lf 9731956875) (lf 95667712540696) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 860278797419986952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942187) (lf 801715503818473480) (lf 942187) (lf 942187)) (node (lf 3309863) (lf 990906273405468720) (lf 3309863) (lf 3309863))) (node (node (lf 10268893319) (lf 7084387479601361141788) (lf 10268893319) (lf 10268893319)) (node (lf 140750441922720) (lf 1004413777510744084) (lf 140750441922720) (lf 140750441922720)) (node (lf 7584210991) (lf 7231871351402665394188) (lf 7584210991) (lf 7584210991)) (node (lf 3375457) (lf 990899676335603772) (lf 3375457) (lf 3375457))) (node (node (lf 221199) (lf 16912449576) (lf 221199) (lf 221199)) (node (lf 53331750412305) (lf 105015306321970) (lf 53331750412305) (lf 53331750412305)) (node (lf 2072821) (lf 9002839851673342902292) (lf 2072821) (lf 2072821)) (lf 981870486713819164))) (node (node (node (lf 11208417415) (lf 8855220860888101011472) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349415) (lf 116561118134336) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510733439131) (lf 1062972122370768988) (lf 121510733439131) (lf 121510733439131)) (node (lf 1958111) (lf 8707746001783609655338) (lf 1958111) (lf 1958111))) (node (node (lf 114908697059469) (lf 105563317338136) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639129) (lf 1062954524547579912) (lf 12416639129) (lf 12416639129)) (node (lf 7047274567) (lf 8560090965708674318344) (lf 7047274567) (lf 7047274567)) (node (lf 3326259) (lf 990889780730888242) (lf 3326259) (lf 3326259))) (node (node (lf 10268893333) (lf 10469769244) (lf 10268893333) (lf 10268893333)) (node (lf 5839118407) (lf 1004410480183771174) (lf 5839118407) (lf 5839118407)) (node (lf 62129722499121) (lf 1044912086343712780) (lf 62129722499121) (lf 62129722499121)) (node (lf 3244397) (lf 7674737355146901635140) (lf 3244397) (lf 3244397))) (node (node (lf 1826959) (lf 102266258800686) (lf 1826959) (lf 1826959)) (node (lf 102158438020455122562727954) (lf 1004410481391730744) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023669) (lf 9002902902068126203924) (lf 2023669) (lf 2023669)) (lf 13087014952))) (node (node (node (lf 10201669766) (lf 9298023783451228373008) (lf 10201669766) (lf 10201669766)) (node (lf 62126769446959) (lf 1080969471202164800) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332555816989) (lf 8559919828922833928200) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162371) (lf 891813885987192880) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 8043735262827291246616) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109979) (lf 105012756185100) (lf 138001260109979) (lf 138001260109979)) (node (lf 16175145191) (lf 1098953083654209544) (lf 16175145191) (lf 16175145191)) (node (lf 3506497) (lf 9003001997752602951730) (lf 3506497) (lf 3506497))) (node (node (lf 14698127515) (lf 11677319208) (lf 14698127515) (lf 14698127515)) (node (lf 5436383241) (lf 945860936517435434) (lf 5436383241) (lf 5436383241)) (node (lf 1153054011731837160) (lf 9002758786880050085908) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3187075) (lf 8560280149878373056580) (lf 3187075) (lf 3187075))) (node (node (lf 10805780625) (lf 138550143057966) (lf 10805780625) (lf 10805780625)) (node (lf 51132995624981) (lf 115461539381308) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 801731996492890150) (lf 8255135803) (lf 8255135803)) (lf 107215269396544))) (node (node (node (lf 7453250302387237781643) (lf 85772107743256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 131956025983066) (lf 16308920467) (lf 16308920467)) (node (lf 1135028616763703452) (lf 747672308155727880) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178773) (lf 891820483057057840) (lf 3178773) (lf 3178773))) (node (node (lf 10182981046451145187332) (lf 981870486713860124) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1581247) (lf 860278798225293332) (lf 1581247) (lf 1581247)) (node (lf 1941613) (lf 8560226073697495678984) (lf 1941613) (lf 1941613)) (node (lf 3440975) (lf 9002893914660080746552) (lf 3440975) (lf 3440975))) (node (node (lf 85837127663781805736230924) (lf 102261024309288) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 114912858300615) (lf 108864469516336) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315699) (lf 936830091722620948) (lf 16846315699) (lf 16846315699)) (node (lf 963877532305375248) (lf 9003074071839315427408) (lf 963877532305375248) (lf 963877532305375248))) (node (node (lf 127005875298439) (lf 8855301946572114755638) (lf 127005875298439) (lf 127005875298439)) (node (lf 134704470319253) (lf 1004423676336767044) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792889672658419804) (lf 891803990382575654) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 117660831187030)))) (node (node (node (node (lf 4630618117) (lf 819734300642836496) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 9298023806540972556346) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14430036119) (lf 1099000918181838922) (lf 14430036119) (lf 14430036119)) (node (lf 2105595) (lf 990885382684278826) (lf 2105595) (lf 2105595))) (node (node (lf 11745222795) (lf 6863008534118911098904) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 1004403881100640264) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892547) (lf 891787497708060680) (lf 1892547) (lf 1892547)) (node (lf 3244331) (lf 990907372917112880) (lf 3244331) (lf 3244331))) (node (node (lf 14429642899) (lf 8855274910680699322396) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 990896931314827284) (lf 614467) (lf 614467)) (node (lf 16175194343) (lf 76969840869388) (lf 16175194343) (lf 16175194343)) (node (lf 3490145) (lf 936857579513495612) (lf 3490145) (lf 3490145))) (node (node (lf 1319063) (lf 116554675683368) (lf 1319063) (lf 1319063)) (node (lf 7583965201) (lf 1004417078058942514) (lf 7583965201) (lf 7583965201)) (node (lf 7986798647) (lf 1098959680723976212) (lf 7986798647) (lf 7986798647)) (lf 1135014318951071772))) (node (node (node (lf 1122313) (lf 100065222246416) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 131954281152576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 138003407855819) (lf 1099005867393450088) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067569) (lf 8707908131370195288106) (lf 8658067569) (lf 8658067569))) (node (node (lf 114909770817677) (lf 8043645190834743672856) (lf 114909770817677) (lf 114909770817677)) (node (lf 12953526425) (lf 1098953083654496264) (lf 12953526425) (lf 12953526425)) (node (lf 15638257863) (lf 7231952413996934955016) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 7305793456577180106802) (lf 3359035) (lf 3359035))) (node (node (lf 10268876937) (lf 8043735265026314502172) (lf 10268876937) (lf 10268876937)) (node (lf 1035945575865442498) (lf 1062954526560845862) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 111225344864161882050265136) (lf 8117450174931155845132) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3285391) (lf 8707755023276515573828) (lf 3285391) (lf 3285391))) (node (node (lf 2214830097) (lf 8855274920576303972398) (lf 2214830097) (lf 2214830097)) (node (lf 120410819158163) (lf 1004417078461595704) (lf 120410819158163) (lf 120410819158163)) (node (lf 17248985321) (lf 8117504222524730900500) (lf 17248985321) (lf 17248985321)) (lf 13087653934))) (node (node (node (lf 5033271307) (lf 119856431841296) (lf 5033271307) (lf 5033271307)) (node (lf 62125695639569) (lf 117661569302606) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725987057749) (lf 666607514862911496) (lf 68725987057749) (lf 68725987057749)) (node (lf 3285391) (lf 990893079265738800) (lf 3285391) (lf 3285391))) (node (node (lf 12013723795) (lf 963853889584152600) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078618) (lf 882782499154460684) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315742763) (lf 7748515291257270468616) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 882806686598266936) (lf 3227973) (lf 3227973))) (node (node (lf 14698111115) (lf 1080959575597105192) (lf 14698111115) (lf 14698111115)) (node (lf 1477237857751449608) (lf 1044957720505810986) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1153054011597586640) (lf 7305676346494193844244) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3416479) (lf 9003056050843736145988) (lf 3416479) (lf 3416479))) (node (node (lf 319523) (lf 1135002771931267118) (lf 319523) (lf 319523)) (node (lf 64327672045637) (lf 127558314950716) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980598971) (lf 936839987327270950) (lf 16980598971) (lf 16980598971)) (lf 14362894422))) (node (node (node (lf 1206973497100812292) (lf 9297861658262689251352) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12416606357) (lf 138554572243056) (lf 12416606357) (lf 12416606357)) (node (lf 778327) (lf 7305658325498614562824) (lf 778327) (lf 778327)) (node (lf 3326229) (lf 990899676335603760) (lf 3326229) (lf 3326229))) (node (node (lf 117108525670547) (lf 6862972507520915324956) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581121) (lf 105013292957716) (lf 1581121) (lf 1581121)) (node (lf 1639378441600868458) (lf 8560280116893024223240) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3277139) (lf 8117504242315940200504) (lf 3277139) (lf 3277139))) (node (node (lf 88521223348365) (lf 927847081589604392) (lf 88521223348365) (lf 88521223348365)) (node (lf 114912858267791) (lf 114362027737136) (lf 114912858267791) (lf 114912858267791)) (node (lf 13724936101522781798484) (lf 1062930883168043028) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 878297595049787416) (lf 9003056064037875679324) (lf 878297595049787416) (lf 878297595049787416))) (node (node (lf 126456052375686) (lf 131953610063926) (lf 126456052375686) (lf 126456052375686)) (node (lf 16443416773) (lf 1062972120760156228) (lf 16443416773) (lf 16443416773)) (node (lf 139105067245789) (lf 7305793449980110340134) (lf 139105067245789) (lf 139105067245789)) (lf 1135026965952036954))))))
set_option maxRecDepth 524288 in
private def p25768 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe1624383848707121c1c14389890e0e22151c2fb05450a9e17d82a685530bec15443c786520f1a16ec2f905b90b6e17c82da879f0ca41e743c986520f221a2c32506891086242842085430bec15042a585f60a921a1c32506850cfe192833e86830c941a0436b864e0daa1b6c32706d90f3619483cc86270bdc189431185ee0c42227c483089d112e241844a8893120c224444d890611321a3c325068d41b615e906ca07f0ca481f508d83aa40327dfc2fb1f7d422e291855ca1130344134900301e9421e09790858e361a0e3aa8682849307e40ff84c50491420e12280a30136014234cc7550d311aee3aa86baa103148c2ab507f83ae032283ec155030d3826353874e9aa7354c704507b83aa0c5a83cc1d9062d41de33e874ea0eb00cc04f81fca0e7132426085cea0e3141425343478076132c1a3409f8146027c00a506f893e00340fe506d85f616a408c82a4a0d711ec324848a9a4b35ec73781691a494196324846101da3dec7f990649c030b8c8344d558bba11ac30643cb86520f2a6a9cd531aaa0f947004d5387ba0f646a9506988c2413a833c2fd01363ec2832c1c105c6418e0a581709e9f0f747a7506187ca0f747a8505f82be025c0dc468d8db61a32827c1cf209d41760a785d7076210ba82dc1d7028d41662ef82dc891f11ec24750578a3e14742534f7b88f6070c230848a98ab022c0c74c4d99a6315c0b48c70988b313462a816d02de311262acc6f02d23152626cc63189a05ac6684f5b9b9e3d6c1ed8f7a879715e41e5505582a602240c34e118c9a142c3054e099aae38441ed8e08a0a72ca461883db180541467428d8107b63a8a1e5c0e70795413e23d864909163f8c186504d893e00340ff42df85f20b7a825c19d034e051a824c02f00a11a9636686a498bb31ec62e8169188d411e0d281b3028d411606e83cca08700340285041805e07fa81fc483090a0f1a81ec4c9098a18f281dc22105b909a60f18268a07307440a35037865203741e550358bbe0b7a819c4df03c23f2218ac64f062940c619483caa05f1424253502d8f0e0acc3ea502b827e015a814c2a70232048402b5027864a12fc1a15025898207ea811c2f703b20c52810c091047d0b8617c82e0a03f0be42ef82e0a03b074c04580c684970bf4125501b85ee07541885019848e405e2958527094d40560f0805d043d29de53b8a7f08aa29ea809c63f0bf13e9618f84e11f4a3e4a808c01f0dc53e4e0f08063043d1b8e258832e8d4f1c54371467d8e2a19f234fc6e50cff1b3433f467199f634041ec8ce08b3b126c24e85ea847b132c7c9411187420734322847b0a2e0bd404882c70e2e1c743b387430d1e1a9c3b286710e8208f411f80b1016615042a182190972009402e801709be12a410f86a30d3e1c543a986610e4e1a54003849903de04442ce819b0c3a05242e882e0847b145c17a8259012208f2807c09b018d40363278316a017190c185500988f619141d0848ca00f076c18b46138116022430980330029401625785f10a01400e0658676a003176c325863c9fff0c942438485068d17262dd85c90c791abe031821c81971d5c35740c5819606840624ffd84a609744174f779ffa3d2c2598f769ffb12bc2588f4c9ff7129c2c5850c9ff3039c1e7429785e60a5a7efc2ef1fbd09e600a811704f20a927fbc06b06d13fd63b386a69fe71c64344c75f0d11176e2ed85d9094d3fc60ed809b01913fbe035836a9fdb13bc1b385e1094d0c6617b83189fd7145c1298542870f121c05383869fd301ac1b64fe788d618427f2c47b039e3f7c2468fe38dae1c7e390871e9fc30bcc1568fdf839e0c3a0ccc2f303ce145c11f819905313f7617c85e70a3a18f27edc48305f217a431e4fd98b2a18327ebc09b0323076c061418f831e06740c84fc989323f242804fd587ca034407a4fd385660ac44f64fd18a46156a7e7c7070ece1a027e6c5ef0a013f2e24c8fc98e661d5c3924fc789ba13f27e2c4df09f93f0e36f87378ea61cda7e0c5f10b0d197e32f874d0b0d3efe2d9812505491bb637687570db93ef6259802107ca0cba7ddc54d0a8e18f27dcc3dd01a603d27dbc1c30336122c34787670e2d19ee39f867a8b7f1bb43ab86668b6b16d42df863c810705ac0414fb58a42156a7d8c5230495157e2dc85c70c79140e1938fb089ff00dc0ff44918a06124427f45598ab2188c2af4fb389ba14027d8c4f300ea0daa7d7c5e705b93eb606c80d703710e1e29683869f570bf41244f85890e14b41c5461382f205fc04481b901ae3e12308c6110c3e184a7c2c08d002a05e40bf8f848d37121c1c346938d261a6a7d4c7570dd90cce19183329f4f1d5c34d411b823606e2397c4df09ba38ba37fc65f0dfd196e32d872e8d67197c3594fa586c6198c35146f18dda1a4e3ab873288171d64349433388160cca122c2fd0489198e33186f09f4710047d0c32306650cc619183309f3f1ac47cec7530d3d3e6e38e8f998e8619c27cbc11f0246005208bc121023a005208ac117022a005218bc2f7062d3e56048825501653e4e01d81fe8eb71afc3b3875a861b0bbc1864f91833e069c0c64f8f834206a40c647e58fca1f527c6cf8d0a6e14cc7384f8d9ce614e47994f899f123e2e1cd839114c13e2653d839d10c51f963df82570fc93e1e0198f85806e06e27c1c1cf0615) (q (ReplayFast.packedGroup 6 0x5440c340e181ca03840dc514989a60d7a8a3c8d308c621da8a2c38b0749450e0838186a283002402b50e38392438a89fc2f902aa06e289ec15505c142ae2f185e7094d1b4629680a707110a5e08982968d830b4436086d08baf073c85544318bae10c2058cf9b016144460aa91109fcb19140e68fe4a277028c0f8824aa1b7073486d80b2a25f14b48975139809204c289bc5d30bf544d612c8540a25744ac0b846bd8df21c7230ec6bd0c3940a63209028a267027c125513186520c9c224512f814e092a14bc5a1052d066e0cd8130a1d343a437b512d82b606e2895c68b0d851a360a585d50d1a05ca0cdc683033544a601284b91fd9449e1118faaa24b0bc435f8665059e042c13382a4a24706a42265091814e4242890c07f223f19bc372511d8cc21a8a810d02109153dee0d480c88267070c07681331ef5429e0e790a6a237025c063511982c20b7a387c70f0e3143de04980b09fcb14540498fe4a1eb43dc1108317033a068487a51178c56431a88ac7290e0e1c5c24751138caa401a888c221203d443e359865ca1e3052c878510d82a2054c00a50f185ce43c2806c1db201940ee269804b207542160aa901e82674214099510b81021404884c66f0e79441e2d5863c8ae715cc31e510583aa195418b51038062014a880c0910a2e3f9287fc221218e06a480f50fd82960b8c0b950fb8dd20d7a28cc2e70a3143e62318641091943de110861f0c460b840d490c685eb1c7439f8f990e2e3fd412f80910a2e3fac17a820d0165044612c8110a1eb431c879c62b05c143c62ea82d0a1df073c324848e8237121408d50ed8bf61cb436846eb8dd61c72875c0f9002943a63848414a1cf012405950e5839a0124871c48f21c3421409847638c8e1d8a86fc14b21bb05cc34487190911436e7cd848ea1b306bc0a350d7822e0a9a86ac09506e9434e2f4844ea1a3021c00a43b9889e11341dc84788e530cdc2fcc5a10b3f044c20a45198baa052c17884630c82070c23d87170e321afc344872d05a20b3c0b881730bf617e47c1805d09be159406884fd0e663e9c0658725043a09a42cf85190e51433e0eb80c2a19b0464152467384aa0244186c30d0ce602c2865c0990191432604d90c784423eaa3b1d0b521421502346c5fb0d1a1d8a862c14f0bae0b42218c14f0861430e08c82a6a05340a424650c1898207f285fc14500b142f62658344a177174c21847618d9a1d8285cc1d10206062285bd09f0a81151607681708a7f151430b853ea16b070485750b3a15642c636b871f091d42be323830c8ce719cc36b50ad81363eaa855c649061942a604d9092a14f192418690a59fc61232851c73f0a8542663249098a1431b643a3509fa12e123a343c6870dad427619b835ea1373ff402a509985661b6a84bc71f0e8919d633a80b2a12b026c11090938a463eaa848c52d1f55417e28d823ea0bb1304820503b816619d42a1442f8ba610ba814c5fb20431cb438c4f958e36043c7ca50198dae1c7c835468f8d4e1a3a352c6a50d21402e0ea83189ffb00ac01681b89fdb19843474fe58162150433ac6750e8d3f86290838880a300240284fd5812602ca7e6c3d91ae53ede361864108c61c7c2454fa58a46091a362c6c50e453e5634181309f0717e425785fa82230be4088427985f609e23b4c47b1f6d1d9e17d90288ecb0bf480c419984a60662041c01d01051d7e2578fcc85df0bbc7f2475d8906417a3acc47d20b91d5e0318fa485eb0bd4810475585fa40ea3a9c25f1ff91d36177900a8dc70c6c37146af89c21aba3a1c6491fc11d061938fec8e4300847ea47158c963f62187c2ef061d086e0f0821a843f078410f421d83c20872389c1cb1f29123623d848c85330bcc14c41ef83be07ba0f6c1df03d908fe17a823e86c70c7c1b1429585e60a5211dc2f5047509ae0f1826a8db70bbc7c1430b85de0c2a184c2ef06110cbe18d832e876b0c841da443188fa10c236cc6db0db11b1636d86c48d7b1b6c35e46758db619d2345c7210d151b3639087128ce71c8433946878e421a1a003c6cd000d19be366866e8d6f1b3435b46618e2a1982336c7150cd91c0638a87008e7f1d0c3a046f98e861be2375c7430dd51c163aa87048e131d5438446e98eaa1ba2396c75f0eb91c3e3af870e8d831d7c36047298ece1ca2332c7670cc91c363b3870c8e0f1d9c38346f58ece1bd235fc7670d7d1ae63b386b88e571cfc3a646cb8e7e1b2a377c7530ddd1b263a986c88d5b1d4c35646698ea619a2355c7590d551c963ab87248caf1d5c32b46fb8eae1bea30ec7690c391ca63b2861c89331ca424c47278e4e1262392c72509311a4639684988d1f1cac24c419b8d22066a332c68f0335001e33280068cc31984003465d8cba001a32cc659000d195e32b8006a11f101c7d042cd85e20b32167c2f1059d0b4617882d0885f11f4217441188fe1042209c47f0825105623f841486eb12041ba4365863e0d921dbc321076d122e23d848a891311ec244506b839e41aa82cc2f920b10c5617b8314a06b0be481a504586524112804c1cd20113f7e3248fde9f2713847c94ff7864e3fda7fcc5791ff13fa61938fe89f7b0c6c7de4fef864e3fba7d8c2fd1f613ebe17c8fae848f0bf4123424d85fa09321c5c4870715111e241844686df0c9c1b74369864e0da21b3c32706cd) (ReplayFast.packedGroup 6 0x30d424188b10b2e21e643c88bf11c2118c47148bf88ae117447348b1986a18b431281a5035a2f7c18c818b050a0b7c2cb8483237222fc45882e511c546e68dc88e708b2166446c51b988aa114c2cc88dc94e33e845fd4a6da376123252fc69f01e1040e53891b914be120c2428a6d14de06940d691bf0a1629cc22a8c3508de11d4081808b030d46fe31b86250aad30961988bfa94bf121c52f83a718490cce1998bfa94bf121442e8485090e46fc1cb8a5ea37f12145374a71890a29bc538839b090e46fa8e0c3e507b630fc8d98c2c94e3121453851bf874a30928dec6470a2a072c1cc90a3a1460c3a8ddd0970a85428e85186d4a373121446551b781ba0f3a398c72b0e612b4e2428483019a034c0688ae915a615e41e751b58c0e11ba8d8c485090646c2549ca9315d946ce2b6903ea36303741e451af86523fe28d6c483090e139c1b34a93890a121c1ac834b15262b8c8d5c0310681466e2f4816105c1453617482e7115942f626e84b12335400e01d90bc90f321e48a6887a9f97400c1354bd79f962f5a8d2c3af08a246928d4c1691f71469e2ee8446a34b111c2168a64a347139c1b551a189e60db28cfc52f074945ee29783aca29f017c03f4fc188de055c23c4c418b4e10a25f2c61d05312f5e29984fc86c7017c26e83628cb33f040b4874f0cfa3ee2205c1ef08161962356c7030d2b19fc07942658b66453a113c22702ba0b6a0f6c1ed04ca1ab434a4bc185262f1a5b0c0d50ace0eda5abc00504d52c2e39587388d2309ac35b86908d8f032c3634aef8db20c3a573c2f905f60bdc56bc90f13da0b8c4f24acb81a20084079900304d12b0e565828118822cc413e8aef15862ed45838bc116ae2eca561caef15960a0c1408c4116622b0c56e8bcd04562d448c68b7295872b5c5618b0b04562bec8c68afe95af189c27b862f0c162b9c5b08b5715ad2d8648b82f704562d845a78b470be2080c180898896c3034c2b183e50042245c17e82f716ae2dbc101823716c245ec4aa4b6185f60bf44a84b579f822bce3a786a71f792b9e5738bd704562e048c68b5695df09f41418af317ca2f241158b65231a2e3a565cacb15de09f45e38be104562d845c5918d8602245c10182fd05ee4632565c231159609f456a4acb845a2b2c48b82fd05ee2b5c5678203046e0c044aa4c41988212cc2578add04622ff2620d19f09620a0c57982311881467e1418c00a33b003c046519b865e3f0c27e4fc187ba158c7e0519987b216128c6c23712a9461626f875e981f0d2c5bb4a9785922a5a5fcd0150d4619b48b84aa581a603ca48bc91705f60bf48128aa497d312841144aa980ba017c5a8918d17d92a961988aa5122d1a9627086a51f252a965fc9165230a2aa45fc9165154a46141a98be895530d2c1ac8aa897f32fe48c28c0f22ca0d3455a5197893614328cac0bd027e014a8c9c72b0b09464621983c6a31f017403f518d85f20bf48c5c4f300ea08a28c4c4e106c5461e17d82fd2049461617d82fd099600ec100518380a64606004808ca2ff0ddc281517d88663fa28bac03106892d0e03184e106c92cfe29a8986966b0fe47d04405880a3e82598c2f905f62cbe073857904f52cb6273850c96571cdc27d4a978002000c10f8f9f04d524b61d180c8922f18bc17c862705fa0bdc48b822b04622cb45958b3f166a24b4598828904fa2d0c3058b2f0be20b244bd89c1049e287a496c917166a08ac5958b2d04620be431c862705fa0bdc1808a9705062cbc16489b512e60944129820f108624b450e4a97966a2cb41808b3f0c5e18e431382fd05ee2d0c30585f1139e26241288253041e215c52d892d952e02f42ad4917a2ea245c4968b34a2f70abc57b51798aca03448bc826901961d242c2517985622bde0798ac7a0ee1612496cb31165a2bdc56381a303560bdc0b48301030e248248bcb2d22ea2bdc563862f05f2068c0d582fd05ee0a2413e8b35030e2d0c597816922f223c448b89010592094c595892b045a38444968b3ea2f32cd417c82fd22f208b459582c911de093c47f517996862cd4317862705fa2cfc30585f11216093c47e492d8be224b28bacb2d166a0a04597828716620a3417c82fb05ee0c048ba917922f608b459582c913c60ac409f88aca2f72cd45988b430c5e189c17d82f7167e182c2f889f9056204fc4625179966a0a04597828d168618bc17c862705ee25cc1648b2b045a2cfc8bbc60b0be226228bacac7036a068c17b8a97018602b41078822a2e714d427e517180ba020280ac2c909be40528b7c41722db12fc1a243b58ace03541da516b87fe3e828b4c5650b09459e2b69044a2cb0bec17e9135805e07e2893c51722693f861d18fe0861b191c0e5826106190f161e284208ae715dc2b945fb8baa17ea385c015013e449a37cc6210c62155a30bc0930e161c1c37c871706ea185c8ae4153812e026400a415182a605448b1c04f00290b3e0a585d5059d458632084550919457e324915ca1ef07341cb90f6a2bb07341ce848ea2a316840898298857f076c04d82bf22a23eaa8adc46302e54566746834d1d01455e0ed8310a2ab0b04188468d85ce1a328a9c117002a09bc15251518c460c5a15fc22b057d453e0928420a29b115443f45d38ba640a27ebc1c902610afe7eb90070136188c125802f03b60c4415f8056a297))) (q (ReplayFast.packedGroup 6 0x2bb62428487097212dc563cb37068e2faa552c6250c660a1c2e74a71805e015a52ec485090e2d141a38c14927f121424191b6927b0ecc615456d815614bc1d441418c4a18cc0a0856c8313121424384b9096e2cf41a38c0c8207040c146818891c71214458c13f0851100e84b8540831346cc03c81a5035a120c5908b1703122c742168403127e0f4c37fcfa11621100e58b8b2123662c74216862d234a120c2308a748207100c5908b170dfe1bec1e88283160a040c1f68b1c8dff017c3338b0d02de020400f83ff1621040e2168b608003040c2cc80008dfb120c2438ff68ddf158c4738fb88ddb02f41d3410382063092000c001025215b62428428820730fc2b683d1020515b62b6802116461ab41438bc48d5b189431982ab0b9d19de2b185848adb30fc259832f0dc21cac24284830ada30b41948ff922d22ea22b6cc3f096603de19780f18ac6000e8c986e08003238c60d80f709ba19dc5fd80f1186a1ab4616842d07a600042b68c3f0ac60edc002800306ca1bb4371456d8d5a30b40788c3511c6306c216867717f60f4c07b800116c22ea42b682851645000626e86fd0dfe1bbc370836500021b8a2b6c67717f603c461a86ad185a0f4c07b802101a615b2356c0f1186a03dc33b8bfb090a120c1948ff917520ecc591802107c203442b6c6950dc50ece1f791b081e30ecc372867f0cee2fec2b68b23004203c41e88aa48adb0ff407843b381e20f4407b867717f61b8c01083fd1645040e1f283d90ada2c8a078c0f70cee2fec27b81030c5a1894241846f08e205943568aed030a2c8c3058021238246cc3718a65185a1b941d9867f01e11ab6241847108de03dc33b8bfb0962238c60d84dd09ee017c00f8ac68cef19dc7d041418282173a33bc333185a45ac61f88e3183603dc27b862d0c4a120c1fc8c350c1210b42f78a7886670fac7d0428b890a121c8d540f781ee0a2c19983ff17f50cce14580f707a2238c60d83ed08060fec6168b23186a034c010842d06660cbc24986ad076d0cce07b828b07da30b42018b230042034c1e88694851703dc1458c3507fa0cca32fc65f0dc10cce1458c3501ee0fa45918c2d01a60a2c61a833317f6008461f80f707a21a547de433387f203da145cc2508a203dc145832b020a2fec61f83d1090a120c591840d00423ef41948ff90dca2ea433f80d101e503de242848301ee30b41948ff923620f2481f91b317522c8c005849d0ac230fc7ff8c11066630d41f18103090e0cdc52e433389063e84538846f08e22fec2f681650966161c83b872081ef19dc5768483066630fc2b188b1186a3e84237847117f617b40b2818509660f64591802111ce03da458c333187e238c8e34333987a1e5c1998c348f2f120c8da433391c6306c216879707ae0f4c1998b228f2f120c5324677987a238c60d848311622f7c61a916b17f619dc8d98c2d085a0f4c53246778cee0fb4616467797be45ac2018c3511c6306c216828b00f206b485c83d117f6007c02f831f020612142418487164605ac0698797127a03c433b83370cae3044011834097bf181c1fd8a5e91bb181c241840908dd22c661f8bdf186a22c446e91b1185a158c14584831f422fec00f84b307b20cbc370872b0b0e17b4080847291bb0ff4458d1c91646237445851c980f2442e0d281ad0906061c2384a7187a20f945384aa587d22a946164bdf987e238c60d805f23962f7c591816b010219ac33d910a97bf472c4718c1b187e017c8e48bfb09660f7c19786e50cde02040b78bdea397007400f8b2317f647264718c3f07ea30b420091c787aa306c31691a487eb0fd48d8510b803a05ac1f180f691c7238c6168b5f890a120c243836906ce003c25083ce8d2b1a5437248e38906121c4718ff715d9238e14588e3164604045af49db84ae276a5afc28b11c62c8c8d68c3d16be30d488581050206120c5ef85f502de25141d88948a21746b45af862d0c4a183a5afc8e3164646b41908c3d09e62d7c26f8bdf2216297c1e8840708122fec61f9011237b3f0c802510b8c5a1894146860a958f17b461e81652215297e241846e89e7120c243807509e60dba471c8e3235a30f2471c0eb11ba238c5fd916b166a30fc27b80790c5a18940d281ad186a062430485ef1275238e00e80d306420f6c52f901091bb05a45ef456da36230b2145c483051615b42f6847502ca11bc458c3d107fa0fe41f483fb16462fec6168c3f004212cc0698563158e03c22b6c56d11620a2c316862511a60fec305456d91620a2c081862d0c4a120c23788cd11920ec4616903f0ada182a46bc39511a122c6458828b090623744718607187e3e8c1fe8bfb2362235c1ec8c2c91bb22c414583fd020646c446483b1185922c64698b230516181c61f88b11f422fec1f288c891630f4461f828b11620fe45fd48b1890a120c01084b31f7a1b94370867f0e5603cc2c380cd01a615841e78c2c90f309848de428b91ba30d424191bf10f222c40d281ad0516062a46ed1c7164630fc61a8483237e21e408391b117be30b42f983d511b9471e61a8483237e21e40d281ad01d6062a8e2c485090646ba8e1c4850906121c19f8341093600241b751bf8c5a18942cb860ca37303cc473d0770b0d22fe083818a9163189445888bf0c5a183245fcc35117e233c470c45511a522fe24188cc9163) (q (ReplayFast.packedGroup 6 0x7c1974bd589623eca5e9c65506310f162d583c4859f0b9c1674bad838643e25d4c31b20211abe0f086ae8db7192436d43f787ee459a5c6c09d1fc12df60ce81a9018d2de64c5839713252dc602e84df04392dae219836c96cf00c48154b598442466a5aac06900ca3eaa5a4c00f017e060c0464b3f809a0ac47eb4b398c6218ac2bd9056966f138c2534b3389860d0a591c03503712bb6576886107262982576c39d071e2162563cac7073a0e6c4314ac790c20e7c53d4ab987be0f946e64aab95da2aac563835315712aae5768aab19ba0d3c6714aed96462b1c5768ab896472aac66c4aed958e0d6c79b4ad1857207ea55ccab91e912b1e1ab8359069a3d8a55cc35b06a23cf2555caab19ee0d2c6744aab86aa0d246764aa586b20d347054a99890e02740dc478b8f16129a549c525094d02c612c8091074202c480442ef8c920bba21dc07308760db23aec1d70eba458c241912c951f194c83c470f8eb21c3c2444a77838243f246ed06b04ba1c8c36c8fde86e70dcc53147ab983e13cc5b346ed8aca09a231dc4870dd906268b584cf07da03ac53b818911ba18ec3d58bf494ef0d2c31d48dd8c760cc41a58b368f571eac1a98aa68f570ebc31b81b3035a18cc017828905060a94074904d0e1607e231dc3310f5618ec1ac88dc93b70b0c21447ab890a121c56346ada31e2d5231dc28b167200bc35681b30c4a0694319828905061eac18c82a517a62de40fc863b036e18942678211060209241168c1321022cfa356c28b0d5a276c3d546ad899e1ab252ec3db065d29560a280569337269c1c7899a93b72ce40a28a70927f061423848e3890a166421448dd890a121c555834715311eae242848717720d1c599473183c208dc35746ff86021eaa352ca9315c10fb61f68bfa8d1f08c4592457f963a46bc582456d8b0a1cc426a43f1830a120c1fe847087db0fb41f88185090611c41fe83ec87eb182c23a43f187da005c5628a93211e2b821f6c62d0c4a0fb430783f107da0fd4146856d188630ec2fa8be68adb15b42f785f317c515b661b842d8be22f6a1fac3f107da005c00086370c5a18940d281ad0aae10b42b683f515d630dc1158535062e2f6c5ae82e114b628cc18082c9164515b631b81b70c4a06942418a8f0a6a2bc411583171f56276c52a43f5885a1214241857f0a6a2bc4603822b0dfa2f8c5b18c1d0ada078418f83291ff20fd449f8bad17fe158416484ad0d4915fe2418a76885b120c2438ad1171a2e1c11584a916e22d242168ff716f910b626f8fb300c61ccc7d38fa91f260d94164842d16d647145c1456d983a10b461743f196420fb459280010c6e18b431284830c1e2c042ab853514ed0fb600b83b304622b121d9c28d154906261f691b2828303542b3869082070b243484017820646b408184f300022ae4254801717be2bf40f084df028206241e883e907f60fe458e8b2916220c84347414180022ae400b810309e62bf40a0818998221bfa0a0cb2109be2f7c25483d102822ca41f683ff163a2c4419090110dbe1cdc8b98b008283137c0f08c170bde2c441f58b1d064230fa03dc3f12365005e0008ab902063e8c0a080170312309446e8bf4802f309425484f30906121c0c48b5315da2fd40f0805d09be0ff41908bd517ae199c3998bf111c611bc2388aa70bda059400b84fb0ada01ea0c4c3fd11c60d2c1ac91c3155505067d18001095213cc0a08b5d16a60c6c1d98b5907a64044370872b0afe158c0c4457f89e60a345b341898bde15fa0a0c1e11f46000425484f30766062452e8ba917ea0c845ea873302822dd25d4c0011f460ecc0c48a5d095230d47dc828d1862159c5d44a5d800212e425b828d14b93ee600f831b09be078439387251f9219a436e917108ca40420c4c4df03c212a47dc831b182e062461583d90d1f158c34790109f73137c0f084a917ea2bb45fb83210bde30fe2b18fc8986b0a3461d4c1786360f7c8c28fc320212ae6000810315722c920f6c23703d9301e2428487097212dc6034ab9a386304c1a9834b15722ffc20088e2982330441a58b1497ab137c39288dd8ace158c5cd8285180505065ff8b5309be45ca081c10317f6050400f8017211e2a9c1d4c3fd11c505060818bfb075215f41fe8140880f035413543a997f6040c00086370c4a0ea42ab908f11ba307c601805f095a142c241846f08ea0f440b2832f223e02021d4c10317f6101c20483a911ba307a1d4c3a9211e237460143a9800223745578001095a017c243814107520f440559121065d10261468c42880f2fec081800117aa305c1e884070812307c5c88c030a6a42f260bcc17186a0a345c84c3589ba017c254848322e61cec3368c3e982f0a3460f4bd5800212a40818bfb184a30d47dc8c1716fa14d47d08bef07b20cbc36f8737092217c45ea4fb9800212a426e8fb90cde1cf4802917316e13ee602f8483187f020461ec16508e130d608183fd17f530b62b185f12065301e609834716812abe1ac834b06aa301c1458aae984b0fcc8d84c1b839e192480c830e97f72fec1988b11069600025fdcbfb06622c425fdcb1518220002081c00102060cc45888bfb162a3046145835915292fee1a58b1097bf121424384b9096e2be41a38b14978b000c1974ba985022ec25cac3970126436a081c10315492c8e14082871729) (ReplayFast.packedGroup 6 0x39de1a883571ced492e3158623046249262cb860aa48f0cc48ac50dd83864372922c2531129490e52b82531395490612e824f113643f44ee523fa4763d8c91e825711d60b8c4a9523d92f20b8c47d523b934e095c4ae5239a472328c74c83591cf548e691c835506b6327291ccca906ae3a0291bc421085145668ac8ca9193e0d2c64e5159a2b20d4c1ac8e768b2718ac311860b0b26415a4bbc98511f20b8c4bb4a6d8c8a29b291ac5251fd2481a919ceef19860d64780522da45a334c6648355199948b6916835b06b23c4a916cf1906ae3ca2073c57901cd47861a68e86a393395472b834d193114ce21491e108e10dce29983729ff318e431b8631085211c49168ff9239147ce8f992251d020d2474651f39cf63a1c1a58e9890af215c8f951bb8c8a46ea918ca3f073628f286fc1c321bd48be22b8a64a45b069c2148471086e1082915d1b106aa0d3c77650b78c8a072485b51f3a40247ca914c0e1079105de31c863702ed371e6e383d91b51489e3158623051218328ecc62b0c6247627e6c647061d150632385408b3718ac311859a9af33f346bc5225869e0d5473b50b1a1623f7a911c645216d100e2018488a1e3073c859c64921652476311863110f7165c2e7453d8c8e14f485090ae90af48040e381c110f515ee2bd82e505d224722bdca3105c6253206ec0dd0af51b165d686c521e1205640a885680db18e431b84ed04521bac03681b883df00a40f74843820e063a2a2c4650a89205640a881705ce210a2fdc5fb21e1205617282e910294886271850ca43f073c24745f78e5a17da52cca59002947d631591f520ad1a3629b868c81cf039c1e6521d820240e290dc3931469477e315863104da477c16f5219874228fa19dc33b0079101e2b28406a42f03f40c352158fc60e3c3ed51c98c5618c48e451c3a386233a810c4632041484e13682269e6f055479b82de94b318e431b80df21f51bae03891fe86bf1bac1af4a1b9252286c1738a58a423115c51d520da41a24ec907c2e5123148368b882e31451482e06e8108a41318ac31184671fb10a5608682949e573cac29a8f28a40f02741c24591813200f21e0c62b0c620f042c8520587b642f2901c39b13a6095c51e5201839e070c0e48874a3ff13b411451fd95320e928fdc1d30116030a8fcca570392230a874c4c3067d3ee60cf8fb882430264090803c948b29144e6809521d147de52d892b05ce28728fac5931c2147ce46081bd125147c611982df045147be3158631094a15ec1e08014a3db13ac1b550e9948a294487489f6a3d702741d251e980ce01940dc51e7828a0c625bccb791049479601a8342a3c711847b1468b822a1a2c00a51e1878610827bdc19d1ef5477e0d382a4a3bb28f41c78a34a3b7004c06e8b38a3ab003c084517387f60fa459c417181da119432081708eb7067c8ea45fb8eb617ea2c8c5910af52f9e231917317cd382e2918e0aa3b3164c2bd50118986404235ec38f066e1af424744bd897a136235ec6bd21a9459e04a838f21d11a2e07d814688270adc209412f81da071c17484650e9a1b4c36b86830d1604ba2cdc59b22cd1b1e36382eca23309d488c51d7854a0a8c09081fca3ab06bc063414183c605020b8c1bd09161c6c38c86830d1204be0b8812ea3a718ac311860aa2570b3c173814b22552a4e2948a92a3a309d416f503582aa40d28e7c2890c15111e1de8446a39b0ca42bc84a6a19b09c415242978b42044c31586310e121aec14b441384e2433214bc413052e0ebc133857aa39746a42ac51c9889e069c2104b3f821a2cfa843c1c9021a421a8e3c09521d3044c87451c3871e231a810d0210bf547061c7898aa1d30cdc2d090e8a36f0fa42274e05954a38128dac10d21c7190487151b19e023be41a58eeea35314841d35087a10e12228d2c44f07d211e28c9c113082525ae086810f12d546160e481c5105145ce7f9848a8c3b0bcc2d0861d22a143a687483749f9f3f3c098517188c60ba47b1516788da18328adc1c92201429632490a50db544b6322848ea2430e3c7f051018c8a14ec24750fd8c92438a87dc0e3037143e6322839b21c53c2e2fa85f11e153da60b081590799049609282a69a07340c7ae834d1ed1064e1d280c482ef03841e6417582ea064c0bb4171832a05c2872d0b9007614b45994df39be6331c1038c789be7084c1028df2a1b700b421050b9807607f284bca4b1fc22a0a83cccf11a0a0d2c6734f498072107c1a24dc3934e3d244c345398a72370a83bcdab1572374a29cc5390a6e37426e1cdc30a6a3702835c02f005a0aa2819c10d21c5406688f8ba8a0230df401d83429fff43ec37b4ff9883606e2375c6eb091d3f9619b84149fc7073c1c68f489fc3073c7a44fb9835e030a7d9c35306b23cfa7b1d06b1fc61b6a7a4c64921621b6a79ec1db06310f3e07083ce9e6f09fc0c34e158062409a705c52d074933de70a82051a0933b61be83a499c7026c122453b8e3a1cfc29d4cd9833a06a40614c3f83a6061a61ac3791fdd30962b280d104d5001607a80050101305e0e980c298230344376414186420502377c3dd0ddd301e12c910084f3129413c470f88a61c3a52ec02114b9196625786588ba711542e946178726185a5fdc3991fc92f9e0e1915a8ce7072c3394be3873a4392058c1cd01612f7e00e91a897af)))) (q (q (ReplayFast.packedGroup 6 0xe6c85845a38b4a168c2534d558c96165c6aa507b8ca641ea838c65120e2168c2c585cea1870af486145bfa29e16fc1b1523b84c23f3284fd09f1fd544e60e29138a45725d412e8a26a1f3013487c522785820c4a905c645039a0e84247498789661c842b288e692bf482c4af882b04aa261a90bc4c70c79482e905826104ae2072905c95504b2208a904d003049614b48744f7d87a60f7c7be4f39802a027c017824a9b6336c47b283e11e71480e73d8e9707c235da528ca511ebd47f624e91e493b3276473f8ea907ca35ea1ccc055005600c41c4430d87320c3201ac345006a1a6a8fcc03100a9329e73f8359194d303e5b98c0f1711476673f8e9f07b635ea8e7c1a10352022c90b8152a37713bc1b351b18c56187c2ab515b9f1a39aa88cc5970c2144060e790b0a1cb18ac30f855aa1b7135c2ed41898312000286ac6510ab9433625f84d8a17323ac47d825711e123be17288eea16f3f0461f84789ae305ac0b78d70a0a30acc15688a69427248c50982e7148d4116478898905ce25ca4a7c2e5129d286e2bd8a1aa077090c5774ff98c8a190452d4a8b95162a4422e894a934b26944d4845d11f123de23088f69d173a94745834b1cfd3e2e269853e9d23080c1088dfc9d1b075c0808151030d39868d8922b1dea0d2477e4e0f840608447074659803a1962710c18524a1370e2d690cc9af317a488c4ced8a364352209c5ad082504962d98124986b132c85c43c589d630d208fc11f07891a460f1869098bb0e7c81d407780ee24763158623134e492203bc077123931367308e550696395a59bc03121b5298e8dd912c948b131487249b386fa2cca4d3c547097925be12e825712ad1ff605e855880ef01dc8e747698016015a03bc50b00ee473a2cdc2170d321b4a299c53311e5150651f8a2705c624e2299c97505c625f2270c7f90ffa0ec43fa42f398ba3e2c1c78a6282ef00c45994103a08a11ac9054077851201dc0a282ab04fa0a1c9138057045a18ac16e8077005e338c318906b005a00c404c800b001a2cd4228900d228212f427b803f0c7218dc28781030b3648241f4842302c647647fe8a93018247cc62685410ed214cc2708a44820718ac16e8ce300ee2cd4228900d228212f427184f7007e143c318842908422dac17981d308d640740bb838d0ac21504081876909c225bc46189f723f20434870848892df093c92089b3021a226a270c4d304a609748ad88948207040c2698a7b05de28fa081cead1afa39c47108de31d1a3a447408e4d03c20c7425d84e10966034408145418a8222444b7810d134e43e487e898685e72cd4228900d097a13dc2878b3710ae481c8f98c4d05e61da42998a3f09a6440262ecf8b14f5313691892031336275612789d4966f01dc05c80c119da0e941bc8ff88d0f0d241aa8f22861304c4343830895df00bc78249b987ba34f2482c9b9138e0b8c4824ad192a623ac171895494a33df41ed8dd29417493c6bc9050933749944cd49d993b236041ef8d7293b30f8c1f08e849253093c12e89d880ef492c03b89dd123a492c03b8929239d27762a580c49253152406242a984fa0aa203bd24b00ee075c31c8aee8a67093c12e8f6312120b8c4df44038136030a14bc2e3144901de3158623249212f448e862b0c46165c30684bd00ee403492582ab057249641c683a50a5a14a44bb85330b36108c1f483fd052e1f9459b827d23b10a5e42b862b0c46183422884f70a1e100c14b89dd0e8e230449484d3009a31324eec9dd141623944a581e7009a317214bc4f70a1e306c24483c10e3627dc5288297166d14ce2cb9259074a14a404e852d19da18ac311860d201a492c3188ad10fca3ee48fd8533166d2b4692c8fa119da12f48ac4977898a07ea3ecc10f13e51f5e4fb82b111851da6921824f04ba27722c8c7d305c61e72201c4030fae1d1c40044039836488c3ec43c18c8a100a03bd24b0c72370c25e891d2496473c66c863915de068411680c5074a0de403b85290a5a06ec1438c3f19da0e3413e90591f72489c22884f705564034287863112ee2b443f28591152600541e0853285e7215c4bb90b7247e25bc4aa88f1130e25cc4c2897f05e60434322814b012a1da285bc88f10e2221444182e31fc1370e0eb8aef818a33647dc91fc934f48ec4c248919122221412b888092df25944a8825712dd1d1e92e8fcc8a83370c4c289a7111e150432381c715de1d1a6e1c2ef110a42dc4c3453b8c8a14ec24649779b8625dc9118c1b130d48f691e8986a4d73264730820d1bb1315e02688c2988f315c1058c46a4d3221c4be82af12cd473e3158623239d499e4be82ef132549964c98395131542be92e90aea4c7073c0e188f0a4c3398472a83591931497e0268130a4b70f7c1974dc3a4b6370a7b5c359069a3daa92ed0a10a8146260319188a4b7496c91188f8a4b7488c3b18984a4b3492c06248f788a623da7f6c0291fd9495e08a905aa4ab25644c082571341365600d90bc9b27364c6cb83d91b29494e39586a09e0b13140fe43ef87de482a77bcef707ca0f6c7824ef79dee0f747784cb58ac6159465a4c6da4a6319463683d918e9494e92983e507b633f2929cce707ba337a928c3f32415493e82883dd07ca39f273bc5630b0d327e64f8e7b1cee327264fd1e11cee0d2464f51e1a3c2328a926c3e52179) (q (ReplayFast.packedGroup 6 0x13a4856491fa3ee253c48f82e91465253e171894e90c7097412d88629f9f212c8d9897c8b3f16840878fcf0b3d3e360d086231f55268639b84908b17162c253486990d2268412d8a4a9e57097c1308980938f3e3479549299252271c1298a4a90ab1944942483390660944127884e9067271c12d8832906f128487d47538ea6215441b51b384be28fa418c25b049e20c24e6c1a104952156128824f10a920de41b825b13990dae04e809706d537be1038dee82cf02248ea40cf82ce033c07a48bb97fa22ea8d6c6210c6215725abc2c916ae087a1a3cc35047a42447df8346a2ef181c28651558136092a8a4c09d0a420e8c34d5107873644b438d86e9220d427e26986450736427a883c39b229143ee1128764a16b13bc21c836c9f930ddc9244ef7a34242441b44dd980de0dec1b44d9383fe40940198faa9ae310cc1e64d1f8b86282a61dc5a921851d1e15782570e8d1a4e28086931f2505ce0a582e702e52f5e1ef8bd683b307648f34c37890a441a554c4f7155130ae2b9827a95ef158c0698af69847385c72182c91ca5306612e90b091af233c46b88c6981b069c16f430d81260c32360c2e3216a052c3604c0185822fda5fec653244d2fde32a831297e7178c8e841db83b645525f6c6551e792f6e4bb90250ab92f3621a83c6976b3bdc6c94ba581ce09925ccc7d500291e1e3c3801484d303541344aef8c622bbc1534b8789ce0db2557c24f155d2dce78c8f13069e3c3a4eac629084125be4b7897d1386094c51f496f92de27544ca4b51896212b42598f8096430bec08e90fb161f16a41524aeb84de0a8256ed10d030d2b4682b855683d32b745688ac317322dcc0f48aeb16a20be417e8bcd0592254a56ecad115862e645b981e915d62d445908bfd122e18bc17c862705fa080c5da8bcd05120b24600860b0be22702568c1e916422aa603c823283d32c845fe862f0c4e0bf411581e915522f34568828d1802182c2f8896095a30be40d181ab05fa0bdc0c38ad0955307a41158add16422ff45b989170c5e189c0d181ab05fa080c5da8287179a2c3c0c3828902d2300430585f1121507a65b9891705f60bdc0f4824f03d7079c4f641e996422ff41158add15522dcc317862705ee07a412c8255179a07ac39d866d16ba2c3c146917718012d7600e8169010107ae5908bfd04560bf417c918b17da13745e681a303560bdc8028491180217b41468187208907a65908bfd04562b745e681eb03d22e6232bc73d200907ae17c82fb165e0a0c1408bf31802196458741e996ba2f3417e82f923162fb45908bfd09ba0c7c48b81df0c5e189c17d81e9051a300430585650be23f240f5897083d32f3417e82f923162fb45908bfd04562b7455484dd063e2dcc48b81df034606ac17d82f7161e061c00e80d102d2453c333866f0cae1cf40f484fd04ae24325aecbcd04562b745908bfd16e6068c0d582f7095e30041468289161e061c5da8169060223c259ec2e714212c865e68b73034606ac17e82f7045a08c45a88aeb15ba2c845cc8281161e061c0b48901060209f45da4b2195ba245c17c81a303560bec17e82c9135a0a4c5da8287161e061c0b488fe95d7245c11b8b509023071c0e588109567146c8e34aaf855a079c6ec493d89be1402482cd711a1205b468f4679926229ac2318a66885b10b41c68aaf06622fda216c42d184507860f0805d0cad10b61988bf7120a24f45598c1909e61bf45ae8aeb00ba46b461b84b11752137c33c86df16421cdc1468501085a30ea559c33117ee24f44828ab315d6017c33c8b21051a30ec259928b00062f5a33cc93d174a2f6c0b480f50cf219a4040493d87a224f461d828d23662c841ed8c2a95670cc45fb8b8716422cf455983d107b646cc6154ab3920a0cc45fb91bd181a2aca8dec33117ee121c05e8231075630dc29790bc967b24141988b3d17ed2e1e482833117ee0a3459ecc3b17b612cc49e8231186e13748de832e920b0cc45fb86370c5a06dc31281a5035a006c00f802115662bac59080bd051a0a1c1408b87063208ac92e805918762f6c16f8b5d1f562cf40828101127a08dc4824fed83be3fb2946c485090e0cfa49ec3e507b224f45904c0d890a121c1ac834d00020cfc6064aaf890e308c557834906ae00046068e15156539de1ec8bd71c1239da5d2c0d301a22e92945c5650ac62e965d291c518553b4e06983dd076f158c1db4d919da636441ec8d8a9da70f941ed8ed2a51330d405392488eb311643ac458d8b1a129a943c1d301160632942d0570ab940768e7901c867f12fc19f45e982c217a416f5283897e45d2876c7331f89057e876830a82b7057c0ad8014a2470e0c1c2862b2245434e0b090d2a50317842f284a6a4ff02741c4527d80e60db293dc6e11f7949e620b83e908662dac25083c6a4ef00c402b527580160422939c42500ad09a62b38268a4e3193c189526f89ba0d92936c645091949962f884af09f542960e790a4a4bb00bc02a525985f616a431e52518a0e129a8d0c0752341492601d9248a49f135c2534f878b4e173a100cf870401492e7168e3506a63232924c4cb0685490e0ff8fb08ae315d42b8863c8b5716ac31e85750841479681384bf23ca00ec7d8456b898207fa2b4c56b0ad218f2920c0fd013d3f463288fd0a0bf025482f523f8a161562858c647039e) (ReplayFast.packedGroup 6 0x11ee20a8427032a1bfc23092ba88070e340ca841503ae109c155801109460c8c1928327065211ec8ac8fb90806170c2a782330452487486992bd08f21e6495d87dc88f74afc324921f0e361ba40ca8325171a10542138329084a0034191803f205611ec26785c314161fa484e87f088f71054328842708f64abc85b447b882a109c0ca8323064a3a2c48286fe882b2e6495f4307871a481c9534305832a0c8c1928329194a3a241a68e7c859b015c8ac419585563cec16692c5094a1f8423d8307060a0aac7b283270652096c3be87af084a109c1c9809318ba1ecc3db87b10c2e33ec24787a30e2e16a437a83750c36186420a8411032a0ec48928f16859b0b343b944a58f260b36183830505fe4b1495182cd06be109425287b30f5e1edc35e87a0894b0b3483792c506be30ec127900886bf1df4127877e859b0bfc9518307060a4b1425284a3093e0c9419482cd0efa1e243c68211041e0ab41c7835f0f020cdc3c542cd85fe4a8c90a82ab25a60b348568ce30c62188c82685cf050641b2166c2ab05fe4b4c951842503ae109c04d82fd060e0c147b2821904423c9c3d987af0f6e1ec43d2848f0e1e1c6c38b87b50e121afc24187290f4641b408c8267037205241664f2783ae0aac7b2800d06460c9c194821104ba08ac11680c31a6e3cbc78c8f271e6640ac00f92051b394b4e17f92a3242a127c26c90a9099e075c212809b05fe4a8c18383050456030c01f87e30fb60d7a88ac7cf100244543fc478b84ca1e2a968c325064e0e341c8839b240e1fb2967cf87085121ee325887aa59b01243b652cb8976034c7f652c98c56183271dc3591c753e6e7cd871297330bfc5cc52c78fc21eba962d2bf05661eb2961c5a9054d4b06320848aa57f0aac79d52bd8bbe384295dc32306523aa474f83d91cfd36ce314860c8fcf36cc3f352b98a16155a95bc26104ba1db295acdc507b23692959c07722a94ac632692af8a164ab603b8556a5570e9c73052a9a2261f52953c38f07361fba898c325064e44c28ccc1d30116100a35ec51b0d792bbe19283270fc245249038aef23313fae2698feaa54b093c82752a3864a1f845c687e49fd70e6c7f5529d8caa402a831c2e720c5490e25586eea34f0b6c16e819d0c3e0c622fbc5f70e31200e3248643100503562b380d4a3330c941939195874a0eb4898c09d071533b619b8ceca1db191c12b85428a770e5428a853aa05b06b431e47518966159413486b70ea246627cfc5a90545035606a8f93859209ac7cf8f92a0130ab43de4f8b82aa0b6a3efc6af1f4e43b23edc7df066e1f6a17aca8f0fa9044608883a105e92f9e3208be69ecf01dc8564f6586023cee3ea86538ca60c4a62ec7b3066e1eba606c26d05460a843148c0c973340b43d641ef897607ba3fdc6290c151e7e1928327253d1e663cc87fb0f3d1f56009800d00222e6215ac2b5057e1f52240c25f0126145462e447b88f612043f64f178f4a434c3da4bd382ca11d218acf9b20110ad63ea82c1062a0ad4006849f17a6068492143158fc20034191849f064a0eac02a84d9155507560ea83148ff71fec40147ff8f6a115c3db43178c3e0c5a3fdc4570ffd19d67c5804b0ce91e6e1938329234d1e663cc845d08c61fea3ccc79b08aa1e626d9c46508c61fca6d8c22104651f8629687e099f70cdc30b87288fc30c9419380a707151e4e3c9825b049e1dba3c9c76d04aa1e8237fc7dd0f26441437f84292262040494e81a91c0636c23e3c32506521f1c1a58f6507b636ca3e3cf7907b6373237fc7e30fc20c941948265084a169c21081a7033e3e440c580eb0dfe170c192832319f62aac1c687c69e0f3c1c1ac8cc48f8f004c00680110f8e1e1c3ea82af210d380e19283270a420e2a67dc00d0116014a37fc00d06460c9419486ff19f63d9c1a6902b0ce11bfe19183291e2e3dc43388f3b0b9a41347798e031cfe082437f4f71801a015a67dc00d064a0ca41ec8f6506920d347b8919519f54a8611885568fc31f8c89884530fc14a7e29083829b630c8c19283290fc21f6c3ef83b1066e36c2898c15722613cee19183251eae33841a98f3a8ba7073c17285d29f0b029c7c2529d83a204040c5529b84da2c3a73bc4b31ced4a6624e84d715a14a5e2d482a320e6475a945c575078d0ad615a8bf696674a2c4c94a83847a44ba4d2c1d1227d21869448faa8a33218412d8a3c82ef25cc4c4851911e1046e08d817691ef2a0c4ca44c791ee269208dc03123f2026c08d912f1666092a08dc2fd0062015c8fc809b2412075c08d8325249208f484884c7056e01c48a9443f8c7a10fc94852958c0a180431e45fb85ce17ea949c2b9161d05de018817700a920c641889c304a2212a0ecc65503b14a462b883cc950f2a1c412495d92ba09544c2528f84aa254a945c8f322e2265a2d9c3a30ab1131e26385b322e93ffe7ff8ceca50b093c939c9b1167e225a0bbc03102ee015a913c463038640a20bbc17723ef2a3c4b751e7898e169c8ba51d1886a17aa0bbc177074646f20bbc03123a219440bb855d097e49cc8ba51d1806225bc5478056a38f10fc20651bd806249cc8d551b383ce245a0bbc52102ed43ee27184e50c792a1e4be825512ad27364e68316950714bc7e782611049292e12e884e89d3405c25384e91f55250e4a18a4b150645c4543494f89c6))) (q (q (ReplayFast.packedGroup 6 0x7b601384bb040a07b2270c5a50999129629084a38ca217342ae449f801a178c2f3924e889f32d465d856719f90d7e25d8fec8653116c232846115190c9e4828d24864b070c0e081bf10a50c8e3a9895e860f113c22485dd08f10c164cf88f5130245c44d142f590d23cac5258826859b3f3c43188f6856b191c851419598f637dc1a68df48217042c66483531e31042e1a6834b19a500363f1800d17fa1f52006c10b001a4adc166410b801a042c0ca825d0599042e085819583b61f52085c2cd02164b1c00682ff0a5e1f92085c371056a003429781950646127c19283a502163dc416184d91cc10b3600681952161042e0858304856b00341cd839f25a21de2085c19506460c9401f8aab0b9a13841a68eee816707341d08c0680270d4c77640118ca24202006c51b0022128c059810b056a1dec006849f03fe0654191832509b2076c3ea87e52546026c3f7824b0c62188c16680131cc2173c212838d0b2e200440181cf22290b360068a550022128c059851b02160ad4006849f03fe1dec0ed87e519c64a8c1158192856b003424f81ff059a1dc415a8543001a01541d38304859b1944006849f03fe06541928b8d20ce401c3ea824f0f7a1f043e281cf0c920e3c24790330e360d7c38484250e521f0a15ac195056a1f543b78a8f03ce410c1608c7882170b3428d80b3094600340088323064a0bd408580550ed5042e006849f03fe0c945c6906702161f3418387c882170c9c0f3810a864f1f143e08307871e1642085c30702161f12183c19506460c942c88fdf0da61a6491282168217065419283290fda417c35486830d7645443fb84250b4e10843c6810b038e04c217ac7d5056a003424f81ff06460c9417a877100aa1dbc30c81e70b9a31fc642834b18f90bd6328800d06460c9479e84a500ae1c4a166c51b0ef60b3417a8801064a0c9c1838590859b127c26c800d06460c94166476b8c321c4e2e691588c33065464c451b801a02ac02a80b306460c9428d85cd22b2096c16087d48a37128c00680ab00aa02cc24f819506460c9465f8cc10696331c26c91c904b62fdc3ea4305832a0c8c1928aab0b9a32fc1828cc08167128c0068011093e07fc3dc87a30a361db4059838d07261e7c3d740b38e2602cc3be86190f6d02ce0ca810d227207143428f9901663f540478e030f5d1c4e0ca87130efa043489c81c50d061c6c3db819521c643f424487bb0faa1144846879b0ffe1e42389c425151e1ecc3db87d519f6150c3d7451ba0ce1e8428d877d021a0c945c687af032a1edc1c790fd2551146e1928b8d0f5e146c21287b322ce1eda251c4a30f591bfe28d91668c330bd42c8c1950579128e25180110586003424f81ff064a00fc0ca83230b2208148e444a58ca20b1479e44a3801a004424f81ff0946129400990670c3216460ca8323064a37b41a68dea894b128c2e6800d0022127c0ff8323064a129483385910c331eb4026877f03ce1e022c8ce05154a0d4c6ff44a58f1e01343dc401185720042251c4a3094a1df22a1c3270fc245243c944a3809a4b3215ec6492201004615e801100271ee43c78195001a0c8c24f832500ae1364026847b197d004679d82bd064a0ca4132801109464b0c83787e100251296025876a894706bc701832506520994009d043032a0c9400984a30efa1db462e84a489470654192825b0eee1dac25187748027410c0ca8323064a4722008c2bd001a015c1928b8d065209940ca8013001a00443d687db0f0e0134660450f809a43f2251c04d094513860ca8323064a3bb41ab8ef8894b012466044a3866e330223dccc10696331a201c34d06b23bf2182c34919850af617a8305187641bc21382bd0232079419482fb032a003419184150806050c02a809b0fba2ed42e181890b2e06e47e086ff0fce1f1c7794403882a30ec8378427057a046417a905b20721f840ca8323064a0ca494d8403176a170c9554403832a100a20ac28120d9100e3f987e90f2a1f441719120860b0c1415e832506520994201819506460c941948427027e1fd42708bb51df63bc42e1834b1e05100e193832921a61f4c400840305ca0b8c4028d550f39100e0ca8325064e3f847b1838d254e1144891430582320af40ca842710021fd490e830523c61e72182c119057a4a6c90e8590832b1f8c2018415084e0ca421292bf032a0c8c19283270c9211ec2529159060a327c267838d243e1c7439f84a3226202748fd850f0a861fd4270879d21a638043e944a3832a0c8c19284a50946327a252c403093e136420a813908f64afc324819505560c8c19291f3071a487c38e873f094a44c4577850f0c32150c26987ac8c33100c95f87b9055a1f3a252c19506460c948f984a388060eb223dd2bf0c92100c20a8425032a4a9c90f871d0e7e11ec3fc87eb0a2a150c26987b288f71054213819506460c94194847b0fd2128c64f91f3027e347a251c403074911ee0ca8403254e0c9419b83a51d0d100e20a8427065210940ca8323064a100c3cf8c9f23e604fc2e18a0b0fe61fa43f88337071e3a1a201c38d08060e9c3f092bf0fc6192490f871d1f324afc3b987bf0e26012c3d644038fc610541c68427257e06541558323064a073c8598403011602f48ac85c308f61ec43ca82ad05c61f2c3e88119253511ee20a842708f611e423885dd1c21) (ReplayFast.packedGroup 6 0xc6c09681b3090a18cc241848707ca0f644708ac5163a06b48e2903f0792078c15284a1019a003c82e836f15f22c5c014829300be1bb218cc189090e04b470a81df15c6007c1d383a5015614bc2a78c13175242f43728c050cde13cc35641a5805e43020c4c18908aa2cd42164189834a077c570828b162206246018455085a442c1f48bf506321d3c33e8bdf179d0c660d2828b08aa10b40ef910b07a20c640c48c0310aa161218cc1a5090e0e940c48c03095612bc000854f17fd0a2e0968455075210b20d2cbf1034a121c17941a597e218dc31281a5090e2dd42ae85cd176e0c648ee8301179d07be24e84d88313170c202818915c21bf45f7812d08aa10b431b8625090e000452c879705162ffc5f581df17e215541b941df8c7604b20c4c40503be170c00b801d0311077e02f805d12bd062622a842d00f610145fa80d3025a0a2c5f585c3031200a42e28bb70002082c0ef83210cc21a5c0f7829305062e6a1f8c45507e210b21fcc0ab074d06b624284830afd04b635281ad025a1bbc54f8455085a189431983f90b9e2edc946834d177104b637783d10d4a06b422a842d0c4a18cc52f83f907d20ff452185cf251a04b41078b91111229945884889841e2dd410784b30fe62e0a096c6a50c6606b431285cf251a1bbc0968455085a0ff41fc8a4307d2238c1e88485090e22344448a4b066e2c546048beb09662bda096c6ef08aa10b41fe83f914be04b41f68b11251a29961a68b1494bf1a945608455085a1bbc1f48ab10ac60fe455384b307fa290c1e88bc491c71bbc0d68455085a0ff482346ef88aa10b4242848311c61bbc21448e3835a06cc24281a5028e10a2377c10108e11a9635285c300011a960d684cf076606940d9814711c506b635281ad0b9a0fb4000828708aa10b43168625166a0a245218bff179e182c60184a90be21154216848308ea11bc0b283e90dde2fd2352c5cd00020fb40d682890c4a18b430586a508aa10b41f48a5f01a60d645584a5f800212b41f680210c4a18b4144860b0d4a0f4419786e50cfe1154216848317a603d2352c45514be10b20d6c5cd07da00041438455085a08c459a86a5035a29941fd83e906b22a8c5608ab117be1a7c5274a65850e08c422a910b085906b60d281ad030e000452186a5179e05a422a842d0906442c23a83fb07d217b4601924317e929763f184a694b311541fd842c949f12b452e440588aa10142164a4b9582300c1a68c148007159425980031f79290e521802100362a52521cb1100322a9a4afcbef09e62d4a496c587092e40123efc2370fbd249e2568021065d22fe7de80210d2921ce2428483019a034c1e48c3088bb15842b18565207e2e8222ac45508a206940d68873117e1172439c62d0c4a3f6222ac87308a9248e15789fc91ef484449048e1961217341f648cd8012015222ac48308aa29d453e845914cd21ce22891be88ab115422f845314f11156535845514c921a647088cc88bb120c22b8a7d14ea117449b445788ae24ec22a893488af115c2318a7890c7218c230922e90c724d4229893090ab158c2b28bf5238a2e6a41bc439238d20463208be2900b453443982e510e9200e2d0919290030b947b147ff828a31323fcc58f094d1fde326850b0f42156a3fac565095e17c426f85870e923e9c0658b568fe704b457b47f189660f7c2f7865f0dc51bc61b186f11f8d1fbe08683088fdb145c15a47eb80722c8a3f4c1d12096061a3f3c54f07491f9605280148fc7130425f803d00291f8624f87c502c51f763e282d902c51f6e2ee860a8fab119453e47d39486272c4fa8ab3149d1f46480890d12462acc49347cf8c62188c2e747cd89821362261c4c3242d0036006885489d30034274458b801a162a3e5c00d25311f2600691328f8f003441b458d801a16323e2c00d25011f0e0068ad082b700340ad47c1801a2b723dfc00d1e711ef6006910c8f7700348e747b9801a436a3dbc00d20e1168e00685a28f6b003492047b3801a435a3d8c00d249d1ebe00692508f5b003474647a5801a495a3d1c00d14b1164e00685928f4300348fa468b801a1a2a3cfc00d15251e7600691728ebb00343ae479b801a2ce20a8c00d02a11c2e006870a82a700340a94799801a454a3cac00d21d51e4e00690168f230034855478f801a43423c6c00d20e91e2e00690568ecb00343b24789801a40ba309c00d0c251e1e00690008f0300347fd45db801a176a08bc00d022d045600681148ebf00347cb4015801a0052253c00d094d19ae08790fc8107020c2f7866b0cde1cac39e8587092e1d7a376d10f0dd90c260e383088eff18ac2ae477d835640b21f9c1c307e51dee0e18be68ef3145c87647778392427a3bac2b925351dce2ba8bcc8ee312cc5eb476f839e20423b6c1cb24751dae08e8aea8ea719247fc409f801a027a1f9c6412041040e1f981028c3b48d493f4545837a151223fc47f0c3909e62d682788e53027434d419b821e066a059c64501650e561e883cc862f073c1ca83c0833b0b6c0ce831705b91c1e00681d70e0e013c8b190d122351c1e00680c520fe0264868461b837a3edc1674375866e1bd438383750c363f92389cf9b22bd16562ca846d0c2208c442146a9801a407230cc4172005179e01084b322f1164604e892c8acf16dc2e0863c8a87061428dc06b0119)) (q (ReplayFast.packedGroup 6 0x207a4b8c2af12e12a561f0845490d711541f28f5a90cf178c253484f986e16bc253481b9036213c433917110d5200e4fc880314a52a4e0e4880c951b117c8144a7986d21032532c4571ec5162e2c587ce94bf37446d6835918e50f6e1ed83e51a8d29666868d1307b2343a1a1c40b0685293e5278dab18e20d346da4a4f949e0d641a58c66949f31941a98da0949716c42d684a69487045403d49cd89de034a36ec3e507c63d6227ec5bd0b96034a1a8c6dd06a2332c1a48cc886a30d441ab8f0e828f06840d784fd028d26962ed879692bf0f3c147493f997a3b7c1a68ee0924f3b8c65e83571dbd239e0e8818691c7189c31c855691c307a4458caa106b22f72343cb730d0e3ca41a58f1e911b239c07a48899a063ecc672834b19dd21ce92588731c76323a439c34b069a3242430c6510ff221562d185ce8ddb04dc09e807a8217042c3768f0e8fd7336461f47e78f2e18a443d47b5835206843da81868b2719342c98556853f079448b8319053e101425347e188ea11e43e291b68f57334463686788f2f165c3cac64b0c151e460ff87bd022e01ea3c3c00b0f7d1d860d481a103151bf6314861f0b9d1bbe0c1817d00f5049e093807a8ddb3c8c1ac8cca84870bf412186e589821ab236ecf1f199a0d3478946ad8b4606ca327c64f13991a960eb80c680a3014434bc139028601ea34ac79105c11a4e3fc87ce8d1f19442ef85a301a6062428f87b68cef1ef403d466d8bde17d473a463d85f209cc1b780148c771d7c2104637834606d406346338c4218c42ad4005803a19f4336800483c303440f0462d84ba094c4e746258f36156a0f0d18f03c2199a309c00b0012135c3f045c989be1a4a2dac30113f10b6616c82288b57094412d89c88b0b1f14014449f85f2127c069457f9182229c4478aaf113115ce13e91f082bb0574243c159002904ee29084bc826b04d409d836f090e02340bc821c8ae30e8c7da4569873643ba2b3c39d0579157e0d090d88aab0724026910689fb03ec04f44f383ae026c03d44c3a4fe0e62217d1370ec210ba243c36f0f2a0232242c0d3000226ca01bc037006601ea241ca4510c230d222ec17900f5115622a845d1b960f7c6d3445d87a60f546d744559b8e373a21fc457183510b60b082e105be140c8e690d2800300043f5440b8002130a204c0010acd101600090fa87f3000421f43f580024a421f8c00113490fb60009294879f000461543b380022c821d4c00124510dce00085aa86df00048f44369800215c21b3c0010ad10806000820086bf000484d432d8002496218cc0010ae50a2e000913e81c30004070421d80023ff20efc001207906e60008612836f00042e441b380021e1a0d6c0010b6906260008fba825b00047ee40f78002157a078c0011f59034e000863c80f700040dc405b849e09444284029800215c41e7401780021fac1a14001890e04b4000805b002e3854014828b162900a60c483490051016e000812d090a01ec1e8805b11622b1202dc05b01a61bf40008b1700520624118822b01ee2c9457e8b0101e212c429b87de81a71154216848307a224fa03dc0d30002062403d84b109661a3c118840880f700041f6807b01ef04b40d28637036e08ac7d5407b890e04b470a800101e201ec1f88b1481e300041f88af880f7000425d8231045603dc03d80f116522c9457e8b0d0fea06b203dc00108aa10b403d828d163903de11586fd000203dc141828d160a2c5c57e80d5161903de11582310002062418d80f1164a2bf45948c2d161903c622a842d030a18b4312848304620fd2069c001005206240968487158a0ecc70a834915c500060c48029025a1214241848706920d548d580010b86305425983e51f7a000c3708b9d0e5646bc33b8c08805300a402dc487090a04b48d5818908aa10b4312863307da0004010834b00b610a409481450b9e01ec60483db01a61a54527405b831200042438485025a46ac1a584ad07da115421683d107f60fa44938c1501e23022014c28b0312115421680291632170c0108c2709660f9402d83e901ee308202dc18905162c6409685cd0b86309c1f284b300422efc0d984850c6610a40948af7184247145cf82a508ba2b2c82e8293167500a6096848703120c6c31b81b70906077c14585c300520c641b7832d00b630745788b25188613cc00f84b316c63eac5af836700ba069461784db1682158c965405b8516170c014836f065a077c18c81890962016c00f8ba90dba1b9436f8fa70cde1cdc1af8b910f56137c02e821d231e09647e2435f831200a40ef828b0b860c641b7832d00b62ea4370872b09620d7c24b858486bf062401481df0516170c243831906de0cb402d8ba90dbe1cdc258919f09f9016e0c484b1063604b431b81b70906121c57a8ac515a62b9401084f3159a3eac5af836909be0694574805b1592158c1af432d83be0dcc26e832d158a2bd40c48fbd0dbe1cdc8028ad8865b062480c832c86e7077c0c48af1164a310c196911f1f790dbe24387e6865b062402f801f090e0fe403f4029825a173414585c303be121c24291ab03120cb40148c1507ca2c52014c3d103120cac18d812d036612143198483090e0dcc5e5905315ea2ca45c88873238a40fc1e48bb1054a128400781e320ba0dbc5a28c1f097600a4101829300be102a1b9c3d10312) (ReplayFast.packedGroup 6 0x17142e683b9077a108c52143bd855610a423c8fa1025e08b4143827d05b6286c0858417077a01343d543bd91322302184c5cd0ca20c241ddd0a9045a4202184c4a5222602542e285cd0ca20ee415583090aae156413e838d06621f0c3cd85910776290a184d135228200fc2529113012a16f42e285cd0ca20ee415583312346164421191ab13261e740068a1b0d0e0a1c1c680c10172152420687d311aa138418487af09ea093c1de8ad117b10036328800d0a921384096400d96fa2fcc006479d8b7a173413e879c8b231edc2c844a587461292097c9a9111e267c4c2812f11f11e76328879d09c210f63f0843d0ef9164651e84791132057e53e8937025e299a04ac5cd0ca2074c375914116be1bac01f86a9071a44140e985910b7a19441dc82ab09ee15245a991430846210c53a81550efa114424e85d12082419c46a87d3038e057c46c82e51502277c04a8a8891b328ac4f389bd156628ba0afc1c706122c94321815e9133223c44c88d9049e27625b9c6110fb611c25a0c61315892c964ef824f135110f621e84748f4718e43d14ad3900a234a3ecc7d91fc2111a53bc45f148126ee0e488b6920f26ec53b890687730ee4285859715a61ee446f486b942224841738a4083db39bc7908cd11bf607b471547d9a41a111a2b6cf5b10d63d3c22a43b985860ee2223c9ed138628e45598a348773444c1dc43c3a34a11d21dcc5cd0fb20f0c37583b9071a19441559081088e451c2b68b1113ae2c9452044478fb2194484083c30dd648041dc838d0556111a59bc75f082e00f21fac0e107e91f665c187d8963f2cdc33c456d8ada2c4243fc2e310fd1f661dc83c30dd60e341559113045a08c413e8cd905b62c7c8a38b110fb215b6026856c966f117c230893a963f0aac450d201088f122438d8683088d1f665b98a40888f2c4422389ed167e22da375c7bb23f50f0e2e69113078515b632084632066243a1e1cb410772450405e803f0746194415583c30aae46c4840851d0ae61f0c11986eb1af2115c588844711421f621e1cb41077215241988b750b8a108c5c184790f6e19448a085070b4614bc89a80570ebe00c459b84e10f5e15841b983c3122e07a422b8b8518662c7c6058c39095612dc10383e50ad92d8e3208b6296eb2dd45c1c22d21512dd61dc838d168215241d185070b4619448d5803f055644d43ec84cd1fc204b49064b73a41a3f825b1c5f709192d061dc9141017a03043288b4116bf155c8d890810466147479b822896830ee405e8b4108462d4e1438b1896830ee488280bd007e0e8c15584291086114411690a90fb2111c4c74b19a16e31521dccb190b9a0ee23ecc2ab23ba1f621dcc6a9094a0ee4328908b222600fc15591dd0fb222862118b408fb31fbc450864121c640cc3ec4b41948222dc4908a370c8204ca1dcc3b91633173458c43b9894a0aac2e683b8888f19240e7848b18361c6c127868324e50ee635491410ca2422c2ac861f0aba1e2c8f6844704622df41dc8b4114c9111e8a091ed0f16187c3548649039e0bfc21484470916306c38d8683250a2c42223c451088e115a5a2d1410f8a0db25a0cbf324192cee8138e1521952ce6138878a9667030405c807a83bf079448b865117b6187c8d6800d03be173c2b791d6909f213c0694b298ca21f2a1f9c2e707e52c9612782bc9647148c4bb4b218f7203da58ec12d04f52c662ac8231018929d60ab8a74962f39541a48e5695c70ba47f04591971a49dc2c841318f72170c46f4095812a04c2349c6930fcd29d60d5877d02aa2b8a098c10f02620dd43404a5390f6334c1048dfc90f708541058c7a8f6f1da408446938f6e169443d451f8a3a147c3494a4783ca07ec48b81de9443334c6fe82091dcd28266f5820d197d0e3e512838f1441057602b815d0d2d0b5e16b80e304f5056e0ad927c914f262415889f88fdf291c4fc8a530dfe273a184c7ef0611228645088c08613229c1848a088bf31c242fc496d911e2614157896c90c72604157896888b7218c53a8a6708b624da58ac99311e611844c645af8b5e1332184c10f06111e8e3d1801501c21e6a588cb3312f92c362d1849e92931094874445388a62522584d233160b2c141ad83571de90aa615482a6960b32fc1aa8cc6960301c434b91408fe700643f94afd85f6129c525831923ad2be6352914095eb0ae4578c6510f961be42ab85cf0a3a1fe24c7c9671326262c4ab86ff131d2bbe4c990f112f92bae78d8cd506b23cca574c7db08f104160828fa095cb39c464d83591ccd29e67388c9b041a376a43fc80510fd29be0f48a9b06b22e2246fc64d0c15235645388d511322acc46f4a4393fa29bc4e98ab314c1286618c87b0917f292c15248bd87ca22fa433c36714f11616035838a829b1f4486e90df029a286227ac58501a504b617c80d3025a219a0a8c62909e9021605a80bb02a2021452148b9a3de10a2450c8a1117a225437f88b889eb13d45254ae3880a17aa570c64d0aad2b767df900295b30da48184ad38c9a4ab23bfc1a3036a030a30fc61f0efd2a2e22b8a8a95a3115c4e94acd80020d12565c03703f12b26562836f02c508060ef8200958b02fc05b807a95830ae43fc85ce956300cc0ff478780121e1a553c5a9057221ea54fca9f10112a9629182fd0ca2168c0694aa391e61b144ba4a9f855e))))) (q (q (q (ReplayFast.packedGroup 6 0xe342a580bf016e11342dc812d068605342138175132611e458f8bd8829b135c32885b9025a0d0c2e1814d01ee245c5618b970526259a0bac0d3016e02fc043808b025a1f142b9414d8c5e09dc3a0862f12da215c328812d087a1f141e18457005210a40a68489081a1c64075868902ea1292226c12f023e02dc05f800d0a960e3427983090ca208a42b8902509ae021c045809517da0e3c13b85b901ee04b43e283c310d6286c2268573822a1e940788ac8889b15cc1fac2b3100a1eaa1e1c4230ebe0fd4210438f922e08241018a9a84ef135c328833f204e005c2d386130ef9047e27983090ca208a42b8800d204a04bc1988087011602545f6852f21ca156c7bd91ed023e170c1e1844d04ee41fc2af870701b6476a13bc22b12da115c8e08f771d2e38f47b98f6d0fbe383208fc12f010e194411485710ab614742798f7b0612003481284d7011602545f6822b0f161a543fc811f03ae0e3a08fc0c9167602640a9868b023e09dc45c44f3861219441148571012a2fb41b5812f0176021c00682290ca202f42ad80b5012a2fb42b883090b861e8c027878b21ca4094045822b04ea0e3e279838f1fa62b4a279d1dd0566470a252c871055e23b2184c651001a409409784d7011602545f684f30612152c2dc812d162210fc50d857b01ee1f14252457b922e2db41028a9c894b11d422b84a4887f394c65e82051bd10c26097800d045613cc32882290ae2409419884d7010e022c04a8bed21ca156c7bd91ed0d2a0f0c2268b110d4a249c184843f0af513ce32882290ae20034097833109ae022c04a8bed017a3854872855b0a3a08ac2538275077a3b7c77183491dc108a6118812f801a04bc0628553071a27747dc877f19b202545f685b9093e187c11490a9233213cc10c83731fa625b41d1caa3132d0dce46788af11a61b1443b4229801a409430f812f018a0e8c4ee877f01ee154c2a785b9093e3ee404a8bed046613c43d882290012025c81390cf06d60dcc2bf461f801a04bc06283a309ae27743bf80f70e821f142a985b9093e0e347dc8cd9012a2fb430f91e5233213cc223843d0f620dcc198842910ce03ac49f8a1b241a115c4f69087116d187e0069025025e03141d184d713ba1dfc07b87410f8a154c2dc849f071a02545f686eb087a2c443e1842308b612966628e5f040a37c2223c225215104be097800d066208cc82e9067012a2fb429780ab0ca2135c2b884a50a9602e428187e10b72170c09684470452136c27880f7122e07a41b5820317162dbc5678b7b171e499400f861e8f5b218c4454447801a04bc119809520ba419c252854b01721f843288571071a2fb45809141122e10943d687fd131e111c1568ae68fc319442b8850309ae0cc482e9067012a14bc05585b90b8604b43f0822909e203dc5e381e915aa2eec258801f229e44247e347e180122c048158bc703d22b545dd8bc9160e007c926461fa212453a252c651046618dc5be855b0f162fcc25291fe871f37e41018e6a825f003428385470a9e15341c786370eb64174833809517da04bc2d187b10b8645241b483191c2a1084147813f06d615fe7e9857e86131a9430f8309049e0ba44eb438f801a153c5be86370eb615342a3850720ba419c04a8bed09ae04bc2d187b1161a03dc8a4836906321f1470a8421131e08b435487e10f861a941c7861f0776308a43dc8b7055a228a435cfd30afe290c2238427163e0ab495289b08aff232c2bf88c711461bfc44b436b92ce25f44c782af06d51ff64c78a43088e080c87847ef933a26644b486ff12b11f6615982ad11491a9651e91dd11ee3bfa30fca6513a62abc4fe436b884a221a097c4d70a9e18dc283836b025e1a945c68b4523ce0622097d1a306d62be2006c09515e208c404a8af1001a33640978095045a0b8416d82830df900360978095001a2bc20aec6510b9d003684a9135045a187c05c850705f2168c006803102b9187e30f8b7d05c11f4e1a1810a8fa33b9c729821319791f0e3ec8a428f3b37cc93545919d22376c1058e708ae7284c3f787d105ce19040e189b50d7a285a27ac20b17110ef650d920d10d50eee1de83ba87733c046f78e5a86870ee41a1412f812a2bc411884f50a920e3428384f70ca202545f685730b221dfc7dc822d0662168c42a90a901a615f42cc828d0ba211e482d8857025e08f43ce8a1b02151e7658f8b6311421eec7458301021504be42b84790f3a286c2bf812f0f86414415889f48f87013465e479d963e2d8c45087bb0f3a224c4bd88fd20ca268a3cec7ab0f391eee45388c48f570acc43f88b48f3b21ec79845b392e2224a2c8c4f50a920e8c2838095045a21848549135237a13822b9c5070ca2168c42a88610f7616648fd8b1920562d9c01784cc89eb194404a851f0ab9129604b8b00825f25b409740958b9a4ac404a43bd849e0ba417189c08777093c47f82e512150c2618489208773411417482e312f50d0e47e88ef11e102562e680950686156405b80bf071a1ff48d888e30b66021c1dc86510b8a1f2c27e908103f609f43cd87a3166e290a139c27305b50d0e118809484eb09d416e430991e6093c4814095858619442e683bb061233643bf84a5222602542e6865107720ef42ab91b104fa1474198857305be002450d834302150ef618480c5071a33642529113012a) (q (ReplayFast.packedGroup 6 0x14a4394474f901e23441d088ce8e830bec2d484048e2b165c325850910a91c4e4b9825712a51aa683b8ab907c23dfa343c64b10a919d6325860c8cd30acc15688aa8b671d04069457395061b42235c5091496106a02ec05d0ef6097485c441b80ee0fb2011c46b031d0016002802322ae016216fc2df1d023ab46be85e31c99008e0118769228219d42b9841a86970d2c51b441b80461da48a08059000a19d45388153083625ba169c5b30f75008e19880050046015c538883084f70b4c5f4827a8ca70894389402380b21da48a08005004619d47318b6d1a3a395400f805714e2054c018802d258610f45998e5516da31342e185c70b7212f473280d305ae390c2b287f11cbe0e9485a838a899b16a43cc441b8f7e21ac3e542df8416375c6ee8d4f0bc637920f9c1f30ff1030624d84d8800b0cc40118675000a08cc1608059018218ac03b903b05be0f0e4b7912f07490b7e13e85cd0582046c1558b7d0d520b7c1de8686818319d416080c100090d2e12e8a68851724a492a40c1a2821da41e1400580460a2414385bd0b9a016400283d11f4249dc53880c123e6303c58c841a818301dc26689a4800b0cc401182ab058209f414482870b9a015c016803100b21da45389141000a08cc33a834b23e603046078b33051601dc3298d271afa3ab47268e8102d217c42bd46538d2a134c588428b8b9a16f426687dd09f9030601891f3018200b40a98c3f0516055c1d291a1225e47fc1c540059a5239cc6bf81691d5634a47578d7f1c9e0014255865288370f444ec8a0b085211cc20d84371665194e3a7916880bb1e8c49540238cea0164011805d0ca61eaa2cac7cf0a561fe203fc07f131115ce25e83c38f7e25ba05bc88305ca224a03fc25712c10176160802300b219d43d5402380b202ac33a83c30ca608b402b8a712106008c018802d258601742cb8599051a0a0c7d0807f016e07868cb84d8816f13dc40291f280ff347472b8e171ade3954721801f063a078202ec33114e20f0c02b802d258608b484180590ca619d4438828100fe1edc354805d071a13dc2ca405d81562db47328e5500ba2ccc1ef817b1cbd01fe438828114e20f0c02b802d258600c4116908300b21da40a98653015613dc33a83d10846041c05b84bd00ba02fc03f838d0ae501fe93f898e80bb347470b8e651caa390c02e84b3003e45a403f86690e9502de33a86fd0f9e02dc38a87e123e51eb63d687d913e20ac445d487187860a3c5388057005a4b0c018822d2106194c3b4867510e2136425e849b093a09ec17c80f70bbe1432438c4f723e63134402c38d0b2b02fc2b9c95712fa2654443857312cd0f0e53880590ed2450433a805700620cc42e68153045a09f414382c105560d2c2ca85bd0b960f0c43f834b08522014284807720b215042d788708787074c0c7818702ae06ac21490b700ee0f0a2cac28704fa0d2c11682c1055616f42e5859510f621fe40290590a6521ee1a5822d100a142403b90590a821384438c4d317121ab21a5ce711cce0d2c73445958d52165491087e090df26044d182e911e921ae2c787ce90c716dc2e08839880a1432418c02d25860c22413ca7b04ba28f23d5c22d0f55207648d894505ca2492402c50d244213947d784050efa0ef43fec1a3030d13a62c784e88fe727445348a3713f615cc46447e1965a451212fc7e104a6097c41c47e190de09444f047df8f3e0e223e5c79304951f0e690801d1ae51eae4b7894f215a01dc286470ba2761c2a3d1d0b9049e24223bdd0b904a624023adcf5f07c63d5a3a3c46311d109268b2802f226a026c124471383e6129a352ca4b0f650a8608b82a08d2b24e453f82e9147d19d600680588b631ecc2d685b10f5e1be232ac19f030d127e328849e8c270f743f945e784be184a2b9c1c70ae5178e1f285e68af70f944c3438f871e15ea13ac5e304e90b5e2bb82d68c3f13240694613873e19d22bfc3dd15ed15ce28b8746832700340c943178a2a0c5a2b8c7af0f1613320f5c9c303d625f22b7c9d712060b9c4db454d90622a1a279c2371039129632a9022888f20cc2234457873a1c4a223c447130111367968f1307ca366a223c82704aa256221ecb171cb50f5e4cf89a30ef623d21d1c3a313250c2693480bf9fa621ea05bc3fd0f6d003600685a9016e02fc04382b9029902fe00680bf016e3ee494940bf801a16a405b906d017d0aa652084631241053608b82a4817f41ac02b40b7801a0bec0a685a905520c240458087016e02fc08b807b01c61e3c57a86510a96184c06943098552053400685a905f62bd432887cb0a96034c18c84a709e208ca154c651029a003459c855a854f2c2c27d427787ae2a547aa41df8eba41fa0a6c14d001a0bec283829d0ca209dc11790a9010e045c52582a710aa077c2b780bf016e1ebc1d981f70f1d0a76328854714310a6e2a3854d09822bf213bc00d0a0e292c0a682770506057213bc50714960bec2a3854d0a9e0c643ad87af09820a9a114c9b5139e0b9c480417599a239bc1098f30829b003414d829d0a0e292c154411f9246233a006c11f001a04be3dc85c31c21047e958800c812b038c03d400d825e022c006865109ae025417e90a90a46419c223822f0ab615ac27f8b4115490256097800d0662135c3288087011601e404a8bed045215c418484f3023e) (ReplayFast.packedGroup 6 0x12941dd86510ab643947da894905c20d420bbc343001a498c40a84890e3205dc344860b04aa241c387895a802f170c2dc80b7084e109425284d700da19441c78017087e0eec114854b093e034c50d85390f8a4a2c23983db88a619c410782091bc108a605b806d0ca2156c7da894910fd01b605b800d00da12944528b0900db20a41ed881b016e135c2e18425084e16e42528419027a04dc1dd888b01f60cfc036849f04520e3c1a18bb280db08cc140862b0a3a1484036879b085a0f22114c419016e03ec40d8425094a00341dd833f0466135c2e1888b0b72109c328852f093e156c56c918b071a226c11488a2883302dc1dd87e9016e157c0068427084a135c2e18651002e10647d8881690370f6c05b84d7134a12941dd8b11016e135c2e18425084e00344d284a504563e941dd8817083204dc09e838f06dd106620c828e902f0c1440d8447009632621edc0b70ca2155c290894900250c9652c83db13723512181c3250606073440b487192fa264c4cb88f3131a0ba483448159026437c41047e9894a02da3d4c00d230245b21ddc3bb0fd11e9e5e8834d154105de3d481768c174a3c41041778a5e1e9c0bb422984520d0a23dcc9b1cce0d3473440178bb6182a000c00100f6005c0508014887f2284107820318f50eee080847a85c30b8416e8281209508a621f83bb102a094411447e3844e0b6c0d487e28fd304043f4447b8112045481c440385622432009c013080611ea3a0c74107b233d41a48cea8e8322ac67c441987962ed21fcc41907f102de32880b710e2141c42a8651001a147c3fc85990e821572438c0b710db194400691cb0aad1d062708741074d211e1bd807a8e830ce4214411f823e28f2320cf0b1e1a17cc78445f78c8217dc96045e98bd20acc15889e28bd322b4156889e85ab0b54436433b8bd211ba05bc0b7258606bc17d84d7033e069c0928acd0ca216a47cf800d04e21ec43c587410f86211c2ad40b7867607a42e1838f05fa0bdc006889312da22641ce80b70a9e2dfc4418aac816f18bc17c82fd05ee1e5c16988b5009221c444280b716dd224e1c7862f001a2a745e48bb306ae38445de854f178e17c4416804911250cee5fe83090675226654f882286770cec26b88990a96153c07b85b90366127c2e1838d17fa1944297823309e21ec41b48367119603f419f918b10f6226e72a8e651cba0f6444d48cb801a232c1de88a39a6232f421f80ad11450cee5fe8309067522866ed820919350cee44c85b9001a135c2a58bfd0366170c1158fa511420a3c19d88d491b31f0c7f4433b811203f408383a7002a10a4091c123067523567d2854b001a16e424f854d1197394c64c88c1868622e60268ad2914300342a5854f0b72127c2e186510a5e2cbc18c82810f622ed43e188a091332ff445c8309113221ec1168fa490ff327c43f820f040632041a48c7e9177105c87448b9801a3f445fe83090a9a22621a8c34306a122d65508abd0be22ada455c34919e116160328584800735dc72480031d39229e00688249053153c44c822d1f4a20a2200c40110a520a60068bf70a9920064148823105a200441048a5a4c20e9c897854c9147208c7f088289143153444d433b814a0cea44dce551932398c6ca8e589133395464c83571cb5004e77a8013197d0fce4c9899711e60fcc4ba436786320d9c1474891a27a466c8dd4807839a070c403436f86de0232445c5db1c2120264388808910701244384881926228dc1718a228e17148c385487f90fe080c1078c7c90ff32741048ddc90f700342a64871910a095444047bb81fa06e2334c03b0f650cfe29187c8806b00d419f42d38f7619a4169486d89e217aa0d6c1ad0ff121ae00683a6908f0e2c1d348318712207605290c0849b14b4053824c841b08346238215041234622c4c4c11b25160e5048ef482c7451c85340378012058c01b42a394960a8a276d1d7204906b627684f1035908366998c4b041a3452249c5890926160a402c03721811fc628b92228fc30fec23c44538652117c22947dda426121c16d47d982da34423dbca2914820b8c49d45398a72207452682e7142902ee05d83448cab19045ca415f82be233a29cc81d05d20b8c516440190da0b94423421d843a34fc0b68d0c843b05bc0b48da8817716742054057834e1952002c059001a02ec17b82fd12de02ec00280570062016405e8b7f16ee0d2419881e88177001402c80bb001a29c43ec82870622087411587dc843b001402b80590fb20a0405d828d046208740bc87b707a200c405e800d080208ac25e853909860bca200c059000a02f402b8031017608743ec81790f6e10048f947d986621f62292c38524fe149421d47d98fb20164002800d14e208ac0ed87dda10625ba3ecc00500b202ec02b821d005a00c405e800d14e247cc2e685c30b8e16e425e92c3051e0b5c069456d812a0a3a29cce6b1d3a392470e87f51d35115629c8d7682a318c40a840df91221f6444d824f1185025606f809484ef15b422a83e304ed1f6612e92448c6b18d431385ce8493092467144ef8f860db2275c4eb09de06da3adc64b0b9d1aa683b86a90eb51f0e27589cc8f471e8c4ec45b3a3da16ca3dfc79f24fd020e1f180828f5713ac27784fc8f4710cc505479988660f223bdc7c30042007c684476983a641f2394d1ab22ea))) (q (q (ReplayFast.packedGroup 6 0xdf419e83510d5a1f9a1a8c351075e25bc347435190de0f5a170c96f14dd0b664b7915883db2ecc3898ad4832b0de43034037851a04dc2128611006e07bc06084bd0b72171c8129037094e03ec14084bf034e1df40ca807b15ce46cc2b74037851a109431a86fd05021bb407882dd03da400c0fc8033006e042c220891f06a222020f6c1ed05b220a458f886105c2274c15681e71bd107b60f68f070b051df61c5860780e6211c3be45398c0e204a239caef132626544ab88710a66498c3f885df09ee1e5a0cac4731106065449f82090526333c3a88cc885b314e45108a5309a6425a038c0710efa13c416c488f87ca1fd2445c4df1071220e7598caf069a3ad243fcba51f7d21865068a0508ca2442423c44506d90d46269835083db07b467f82091c251fbe3f7899e905b029c30544ab905a32aa254cb5109523d7c2578f5c895312a42558f6090433ebc4104839895e14047e18fbc8e531ca465b835519611ca61ad83571d8d056e8ba87290936056a389cb6d0e262c1a41ac00d018a47ac061482184ea129a292c78f1f71020e2578082885b2a6404e8525085a0e2a3b7c76f10351a6e34d9185111d05d67378ea91d4e392c3fa8e1e82d705ac0ba425992f2254c12c882088d311a40c7482d9912326c65687f5192d20a651b8a771479206e0e68a92902f0f7c1e98ea29017424c55882468c3f142c3d4459d99a608146fe448785b6089c243424f901a093c405405b80b620d2182c1fb12ee167430f41b985560a1c0dc425584aa25420b5c16b1209057e58f815f147906e613b830481f303e40dc45cb8b9639d240ace9f07b23aa21b5c5a302b900a68cd82db035200a2194cb1f06510d461b583508d5b142435648138a12181442a45038a06224213dc07104f5133615c84cc900f19147f54803951e001221dc5290875106627284188ed3022c3b447ff828a49da088c64502211fe63288b0c8fd316a456045138ffe4562036c2f900d9144628885130e4915d62ba8e668fb30c4c7c6831082d73114109816b0fb234da3f2cd1d1cba399473b8e5481ff03fc00a4003800639ea3f1d219109516b624e85ad23ad027e04f87938f263eaa06ace5d1ca6385c72c80d51c8506e60f2891703711a6e8c2880686530b8419443858d360e1429483448fbb2cd41ed47bb9912329464b80d519411ea619883da806708f47c2803283ef09d43ee81f7094d0e0e1c38c3507051e9e74e85f31d2d172e7288ea31c46035474943db88f60f6a1c4c247049608bc06e40a181420e2228ece7b1a463a5473b8e9c88f70514002445383d22a6c1a68b7687b7173411883db0b96114c2de877f1071114e1ed8cd91f721dfc28e9239071a456427b82ab201a11ec1d2809d1532305c0dd8ae5045a407c229451d87b6076c11883db045a14744b74765a1920884879471382d2017223dc22d098d097e12f89611356096441643db8b9a0f6a239cf1d1e4a0d3466b434188e611ec1aa83571a09029e90480a3014e0d021edc3ad24721c2411683da8e132ff419147059b4a37041ac8c6a8d1f329c75243dba1220eac2638aaa82d705ac0b78d9c848b027c1224327840e084c643417582ea3114193821307b519c673e8e8507aa39fa318c1670119182e84891a11f0917e60bd92748b5f079448b87ba8b2301741718591247a093c4df459184ba1c4a2bac3d91cd91476848819287070e141c180a51e09141638d88510bf220f2263d09124921d948fe824481bb06a40d0818681b7091c3b282450c6218ac04f80db01b912968cd822706d911ee673835b1ebd00ce61a81f912ee00cc1c541a785b6069c3f140a181421f92239cf751e9a0d6467c446b8c464b22229c453057a05da04ac095079d114e51f89c30fe228f221fc6211b650ade15b881288770ce42d7442d8876211a0bdc18102f601ea20cc6010aea47421f3c2fb08d50f6e6e681691a910dae7be836a875f23cc232899686d73d441ea8f5e86a33dfc7ab83d91ef10ca6524894105d22a12181d19b01ce0b7416d85751ed10b8650d919b0652253422c8946856f20b41738820852f0adc0024177947a0a5c49b40b794a241846e483d91b5501b6282868e802f0b8405b83bb002e01b4349817709ee0fca170c00d016e0eec00b84a500da147c32882f90d2605dc28388550b46109421384090fc23f6c9458b1505c20e9c89783030a9a2b948ec886e860704f428f86510b6e0a14096822709c20cf434542e1802e08a628f90d4841b41e47b58f4106a63d7a036c017001a147c0368651016e30ec25283bb02ee13dc2858507046208b442a8861041a15741c78591084a109c2be858f051a0a0c270840b071a0e9c82582db0ba20ddc29c8a1b0bd60c0c58f830709122d8c1d7871b0e121c1440183e7055a05a448a41ed84160854641417795e2005e32880170a8e141c58680b70a1613dc1dd83f3016e005c283842709ae1fe43288547161a168c3d7850b094a01b41c7818906d21f140f64017802e02dc252806d187605dc290852306d505de2e184d7111602dc1dd801702ee16e4328849f0ab60e341198219074507b61dd8473087e286c1ed853882ef04c400b80790b7202dc2138425094a135c11583bb04520e342a587a9093e0d0c23d81770f8a03dc3d381e882ef3e940068447068614bc23984c703da05dc4ae4229816e) (ReplayFast.packedGroup 6 0xf6c073818f051a0a04083832881cf142c198802307b6142423691770c0a4b3a06ed1d315c1015e28b8a628047008c11885c300ad026631087fa80af008c8e9808b025e015c04c908d06461f341234099804618440c28fe701160cc409785ed01820eb45638fe902f5015e1158023804611b44214023825e040c0c7803d004607b404c859723a6192c3e687970c52177c02c81270586430c4af40238206015c01185cd2071008e09790cd004500f60d587fc8047040c011818101ce015c06e818f025e1f3401e87c1034602643cb8629246d06062cb85cd051d040e198812f0bda0a3414380fd050204040ea8329030206c48e987cd09b207bc06082a3097e040c21481b5228220d418487c906461f920d8c101025e13640f790cd0132169408181b1246d0ca60ea86111f1e3e4423584f70a1208b47d588bf000a305c1d68323158e3a5c3f98e7b07be3a7218cc059002d0c3e09f8004860f02f41af43058ce2205c40a40d781ae2b12170c6fd0c110b660f691f885ab00dc1d6428b83ca44ba127c56501a22232124c25d05660c3a10fc10f22710816087925e818b0014062420189be087a0f6c0370009077e4d882af112d077612b87792142175a0dcc1b9147a071c46741b9839e26ea0dac5a70c75065600691a8830f0034155830117ee208a02ac005006e0152054c86b074900a619880290a9e0f6a014c231066200a40d181ab01520a1c0c3847b14de245c17c82f711c20d0c10282071569057e17e82f70a9900a6014854f0f51049e00580548153142c1ed405b805602a2014d0bf051208c401440339f0a0e2c0d481a1035e2754100402985860a1c3d485510a92141c01482c10a160ae42de84fd074e00cc0ca822d04fa42442528acb060a077421c818e80530cc414387a90a92142c15582c100520e240c78451074e0ae427e822d04fa3e2c20c805b0852075c237405b9f160e34211805b1002499c4ae8809039a12244b5804921c1016e7c5805701ba0e3409381b502be0cd401e87c10376016c128825b0b5622544e789cb021e204202dc401049e016c244804d1f29057e0af825104b616ac0258895135e272c40d859e82bf1004127805b0ede01342cf866b1079049e53c838d22b20cd41bb812700961eea093c4010ede0af4282848880530a1c19882c10f5215242a8850b0556077c15c85bd09fa08b413e8247074e0774014842902be10ec3d78369037209dc419868e8053141c2a485510a161034433842300521ebc2b885eb06fe0cf41df8443024d077e15583a708ea44bc2de8fdb0a9a0ef457241d788761f120e9c23d00660fe421041b58b3a084c1038c7a831b3a1465683591d5903260e9818d01fa03220bdce7b1d1e3a746bb8e9b09ba20e20adc939073624da0a9c7291d85052616788b282730c6416a80d2809f2ba42384037806e040402781ab006e022c47340c787be36fa04cc0c1134e0784042c5a307d9013e01b8099010a026409f8099009e075c3e0803681330264063808b006d046e81a833a8193054c0bd40c7806e00348f58c168173271c8ad40b588160d1204bc25d124100de213800d058600dc04b82f70356189c0da86390c5e06c40f680b5009e04fc31b8079010e2b0c118822b0e0e03a421280b905e60e14261927902362e14307832916dd02e648b82fd05ee2ef45bf8203017102d60da907e812f00dc16181d7012e026c80780c90e0e0ecc1158248812f109401b800d0516013c09c8097016a1a5c0ad80c705e6077c30e40c78516025c05a8087027e013c01b82c303ae031c0a485c30ada1c1a063ca8f084e003405c4097951e109c1458fa1027e04e402780370586075c094800d16fa031c54c809705e60b640a485c30e0e03344b78e7b1aee22f474e42d985e602e2145c03701330b0c0eb80c50192021c04c868a83db109c7d0414980e2133489a40718772383c74c820b1bbd00de1618427025200341c68425151e00dc09f80bd1f4201c417e81e9017207b42e1814916da2e3c57f877b0966178c2bf8b6907962e020f6c91705fa07b410184f4817325bc2394071801a0e9401b80b902721094038875d105901c600683a5006e04e40eb8a990172109403880c10b72171c94184bd0ef901c600683a5006e04e40eb8a99084e3e8405c80bd027e2a3c21281290eba0ea4238845b051616dc2e082d90b1e08cc3cf807085b317042db84050f02218c29485fd08110a2e13b828b0ef639fc7528ea91af63a7c256857e8293245c17e820305162c1c1f28bc8806f2a3c21282c3084e075c006883500f2021c7d087a50292105401b4149874a0bf40d581e9158605240f785c3206e0b64238830706ee25bc22942d9922e18bc0d5844b08b62f0c5d18c2918720a4c3a8414985fa0b8201bc00d074a075c41a803701e308ac8484037801a0e9404e81d7058620d404387a501e204dc1a88149001a0e9404e82c303ae20d404384270f4a1bb414682310dfa1e547e081d7106a0b0c118838d151e021c2138fa10f4a08ac00683a5013a00da0a4c00d074a02741618a8f03ae20d404384271f421e943768137084a052484880a70a5a20b47c2822f044a08842168445223203dc3e9414983ae20d400683a5013a0b0c5478087084e3e843d280f10f1e1bb40a4813700f20b641a8c1ef0182297216cc2d908f214e43f342d985b2)) (q (ReplayFast.packedGroup 6 0x39cc2578e450aca38641e885870e961cdc49e417584560a1c14080d50316022409a8177051a03e411885a9029a47540ba832316aa12f43e741758bda0ff40ba418b9f5e07dc6064089811216bc150417782ee0c4424d819f117d03565fe80f9059a03520a8cebb0bde3ada06ac231051a08ac09a82870502062c06a861107fa18c206ac00501aa0b4c7298c991cca385c7318e430fea0f4408480d904e6230206ac00501aa121c41082dd0016069c37e40d582ea423c2a18e210b96054406a83fd0f5905460a885f10ae905d60ba83d10c6105d600284ab02ea19b44608e7283170a041438135051a03e41158231030a3e2c30882cd04b20c240c5425985a6308c514417786261f64140862123ad054675083d907aa3a0c8478ea6826b077c08081368147121c051817681f30a1c0a881df026a041400b80f9026d05460a88287000a0cc42d7801682a30a1c140822b04620a34578851b0ca200141f78fa30f36005c2c4815116aa4a5a124c1df026905460a8814c83bf077c1fe81df030a0a343138231009d077e03c8fa3158607a4124828d05fa0bdc11581df0646189c317860d05f20bf45c78b69170a2d1c5b783df0be60b243fa8a31109228cc05989c083bf096411580791f462b0c14689170c5e0be431382fd050e18340ef8b6d17922ecc5a68b930be608dc16489c083bf08ac48b82f905f6077c5c78b69168e2dbc14982c90be627aa0efc22b122e0bec17b825f0526077c11b8b65169e17cc2da425f972e46345a541df806e0bec17e82f703be26ba12cc22b16b62e141438bc3231a2f62124c6390c4e4a84123c91703ca0c3c7d182438b9a005a0c5c6411dd63b942f78ee8823705b41f080c9804203d434f832e814b1fac66c8fb90191016e0808427084a05540e8803720fa41540c5811b079604541f880a50a06434c23785df210a4444117805b0f2a17142af40a583a2415483e811507e2109c0aa818b0236029431e42279ea63d841ee8dac843f12cc2c341eb84e216b20d5c5f1025d06262788f4903661f1409c88be82ef445c3aa41318fa208441078cd2811f02ac09882e3011d04c60d581890f6e22bc2cb864b058605dc2848131099e21520bbc64b0b2e44643ed842708e104c60988541035622bc01b8845073e2844130864709ee14fc3a2871f22ba05da098c1890f6e06ac457850b058604c434941ab835607ac04781770c9202ac1718ad7021a0aac10f8be30a82003442241eb857206ae055808f05c6289404781890f6e06ac3f381310a8214cc1598c188357023c32480ab03121edc0de850b03561502055c9210156206401b8877038e00342a0864702ee06ae2b487230db2092429940ab815607ac1d6818903561eda0f5c1890f6e1fdc299892103121edc0f582ab05660ab443b8ad70b2e192c5538c3b20e613620f5c9210a8224640c487b709a60e7c3b6826110f224bc32585970daa1cfc36b86cd0ef214fc48184f7070e44643ed836108a210c449a41d5809a071c32384d30b36092205fc5970c962dca047c92103121edc2cb81770386023c3cb8e110cea150427b84510a12168c05f84cf0a7628d4322848b0e3a1cfc0ea884b0fc6449c4e1912f048642420eac3e708360bf40f58916817f165c3ee875a811f06243db85dd147611f431589211422052c17881c311ee075451c8227084e22dc087824709121c5c38686650862023c1b080bf0a8214cc2aa8335066e0e2c51a421f855643e429940bf83121edc2ee88f703aa28e449081c3048e122438d86831476089c21388b7001a1ee44258533154e02fc10f4247871a48c43dc923e844f24840e181890f6e192c508859711022dcc387850b246107560c487b71242070c2ec864b0b2e108c5b9850b1f421e242a0923107b641cc8968425024a1c6c45b8ad70d062cfc29941ab8c96165c28587a11c221ee42ab4133809a04ca0c4c189241e24820c4c2e9167904f62d18188826f00dc09e813706dd05be017805481b716a43ad408581b605bc65d80851a5e06ac7588e51015a083c41241b58662005a0cec22304f2194a0b7c1ab061e0a3a042c08501b706ac7588e51006e001465d820f22ae3af4180897c810b021476e81ab1d6208ac7288e271d7a0a3c18080eb02de379c06d8203046e25545fb901b151e49c40ce825f04b223ac34d85f5225505be0428edd04563af40d58eb11ca20a3c5d785af036a32ec107816f046a0234004822703fa43040fc84c9054a067c18883230b260d0a0dac135209105be14785af1d7a3ac472883011c4e083c28d8ecf0d5e1a7435582630a5e14d43e68eda810b02141188d2e810b06d411681ab1ca20a3c0428803000a00dc191925d01b5021672881ab1d623af4180828f045a01e45d78cbb015a083c0ea915719b23ee416d80c911e20d0c0b7850900ee021476b41d59046406c93891a7056d06d611681ab1d6200345fb8e511d7a06d465d80ad041e061a0dac12724ba09142a641b1886646820d5c1ab0b9a3b6a0d5c1ab06623b2a0d5c47b06b232ea0d1c29703f1060600687a880e701cc0284045831a08340c08c35098e08b4115820d030249241b883411f92068c7c08d051ede353402580450b7d068e10984d109a6341c67986f118b506061938cf682f717541739226825f405416486a10d960bb2081c0230fce039e118850b0662) (ReplayFast.packedGroup 6 0x2ea2070c331050e17346d580e11b4a0d3c6d087ff06b63192070c2870b9a36ac05b847b18ca0d4c0ba8da0805f00bc1448287026a0adc2f884af04fa125c2b285631a16362c280873b0d4e03845d483331b0503861448287026a09f42b283d101c23e846c140e187a2125c1448287026a12bc15b85f104fa00bc2b28d0b0a021cec35385631b16158405b87711b1a46446b884170016361452a82f0816f00bc1448287026a0adc2f884af04fa0cc405b84970ac215942b185011a16361c6c18d8b0e661cec02f801f1f521a9c1b286e308560f441e38417062502de1438331016e368c2e68db908f60d6463440b785120a1c09a84af056e17c426e80cd0a0100be19880b705120a1c09a82b70be209f411580e11b0e360c6ad8d6d17aa1ccc7d386af0e6208d46a8802f186a0c42070c5f1095e15940638d611aba2f54066c7390e561602063c5f1095e137c49e87331f4e032c2b28b56816f0a241438135056e17c427b806b05423e8411580b7019a184416a89d9018e14dc53f800d011a1d84849800d220a1532063c0c71b49033615080e1086611c40db822b05120a1c09a82b70be212bc27b806b08663bdc8be84a1079a002c8c8875f1fee126c26d90b5026a15947d081fd011603941c081411ab235cc6a78d75059212ec066414188de237c846832281cb1bbc0af8afe81c309f4115806b216a0b7405b81b705423e841448287026a0adc2f880e109be1fd41648a0b09ee03946de85371452237c51340e5826a12bc95a84070a6e2cac35840e19f4204d42f884f71aba35941ec879714d502de1448287026a06dc2b281e304560a847d08361056e17c425782ab04ee114405b87f50b0e357457d87490636032c37d80e11aca101c1348b61076a10ac2188ff71fd21c441bb84db0d76357c39284bb22a102de1438289056e0a8411581b704ee04d405b83d901ca2bec0708d6481cb0a241438135016e0f6403582b7054208ac0db8277216a0f142b285f1095e137c164814122fa10cc2508ff71bb246441e680cd06ee1d7c5a480e500f6245c25d8b1282830a1c58d84fc816f0a1c14482b7054208ac0db82771f4204d425781e91aba137c164817501c236846d38141096e173405b42779f4204d42f884f70c220b5413b8303064e0bb46ae432787be359c176c2c914510b8e6e6821318dd0b562f88a6a836f0a847d08289050e04d415b85f109ee09f46c182d505c606dc3088a6a836f0a1c144827d05423e846c18135056e17c416a82e31ada0f141158d5b09be2c0c03590b5036e03846c541b784fa0a1c5818289026a0adc2f88563054e14d40db8d8e85c72c0c09a8d9107be03846c642d58456356c7d08d8300d604d42578d89127a1ce439582d51b220f7c6c692790692361216ac49302690a861e882b705120a1c09a827d04560b8c15083270fea0b5457d8d690a6e13ac1768d62864f0a1c13e82e30b9a363a189c47b06233614178c34d18c10bb67f48331078a20dc0db42e384fa08ac1e882b705120a1c09a82e305430a846b642e384fa08ac1e88289050e04d415b85f10a6a0b546ad84df054e158c6c5847b07d631841ac8d8285ab0f442f884af0aca161c4d0874a854f12bc1538586856f11ec14382b70662366215bc28718c60d642e68d9c819b078c18d84990d221cac0668395043d08fe28b823e854b0ae496142a3811e2bba150c7f51ab10a5e24a84d48213186408540d781ae042213dc0d10aca46e2139c0d10aca3e4a0ffc28904fa3dbc4478ecc81b3036423c84710c961f6a06cc3fb0fc2180c2ff8c4101a5035e06c80d7233907262588fc68347117c0e4402f805e068a0acc15904e5038e071827a83f307fc24e879303f109e60bf81df08b904460e6811084c70bfc2c8425f85fe0fd212ccfaf094900d625f8034814b022c05241f78aba00a42ab41c983924b020ecc00d15d9075e5538308818b00dc06241af98e20d5463241a7834e191c3218a7e834f28fc31f8a40830f0c8c1ed831081c345f421984a11bb20f345a480e082eb0ddc0544135866236bc09a8c7506b2374c0ba834d219a36da0bbc5db01ed05d609a8c7502ee374c1ac817482ef36040bb8d13026a31d405681a71b3e061c0eb41a79b0204d463a820f03ad05de19881771baa069c6dd8d81026a31d42978daf09623f1c11587331ad63e9c7d4834d231236dc39883712492355a0d3c331034e374c09a8c7506b236ba0d3c06b026a2c9c1988daf0456069c6e28553035e12fc1bb84830b6616ec00b41af866236bc09a81af18e905de6c08177026a31d4109820f1ba6075e2e68d9682ef05dc0eb813518ea3604056822d1aae36040068d6b1f4a13ca0ebc13518ea08b419884831b5e06be1a68db6834f0d5c09a8c7483171e1c02a4135826a37141988daf05b20d246db41778462344a0bac3311b5d04d609a816783da0b5402c413583da49740f68127067e36040f6805903b21532092c1d7109d03e67df829f024903560d782a51561022607c822b050e0a0406a8177059a059c1158287050203540c58089026a05dc0028e531932069c460416784560a1c14080d50316022409a8177000a0a3407c823102ea0b340b381a715a60d0c45c82b3192e32241648a1e834f08c41468135050e0a0406a80890c2202640a683fd23a9059e04481a702ce49d426641a79cea)))) (q (q (ReplayFast.packedGroup 6 0x20c0fe8e2e810701141a98180808b105c1504041800e010c2f8802905120cc42548061010a11ec0178287008a05a400e857b03d201048d080830f4501061988045000e010c2f88085005e05a42bd81e900c2006406881e308f60104041c535015a084c4538083014a23ea022c007008600a41448331095202142b2802f00c2078c14382ab008a0f8c1f283251a7e06c469d831f09ba02bc393873724ca14d469040af896e12e469c86191a2d01162f88565003203440f1824f04f6161c1ac821d02561d243a58adf15b6032c39b8c11184a0b2c0228d3d036234ec18f84dd24ca1c942988511096a12e45f240458df615940f18321076e0ed421591a11a76137493287250a62144425c847e8087010c030802905120cc42e68f6106b23e02021c331008611ec14485cd0319010e2e6804308f60a241988341008a02bc8bd8082815f0034144847b06620d0410682c1057208f41e14083914e20aa021c061051202b419880431a8a17341ac8d4c808717341988061015e0a240708f7505123d7c18d822b1c82001c01780610032021406881e308f6010c1068175010607fa070c22b0662001c01780610032021406881e308f60a241ac8043041a0d0471c81751e8e0c7c041c0ef00c64472003c0070512173479a83311e3a0d64030400788f60cc400385cd0215001e017808500c203941988029035604240418565003203440f180e11e26173478c817501523c441b8831f09ba017c1b191290de6001c6fa4109866211ec014810881cb0cc401480e508f604262e68aea81cb173419884af010a00bc03e847b0216039491684df095e04240ba8f1082130cc423d810b1e3202142b2802f00c2006406881e3063e018c08d8df50212400c0038f15081e1c0c1ee83b482370c7c031912881e70ddc7f740c981a20f9406440e59a6a08ac71440e180c20d6c19885cd1e31020e1f280831751018623d833100c233241448cd7005e02141f2802903563ef4041c6e10e5645a2030c47b05120aac143802f010a03cc04180e10662339c068811b192a09f403080e519e612c40108abd17f2032462d8c6d0f5645f2072c2c901de1d5c7d383710e6603940e4406181c23254164833119ce0084068811b02ca018467980ef02a61a8c2f686a70cc61b8c5a183d1085611da030c16918b63254164816500d60964030808d01da00dc457415389621722030c0d10662046c030843307d211c2030cc9505922aec55f80d1089e33f413586b50e0201841da40e1866215942f880e107ca2bcc10f40e18be232343fa82c904e60f441f18c6d04ee336c67080cf886630f2041c0f3066200bc04280d108f600a413e8289050e0384308811b095e17c40a9857b019e33840c7808282a708ac622411b99ce3404258811a81c303cc198802f010a034423d8289050e038467384b10456316c0b480c918da06c4679805f16ba199c3378fa90e7a0d8c0e4837101cb0e440548cf881c303cc198808508f600bc14482870aca12bc2f880e10e92161c1f28c6d036208ac66d81fd189d03860798331010a11ec01786fb04560394627865901c2337a072c5f10aca0f9410f80e50e961cdc5ea8c51234206c42158ed318a503ce198808508f600a401782891a0e33546728153192603cc390867b24f5054e144802908f6341c017833119ca0f94259808519aa0b240a8cc250196044e3a4916881e705a41158c5881c306c40fe8cda819f021423d802f19c20f8c3fa822b19190186068826b0d623e7435a867d09be2a5c10080f301ea033c03081bd0335007600e8169049d02162e6827d08f600a408980851db232e459a83591d9102160898b3504fa0a2404281510be200bc0a98ec707ca0a5c0708d2c852f3b1c04285f10456222c712415384fa0a24042815108f600bc0a98cb1052e32c404285f10456222c645429787ca17c40708c4882a709f4144808502a605442f8835906a63afc0ba8ec109ba391c25782130a6a13ec39c87350e56196c14b858082a3044c13e847b1d7232bc59a83591d65044e0a9827d05120214014802f0c22044c0a88eb707c60ada089c15300520a24308827d010a00bc16a8ed50be2044c7d08a6b07ca3b1216ac27d051202140148611005e0f8c2f982b794d6044e1c682ab05820ae41618423148228044cb88d314fa29cc089850e82a709f423d82b70662054a15bc32b0e523b4419583590e5232ca150c3e90f32003c93c42778d8e30920fec4dd00be40148848b5c81df0b24031820080fb3ef4370872b07ca45a2003c0d103c61adc0038c11004e0a4411e8f0e808339e464e8d21063e017c26e86570cfe19bc0778007008201f2041c3e3035e17bc1278d2b1962020c02588fc836f159484441af803a00640108c4e835712bc2598f1a83033cfc71681ab1a71050617a833f088d04d62f884af125903860728497107103360b4801d01a215941648fcb01e902de2a68fb1059900a605b8181005102de198828904fa0f6c2518547016e11ec55540b78f36148445d402f86620a1c23d802f016e173452f40b7830211ec2e6828700520cc405b8dab1b820d5c63840b78e0a0d6c0d7402f85120a1c09a84af056e17c401780b7019a124205bc0e10b9a050414380b702ea13dc22a40e18b9a0384143832b08f6293a0a0c28701c214dc1ab847b18bd039625785871c12) (q (ReplayFast.packedGroup 6 0x141c55285d109ee23cc17492271325016e042806b0a464354008838d0a0e168c041886500b6203c5fe884b016e029417480a31031029642581c70159016e432806b0022141c55285d10b4613dc29190d5071a2a3c42580a51032016c42282e5016e02bc0e78518816f01f403582ab055a05740f9883e815f2a3c056c74d0dae1c7c8778518814b2a3c17492270a31020e03580110a0e2a942d184f70a46096c5fe8a410106029449081bf0ba219440fb842702ba28dc2be84650bee28f2052c06b01460042041c06b0022020c051c231045a1ed48494083800a01ac0088bfd04b6141c2d186510a4624840fb815d04620a342cc847902d5020604080830c9a4ae2041c081010602165fe82cc810701ac856822d043200dc002809b21fe40348fd81d7011e020c0428995110e23cc4ba8647037a052c18586cf0d7e0b442e88796810b01ac87f8037000a026c8fd900d011e001c0984083806e0014806897d147e165c03590ff013647ec806808f0262026c8fd801f215a08b432584fd0bba2dcc05c8423105a02a2040c06b0a4e14ac2c5861f0c561e5a035c06b18021c24038c1db00d721ec4b7406380c611ec035912f00c6001401b8127067e020a035c33100d60204038816700c501c60318005006e2b1c038408380c6001401b83ab1f1201c2040c081046201ac578408180c601ac040830f01060b64578851f09c2163c3d7408380fa018c002803705be47e42894081803e018c02a802b000a01ac34b80810df21d9c07182328103007c03180550056001401b812723f22334035822d0b6202042a48551079e466c5c3838b015102068f9807d80c6001401b80550056200c05b406b88f6018e035807d0422018a03ec07d00d63214101806280fb01ac107806280d701ac03182150412378a035cc771952082c031c0070f390186003828e80bf07bc3e58322808b148436888308087007c2e684bf0f9a29148019289047a30d42a9841d2126062407b40418a16037201ac521006a4a7a01ec2210145009e0ca83ac803f0cc400f8027099e29bc00f84cf004e0b646074027800e00f4013801f099e18e431382fd05ee08c42ab8322807b009c03c8ac3003e133c0f4800d011608c40f688b1122e081c17c82fb05fa0bdc131923d12ca14d40204027800e009c0f6815e804f245c0f282fd05ee005c3bf8322803f009c00f803d045601aa01ecb4f007a010c11980610502020a01ec2f905ee01e456180610116023a00fc027168e0bf417c918b16f62dbc0f48917007a077c567801f00be01140b280810cce19bc0658fa90e7a0a04003822d16d22db45c5829309ba49bc802826908562e3c1fb8b80808b2dbc17c82f7011d00f65b782f905ee023c115803c804f0be4031804500fa2dbc0138b8a80fb01f40228063000e020c8c68bc681070be4013c231004d01f60318be1046201ae021815e808b077c031828100d601f45cb8007008601145d9407d922e018c035823705020be417e807d174e0b244db407d83be0bf417b8043048e0c8a035c28103be245c17c82fb05fa0bdc5c48b6f16d2001c02182c9048e2db414989ad1076278c4f482390396179c4b14063843213dc03181df0465018e003806315fe2dbc5b6806b16d22cc45618283170219645c7406b96de245c17c82fb05920a4c4f24063922e08dc17e815f03da0e3c4ab4061800e2d2c5a68045922e0bec17e82f704060a4c4b28255103d010e0f6877e8083245c5e08baa805f003418c4029a30e2012013c2f7007a023a012c4c109d900763c585230b5a2c8a00cc04b009a203a003c5cd010a010c2b28007005e018400c801d004a12bc2f88331008a009c1ac80c70052161c3a4822b0df638cc02082a709b61cbc7f4806b16d610ac7698e30808314d470d402980520cc4017804307ba018401383591c620f4423d804110e500a6115801c804f00a401340458be212bc1f1816d049d00a60218025095e021403e802e804f0cc40038043004a0074042802f004e3a0461286b10e6e1b247ce85f1095e08ac1758e3509be13ec12b821a804f0cc400e8007010a0b241158e34804b0cc40218085005200bc14484a9004a0f940a8801d010a001c0308029059208ac1ac8e3e804b00a414484a9003a0214021856503c600bc1438f5d014a309435a86b3015a1b741138063004a01ac0228b6b1e7e136c25b831d0931009601780610032021406881e300523d1418f8661004a009c70386191e7d018e14382890052089c021802f0dba018403183531e7d018e01480451e8a018c04140ad805e010c042801d014a30940658029051212a408940a5800e021401482c9010708ac71b4041882e276a00ec029003a00bc23d808500c2001c0218331051212a40418f5d03d20104143888906b63d2c05283d10dba089c054841706fa1dcc27e40a5805e001c0b4804300c2006404280d103c600a406681b701ea38dc148867b22fe08f47a28e07063e017c012865c810701040b480c88083352c1ac8d42803b001c02185f100520a2419884a9010a00bc1438041010605a400e812f03fa15ec83086a91c6a06c47a1408380fa3502020c007008617c40148289066212a40428061005e0a1c020808306b2346c05287f5059234ec1e883e3064a09dc0678d3e814b09cc68d40838be205a432c801d025e15ec1f18e311c66) (ReplayFast.packedGroup 6 0x49633c80371192263406c82b311b9046e28a83910ec503660ed8a36803f007c06c4117803e0622089c01f0249014600f8050821f007c0bb4109803e04da039c01f00e503fe00f830681ef007c09e40b5803e02d207ac01f03a500ce00f803281df007c09c40ed803e17e204ac01f012903ae00f88d88003007c00040e5803e0d9a05dc01f0175038e00f81ac81c3007c27740dd803e1f0a06bc01f0539034e00f884e81a3007c34b40cf803e1212066c01f0f21032e00f84088193007c20240c7803e0f3a061c01f06d102e600f835e816f007c0d940af803e034a03dc01f00f5012613083a121e100be00686511f6a00bc90d884a805f19447da85591fa202bc01780b9000900be05785590ca2156c3c58fb51fa2439401789550096012444a8413148e26bc21280b6809325542e68cc3056207ac4d7402f815e1564328855b0f163ed47e884cf0c66030c4bf8985018e22140248fff0b86173419a83371306108c4c0802f1f423372017c32b0e8200bc2bc8024818f07344bf84cf084a260c19b8ced0d7a1bdc37a86170c2a1ba438b842708220d7424483d31301030e128804b194502e670a81a5084a30ec05b896513e626bc4f78251066e3a1a05bc0b71392272c67d89c4816f02e405b897f19f6261205bc251016d02e64c185ab016f079c6ef40af801a15647e886510ab61e2c42980af1f6a21344178413084a20f437f8850815f208c002880d009a173466182b103d620f2056c5cd005d029623181c3175a3fcc0b940a3838a439a049c0110125025e08b92c2812707b40438007001a024c2d484cd0f6600ec3e692468127001c8ab8037061101fe316807e810b0b4c17385e90685020e00f80f681030764179407d803e035a035c60b0151016e0df81c1116e00dc4254019803e074433b4011802201f45fe82cd003220940358081010a262c1c984d70ca2148c19687c5132216a424f897512fa016c05489931fa213dc2e9408180b62ff400c897d00fa209400882cd09ae01ac291880b043208941108aa512ea1f141728991218a1b0c38f915f1325006602d801100fa2ff416684d700d6148c040884b0032202c41f8219044a08841568aa5108a1f14172885f218a1afc36786db0a31006600885cd00fa02045fe82cd002201ac29185a9093e211426b8651065a1f1442f814f1096016c172913b010a409c42c86430146217419b8083084e001400c8aed015233a2041c85d10be01ac42d8459076210bc05484f71fa1020602d801100fa2ff416684d70ca201ac29184cf04b6012c04085a9065a44ec24f87c5142228ec0418085146a409c04985cd012e28e4051c42310fd025e84e86e70e1a0dd43ac810f146e109c45b4085803e135c3288523065a1f142d490910c1617340c4408380d61944291832d0f8a0e341c98fd1146a128c07c882c81032ff412d806b01020e341c985731469020600f8bfd04b601ac03e82cd0a46004426b880b0442089455287c514761ec42bb89ed035a086402d851914220734362916112421c6c3418b3f116e0404030405b97fa01f402d8a4110ca096c4cb407d802201f42e6915680fb0034056808700b602040f6806b013647ec04b81a7014a021403e80a3015e01ac04180ac815f14b417940a383820ba401b8bad214a1c5c39183090d7e1b6408b80a2814b00340f6806b013647ec04b8037116e06f451f80ad00f2016c04081a7046a021403e80af14221a3405240af80d6027e110815904ea027a056c05b001a02040f6806b013647ec04b81a7006e08d40628cd91f720e340dc808500fa123438b87230d7e1b640518a3f116e1d94052c48d0e321cb434487170d7e023c50885d5029605ec36282cf02e63e0c809854516e2494c8b440a3806e0034174830b05560c24587877504ce0b3c91540818102290203ec085012e01f42318080812f025c4794085904e264a040ca7f04ba265a03ec2a91479016e02d8077003e016c008806b215a455411286e480b701f4008806b00b60b3203ec01100d6016c03e852b09b101f602d87cd0c9d016e00f852316410046040806b0022003401b809b000a016c03e80a3010a02b405280eb24ea0afc41381b9163e025c0578a371482068c38c868920c6284486482210c4614ac29387e903f102be04b825d056629fc34a817114d1025e04b8938814b003403580a51272097415f8920814b11e405282e30cf22c7c3ea40ad806e003403588d104ba0afc45b40a5801a01ac07682bf0695028e01b8005233201aa042c01100d6108c05180850a56149c2c680070f9d028e0088037000a016c035809b001a0314061819103260e340dd81a7104e4244247821904421c6c391808f06e61a0c36c813121320aac1028a38810b01ac041c22b2159016e0088037110e0014035809b23f623cc0de8997001a264c23180830a5a016c4cd898d175a03b438c868920c625d487a8b110556477c1844083932e00dc002806b013647ec479899308c600344ca863f215a431c10c8975074614dc2fd405b802200dc002806b013647ec295852d0a4e16343e780a905563fc4588401180d6016c4128997010a148c86a8011071a13dc2838aa50ba22ff44be81cb010602a44c99091225e088c117822112ea0b942e98a8d1322263423487c503ea03fa041c05b132e0214035852321aa0e345fe897d0022))) (q (q (ReplayFast.packedGroup 6 0xc403d401b80360ccc00d8069010a3a6464f86190b9a01ca00dc07d00363a741ff80850b863a6200dce950ac615f403e806919460cc473d808500363a640368d7707fa15f41e880531cd501f603e8e9d1d2a02346bb80911cf60f6404a80891a462ea437086df0e561cdc09a8e6a81130a1c72d80930111025674d823100fa02346bb80690122021474c82870a3a17b464f85b90b8e0324286822d0486035c1a340539d3a39ec2598e970f4e197c0294091811a3e8c6bb408d80fa02347d0806c811b3a647d0808480fb01a465185c31d320d6403e4069866201a474c8085899e48e416c91f280fb3e8473d406d9cf63a540348ca31d3a12cc2e686131cb501a60f6925d0005019e29c89a70c02020a02fc111241501460f8819c809702140988342808f22dc468880f061a231a01fc5c70b720192017c5210731008e0908021823a1492001c5c3008e001461d8021001a049c32884d7061e16e4011803f0276000a011c651017a1ebc01186248007011c002805500560344213830f084a008400681270662194401f802f07920f2c21b8aed0022480c001403f800e0392017c021001a011c093833f061e001421382d9084a001c61d87f710060cc401f89a7005e012c0a08d53176a080c1808b790899012e505843d0fde0ab45018a051082195450340478042001c0da402180a20c3c0238037097a0e647c48a8f009635dc2e18047151e012c1988037097a0e647c48e7b0042049c09481ef1d3a12cc2bf80231d2901460238a8f0096136425f8425000e30ec01b81ef097a014402f855f0fbe109c2e18f891f4239ec72d8ca31bbe3a746bb820907ca1fba02fc04b006e136425f84bd01f604140508f8923c239ea028c1470495012e01b84bd000e47dc02f818b028d011e008800509b212fc1988c9e805b00440478e6e8047109c2129030803b06a43be40018556000457882ab00021944283885504624a7400a82290a3e1664065802d031e3e441428b0f06110006028800505560cc400b84c1002a011c00e804b03e2000411180228003194419685a909823eac06a829f00024392025c5a90096009200ec0470556001419880170f1609c400e4051800a0aac1988017002a067c0238b0f1672012e2d4865109820cb414f87c521ca03bc000c0010465011e3288047055600141988017098207ec5918589044a03942534047800a0aac198801709821944805810701fa1e3402381fb164615ac27f85890f5a03b40718225094e030c0088304808f00141558331002e16a407e870b05020092020cbfd008e21dc49b80111242010415e82b311e50106020815a808f24dc0208939002223cc5478921084a24cc0238051121e168415687430da61b3c35d8ff522a206640254051808224e449b8a8f124200dc40c81190eea02ac0244047808224e449b88f3006e20640e68645090224ba020c04117ee010415d890f058a21dc086800d103223cc02382ab126e07340088fd70d021a1434186b91f321c6c1ce915d01463f5430a8091125e0a64025c28b1205010649b800d1032004449080410556159a020c041125e1484490800d103224dc008839d0ace43c4047804b093e23cc2d482ad121d012e0288921001a20643288937210223cc481804b08ad014649b8921001a2064008839d21e2023c020892f0a42073432884f700da24ec28387f910aa15f406585990ba22c7c5b14041801a206449b892111e61924008804b172900ee11690ac8073003425e4033801219a2016c0a9085211bc2f280328003001c1188af1000202a200cc38b1f0a2072000c0010a96161419882311652194404185b90f8a0194305838b0352068407f8029002d003e2e786fd0b52291a000c00d0ca2003c7d1802d000200640bf8179019e18ac01c80172006492420f8050807308c432885cd0aad006600780d30ca2003400080b5005a3e8c11891810212023403e83ef00d2019c21191190892400c05d801704fe121a000c5a5012a00048c0400f801e08c4328800d0846109c01390030aae0cc4056400f846200347d08039001e002c8ce8019136619440058095015e1ef459480150aae3d242e6916f0f8a005c07480ef090500e601d8fa10ca200344d98095015e00e402084d7204e17348b68f49002e03d408b84828083194401d89b3254100ee7d080310076005c161803b0062010421440bd8f162c7205ac0dd01e5025631485a7016901ee015838a80cb02bc3e280e0805b0924016918280a712cc92d4041824602a200ac5970029008e12080cc802b04dc02980070662008c0818041020207441dd90552296005401883ad0255014e00381370112014c03082310c22474c1158183210a0194325809480cb08c4308818302fa04dc08180b90abd014e15c802301b501461bf807a8073014400cc0bd2206045404680190151000601c800b02f205fc000402d805a014a028c06500ce0142016c02d005609e2069c18507fa042403e403381a6044c21c87c5086a132c0194073802e4332037c06f00e500ce1328032826f00dc00286ea82632b4c12f8402825f00dc00687d7006e003415982ad115101ae233806a825700448f9401986fe00c400c40d9899e018a05fc9d101b23d9c116809b006e00148fd80be824b09740ea40d981b2263404d8037000a47ec53382ff001a049446d82b31285) (ReplayFast.packedGroup 6 0x215c246871d0e7e005417780330053191401b8807112a04cc05f4015826e00dc0ed8857003a007c1c6800d005200c400a8039118a01bc44e40398eee30644e74015826e0052019c8750eee2402018c07f08c60172014c137006e076c42b801f003a19141c6800d091a1c6c341803104ba00a406f4031803e0e3400e8645026e00dc0ed8857091a1c8c36c871d0e7e3f340188807112900c600f838d003a191409b803703b6215c24687230db23f3438d868300531ddc10284231391008e159874710f9007600e819f003e00340ed8753026e00dc42b838d0026123c38d86830f9a0a940978031167e283c4fb8ae312250076009800d018200e40119025186a00a42d480a90b8e0072011c00d0076007c0ed813703da0e3426c84bf004604bc019403b8b9a004a019c031001a29fc0198ae3008100ce00689f7011646d2018c037001a21f44748ae31185007e0ed8a3d003e264a016c2b300b5007e00f825d026e00dc42b838d00b60acc016804900de079489789d2805b007c09b805b0566097401b8857071a298428a82b5099e004a00fc00d1522295c09b894b05d200dc4728995056600dc00688e5009a001c0f68cbc802b118c0204013800e004c00a91550f8e165200ac1ed066200540389158802b07b400981db006e001c00a83090b521dac15280330a49005619881ed00224982009c0132022400c61a8483047a107c15c8dc30111004e00981ed248d004e0078013002a007c0068b2d2329007e31184e312ee13143f44015800e026c01d87cf0a5613a2009c00700e207b437581db001e0cc401b80151b6208cc10c801310e600d4025810a802b03c4054400f801e001c03d400f803e003403b8083201a005400792b30bbe0e344b782a2801f01dc00784c1021d003e32580770b2e003c0038f870152400c04e838b09ce1a1a007c02d000e003a016c64b0b2e184400a804e803f001c8068077066207b4006801f002a003c03192b301b2433401684f704623ee4961803100224722018c03710ae0e34006811f025e44b438e873f12de14fa016d0cd0106177c2ee85b90c9646548c580eb0465003e21180770b2e003480187cd0c96003c01d806b0061007e32580770b2e016405785df0bba403400a801f08b600b200fc015066200dc029801e811700dc0068c568113194c8aa407d8f9a025a017c00b002d006e0178323003501ee38a87e680e7002c8ac406f89a61fb2033c0070451017e00481f10f6500be1c68ac7005e2de202dc0370001016621f806701310146191807280930acc09240478536409201ac00700a100c632582e08017001401b8145001600c41d68507006a0daa018c0110662001401b8143017247e4466813f028a002c147816f003600c428386a505ae03dc8f94031800a00dc563400b808e00c40b7916b046208b402a80c5000a002c5638143048a061c00d4047800a05142e18229006305bc002805502ce15240a280a90062142c0da84e7008e0db402480f70bc21ec2024c00d00b2139c023836d09ee01241bd80d100c6055c0b083f2809314840068398808f003403781b48003004402d88d3119e017c45b80010082451c174904e8003022402d88d300be22dc03d804705ca22bc1108897009206e4467800111a21e0c3c2926d022204dc407407b8092017c45b88cf00220224853404980b6234c02485f5119e21a40ab8451250e022a024c04700be22dc467805b11a60004468807b101e0124172808f115e01e411080b3112d0126000804900f70224008805f116e233c02d88d308be232403e90f0808f011c047808d00be06e445b88cf000223440088317118e02241e0851700f5023e02d88d3119e117c46484511085023609b805b11a6000402f88b7119e00443a7808b05ca17d445782ef02aa0b6c136830881170004024c80f11a2017c45b8049119d011e02f88b70002234402d88d30c7e01e4046808b101e1d3c023808f0ce601ea047c079011a016c469800111a2022c023880f119e17d4058807a808f203c02f88cf00b6234c00088d10022231c02390f70bea0c52046c07900be06e445b88cf00b6234c00088d10022023446388d70a2a0c5c5fd90af08be203c03e88c8811b01e4467800111a2424444b80b30116203a044c8cf00020e6c468405f83b6233c00088d10f061e14407808921ea017a044c0010e9e233c02d88d3115e41ec020837302f602160528219155101f602d88d305ca0ba44578041020e1da203dd091112d016e003805b0f2e177c88c845100f622dc0088103011e413c467405b910e000446884d300f622dc00884f701ce187c38a8041123a1f34041805b0ba2177c457808f0d82046c29e8219118e145c126889680bf017c44b407b80020044806874f00d900065fe88cf116e003440780110ace0aac006880f119e0e7403d88b7002243c4000869311a500061748001008101ee45b88cf00fa16e403d407d801a203c00885210a96231c1cb801a80f70034407839d09ae194400880b7015e127c46987c5115e21a417290a680e70eac7c4801a80db0eb400d406995ba3e7a030c167006b07b432884d7024e016418785c30b7200d42a5812d00c2031c0b78c3a806b00d4032c011003500d626b81ed00b210942dc88cd0ca20e34034852100ca00d2034c1ed15d9008e01192c280a700341ed80668063)) (q (ReplayFast.packedGroup 5 0x1e7c028400382de01840014023958e01b2007c00f0f7d004e0098023001a021c03e4023802207b40079238804302040548064803f21b400bc0070a0e0cc400f85470106002c3148017008e130406b80d5045a424a00fc01f06620044039401f800e007c9248331005d007e0058521003e001c04184e501ae01a411e81b4803f001c00f8c350369007e2908007014e44bc19c823d00ce154407c401d801e019200ac11f073627fa009c0c5001f003c09b8041001a004c26781e1000e076c00a8025026e00dc42b801d003e0e340108343013e258403f8056804300dc00a802503b6262400e801f03da0e340ee8961004616a402f802125260a94137878f006a08ca012c01f071a118c01482e9004900a600a81db12f9009600890a680470b4c7f0401d802a00344ca4015803e04dc0f6838d006e003400a82bf003a008c52d88c312562eb438d87170d761afc0128029143a088401e8ce304ce09b40f2829513ed00a60bd80850d89009615f800d055604bc2d4805f00424a4c3ba8267059e2872011c029003a007c0068015057e1d4c09b803710ae07b41c68023091a429438b86bf004900a600e8015057e04dc006891f1c164322012c2bf006e0034155812f056616a402f887d11d20084949877504ce0522011c01d003e04dc01b800d0046007400a82bf001a04dc5458b59123e3f8c00f401d89a6004400f838d003a0af400e8015015244bc0f28011003e003415f8753026e00dc42b838d0552123438d8699042e0134000401d802a02a429690c90022007c15f8137006e215c19881ed071a0094014801c804b0acc12f8162803b007c1c6800d002a0afc3a98137006e215c154848d0e361a0c462912f21222cfc01a89f8802b00540168015026e00dc0ed8857003a007c19881ed071a00c40128033005328440208029000100ce01b8038804b00c4012801503b6007400f8137006e00cc01cc777118900ce01b88570552145c1638645071a1234536871704163fd4386823f20be08ec0cb82190eae466c85d8a3a806300541558137006e076c42b801d003e0cc40f6838d1202273c44a82b1135e16a401489b5242609b40a64029975a1c64396868908c600a2012c015055604dc01b81db10ae007400f833103da0e34006825300fe037c02e803105622eb44d787190d121cb401289b500530b9c0bd80a50baa052c30d9063202613e403c8545035e45e2012c5a904da30340128012802b04dc01b81db003a007c0068015005200c4858803308c611845264029802a04dc01b81db10ae007c00e8645071a0034246871d0e7e00e412e802900b900e600f838d003a191409b803703b6) (ReplayFast.packedGroup 3 0x4400080070016002400181b5004200141988011001a00648ac400d803e000c0da80430017002400583830041002e00181b48013000c00381b5004200241bb800b18690026010800d008a0dec26085210012424c03a803e8013003401084c10a424304004803e801b0cc4001800d00420ddc033400d80224562005c0171fa100060008022800b009c000c00722ae003400e9231006e00041988013000a0abc00a4005803a07b41988b05010200340f790cd001d000e0028055005607b40058003028a05bc401806315e2009412583ad003500963e7858f0f96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25768 : (runProg 6 (evenMask 217) (s25768,get4 s25768 0) p25768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h82 h86 h88 h90 h94 h100 h102 h108 h112 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s25768 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4712 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u81 81),(R (R Z5624 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 Z2177 108),Z6566,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3211,Z7356,Z3211,Z3211⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4922 u84 84),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5834 u112 112),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6772,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3432,(R Z7528 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u90 Z497 90),Z5091,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1617,(R Z6116 u88 88),Z1617,Z1617⟩,⟨(R (R Z2778 u22 22) u38 38),Z6880,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3704,Z7670,Z3704,Z3704⟩⟩,⟨⟨Z710,(R Z5261 u84 84),Z710,Z710⟩,⟨Z2016,(R Z6378 u88 88),Z2016,Z2016⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z7094 u88 88),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩,⟨Z4072,Z7852,Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4772 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1051 86),(R (R Z5672 u38 38) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2241,Z6632,Z2241,Z2241⟩,⟨(R u127 Z3249 127),(R Z7408 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4980,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1388,(R Z5986 u94 94),Z1388,Z1388⟩,⟨(R u113 Z2534 113),(R Z6798 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3522,(R Z7555 u88 88),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5139 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6156,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2840 127),(R Z6949 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3763,(R Z7701 u94 94),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z744 79),(R Z5295 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2050,Z6428,Z2050,Z2050⟩,⟨(R u63 Z3037 63),Z7128,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4196 u84 84)⟩⟩,⟨⟨⟨Z146,Z4831,Z146,Z146⟩,⟨Z1167,(R (R Z5724 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2339,Z6710,Z2339,Z2339⟩,⟨(R u63 Z3267 63),Z7487,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z397,(R Z5008 u112 112),Z397,Z397⟩,⟨(R u124 (R u90 Z1433 90) 124),Z6028,(R u124 (R u90 Z1433 90) 124),(R u124 (R u90 Z1433 90) 124)⟩,⟨(R u113 Z2624 113),Z6820,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3591,Z7589,Z3591,Z3591⟩⟩,⟨⟨(R u108 Z607 108),(R Z5174 u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1813 u100 100),Z6288,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2883,Z6998,Z2883,Z2883⟩,⟨Z3829,Z7740,Z3829,Z3829⟩⟩,⟨⟨(R u15 Z761 15),Z5453,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2119,Z6470,Z2119,Z2119⟩,⟨(R u124 (R u108 Z3109 108) 124),Z7155,(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1202,(R (R (R Z5792 u38 38) u102 102) u112 112),Z1202,Z1202⟩,⟨Z2361,Z6735,Z2361,Z2361⟩,⟨Z3325,(R Z7509 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z447 65),(R Z5047 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1497 u94 94),Z6064,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2719 49),Z6844,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3637,(R Z7634 u94 94),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z660 79),(R Z5221 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1871,Z6342,Z1871,Z1871⟩,⟨Z2912,Z7074,Z2912,Z2912⟩,⟨Z3878,Z7768,Z3878,Z3878⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5507,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2154,(R Z6526 u94 94),Z2154,Z2154⟩,⟨(R u127 Z3162 127),(R Z7316 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4604 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4734 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z978,(R Z5639 u112 112),Z978,Z978⟩,⟨Z2181,Z6580,Z2181,Z2181⟩,⟨Z3224,Z7361,Z3224,Z3224⟩⟩,⟨⟨(R u86 Z281 86),(R Z4929 u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5859 u112 112),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R Z2476 u44 44),(R Z6779 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3452,(R Z7533 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R Z507 u66 66),Z5099,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1627,Z6124,Z1627,Z1627⟩,⟨(R u86 Z2788 86),(R Z6887 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3719,Z7683,Z3719,Z3719⟩⟩,⟨⟨Z719,(R Z5267 u84 84),Z719,Z719⟩,⟨Z2028,(R Z6390 u88 88),Z2028,Z2028⟩,⟨(R (R Z2991 u26 26) u60 60),Z7100,(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4780 u84 84) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1075 u81 81),(R (R Z5679 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6658,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u127 Z3253 127),(R Z7434 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z349,Z4988,Z349,Z349⟩,⟨Z1393,Z5994,Z1393,Z1393⟩,⟨(R u49 Z2542 49),(R Z6803 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3539,(R Z7563 u88 88),Z3539,Z3539⟩⟩,⟨⟨Z565,(R Z5144 u112 112),Z565,Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6168,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2849 127),(R Z6957 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3771,(R Z7715 u94 94),Z3771,Z3771⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5309 u84 84) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6440,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7133,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R Z4211 u84 84)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4848,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1179 u88 88),(R Z5734 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2343,Z6718,Z2343,Z2343⟩,⟨(R u63 Z3274 63),(R Z7494 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z5022 u38 38) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1452,Z6040,Z1452,Z1452⟩,⟨(R u113 Z2635 113),(R Z6829 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3601,Z7595,Z3601,Z3601⟩⟩,⟨⟨Z618,Z5186,Z618,Z618⟩,⟨(R u36 Z1819 36),(R Z6296 u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2888,Z7031,Z2888,Z2888⟩,⟨Z3842,Z7751,Z3842,Z3842⟩⟩,⟨⟨(R u15 Z765 15),Z5458,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2131,Z6490,Z2131,Z2131⟩,⟨(R u124 Z3115 124),Z7160,(R u124 Z3115 124),(R u124 Z3115 124)⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4886,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1259 u26 26),(R (R Z5799 u38 38) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2381,Z6740,Z2381,Z2381⟩,⟨Z3375,(R (R Z7513 u88 88) u94 94),Z3375,Z3375⟩⟩,⟨⟨Z455,Z5055,Z455,Z455⟩,⟨Z1516,Z6080,Z1516,Z1516⟩,⟨(R u113 Z2733 113),Z6849,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3654,(R Z7641 u94 94),Z3654,Z3654⟩⟩,⟨⟨Z688,(R Z5240 u84 84),Z688,Z688⟩,⟨(R Z1919 u102 102),(R Z6350 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2940 113),Z7079,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3886,Z7794,Z3886,Z3886⟩⟩,⟨⟨Z934,Z5595,Z934,Z934⟩,⟨(R u108 Z2163 108),Z6534,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3166 127),(R Z7332 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4747 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z988,(R (R Z5654 u38 38) u102 102),Z988,Z988⟩,⟨(R Z2210 u44 44),Z6592,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3228 u94 94),Z7387,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4934 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R Z5870 u112 112),Z1341,Z1341⟩,⟨(R u49 Z2510 49),Z6790,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3463,(R Z7543 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z524 15),(R Z5123 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1653 u88 88) u94 94),Z6132,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u63 Z2808 63),Z6898,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3737,(R Z7689 u94 94),Z3737,Z3737⟩⟩,⟨⟨(R Z723 u94 94),(R (R (R Z5280 u38 38) u84 84) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u36 Z2036 36),(R Z6400 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2997,Z7106,Z2997,Z2997⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4804 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5704 u112 112),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2319,Z6672,Z2319,Z2319⟩,⟨(R u127 Z3257 127),Z7447,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z377,Z4997,Z377,Z377⟩,⟨Z1402,Z6008,Z1402,Z1402⟩,⟨(R u49 Z2547 49),Z6808,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3557,Z7577,Z3557,Z3557⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5158 u38 38) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),Z6246,(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114)⟩,⟨Z2870,(R Z6971 u94 94),Z2870,Z2870⟩,⟨Z3797,(R Z7727 u94 94),Z3797,Z3797⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5434 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2084,Z6448,Z2084,Z2084⟩,⟨(R u127 Z3062 127),Z7139,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4228 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4853,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1188,Z5740,Z1188,Z1188⟩,⟨Z2348,Z6723,Z2348,Z2348⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7500 u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5026 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1471,(R Z6048 u88 88),Z1471,Z1471⟩,⟨(R u36 Z2663 36),(R Z6835 u94 94),(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3615,Z7615,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z645 79),(R Z5209 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1825 36),Z6310,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2899,Z7055,Z2899,Z2899⟩,⟨Z3849,Z7756,Z3849,Z3849⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z5474 u38 38) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2136,(R Z6498 u94 94),Z2136,Z2136⟩,⟨Z3124,Z7170,Z3124,Z3124⟩,Z4488⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4904 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1265 90),(R (R Z5804 u38 38) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6745,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3395,(R (R Z7519 u88 88) u94 94),Z3395,Z3395⟩⟩,⟨⟨Z481,(R Z5062 u84 84),Z481,Z481⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6096,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2744 113),Z6855,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3668,Z7646,Z3668,Z3668⟩⟩,⟨⟨Z694,(R Z5246 u84 84),Z694,Z694⟩,⟨Z1977,(R (R Z6360 u88 88) u94 94),Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R (R Z7084 u88 88) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z4000,Z7819,Z4000,Z4000⟩⟩,⟨⟨Z960,Z5601,Z960,Z960⟩,⟨Z2168,Z6544,Z2168,Z2168⟩,⟨Z3195,Z7339,Z3195,Z3195⟩,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4759 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5658,Z1023,Z1023⟩,⟨(R u108 Z2218 108),Z6616,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3238 63),(R (R Z7400 u88 88) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4962 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1366,Z5968,Z1366,Z1366⟩,⟨(R u49 Z2524 49),(R Z6794 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3510,(R Z7549 u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z5129 u38 38) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1657 u88 88),Z6144,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2824 63),Z6929,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3759,(R Z7694 u94 94),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z735 15),(R Z5285 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2040,Z6410,Z2040,Z2040⟩,⟨(R u124 (R u90 Z3007 90) 124),(R Z7118 u94 94),(R u124 (R u90 Z3007 90) 124),(R u124 (R u90 Z3007 90) 124)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4812,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,(R (R Z5719 u38 38) u102 102),Z1141,Z1141⟩,⟨Z2329,Z6698,Z2329,Z2329⟩,⟨(R u127 Z3261 127),Z7452,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z386,Z5004,Z386,Z386⟩,⟨(R u124 (R u90 Z1424 90) 124),Z6024,(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R u49 Z2598 49),Z6816,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3572,(R Z7585 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z5162 u38 38) u102 102),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1808,Z6260,Z1808,Z1808⟩,⟨Z2878,Z6992,Z2878,Z2878⟩,⟨Z3814,Z7735,Z3814,Z3814⟩⟩,⟨⟨(R u79 Z757 79),Z5447,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2110,Z6460,Z2110,Z2110⟩,⟨(R u124 (R u108 Z3105 108) 124),Z7149,(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩,(R Z4244 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),(R (R Z4868 u38 38) u102 102),(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨Z1192,(R Z5749 u112 112),Z1192,Z1192⟩,⟨Z2354,Z6729,Z2354,Z2354⟩,⟨Z3319,(R Z7504 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z437 65),(R Z5038 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1493,(R Z6060 u94 94),Z1493,Z1493⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),Z6839,(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨Z3619,Z7630,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z656 79),(R Z5215 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1834 36),Z6328,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2908 u88 88),(R Z7068 u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z3868,Z7764,Z3868,Z3868⟩⟩,⟨⟨(R u79 Z790 79),Z5491,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2144,(R Z6518 u94 94),Z2144,Z2144⟩,⟨(R u127 Z3151 127),(R Z7308 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4544⟩⟩,⟨⟨⟨Z247,Z4916,Z247,Z247⟩,⟨Z1277,(R (R Z5810 u38 38) u102 102),Z1277,Z1277⟩,⟨(R (R Z2400 u102 102) u112 112),Z6767,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3415,(R Z7523 u88 88),Z3415,Z3415⟩⟩,⟨⟨Z486,(R (R Z5069 u84 84) u112 112),Z486,Z486⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6108,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2764,Z6868,Z2764,Z2764⟩,⟨Z3684,Z7653,Z3684,Z3684⟩⟩,⟨⟨Z702,(R Z5255 u84 84),Z702,Z702⟩,⟨Z2006,(R Z6368 u88 88),Z2006,Z2006⟩,⟨(R u113 Z2958 113),(R Z7089 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4036 u112 112),Z7837,(R Z4036 u112 112),(R Z4036 u112 112)⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5607,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u108 Z2173 108),Z6558,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3200,(R Z7346 u94 94),Z3200,Z3200⟩,Z4684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4720 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z975,Z5625,Z975,Z975⟩,⟨(R u108 Z2178 108),Z6568,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3215,Z7358,Z3215,Z3215⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4925 u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5847 u112 112),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6775,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,(R Z7529 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z498,(R (R Z5093 u38 38) u102 102),Z498,Z498⟩,⟨Z1618,Z6118,Z1618,Z1618⟩,⟨(R (R Z2779 u22 22) u38 38),Z6881,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3706,Z7675,Z3706,Z3706⟩⟩,⟨⟨Z712,(R Z5262 u84 84),Z712,Z712⟩,⟨Z2024,(R Z6380 u88 88),Z2024,Z2024⟩,⟨(R (R Z2988 u26 26) u60 60),Z7097,(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩,(R (R Z4085 u38 38) u102 102)⟩⟩,⟨⟨⟨Z88,(R Z4773 u84 84),Z88,Z88⟩,⟨(R u86 Z1052 86),(R (R Z5673 u38 38) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6640,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u127 Z3250 127),(R Z7410 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4982 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1389,(R Z5988 u94 94),Z1389,Z1389⟩,⟨(R u113 Z2535 113),(R Z6799 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3524,(R Z7556 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z556 79),Z5140,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6160,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2841 127),(R Z6952 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3764,(R Z7702 u94 94),Z3764,Z3764⟩⟩,⟨⟨(R u79 Z745 79),(R Z5297 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2066,Z6434,Z2066,Z2066⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7129,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,(R Z4204 u84 84)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4838,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1168,(R Z5728 u112 112),Z1168,Z1168⟩,⟨Z2340,Z6712,Z2340,Z2340⟩,⟨(R u63 Z3268 63),(R Z7489 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z400 u88 88),Z5009,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u124 (R u90 Z1436 90) 124),Z6030,(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨(R u113 Z2632 113),Z6822,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3595,Z7590,Z3595,Z3595⟩⟩,⟨⟨(R u108 Z609 108),Z5175,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1814 u100 100),Z6290,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2884,Z6999,Z2884,Z2884⟩,⟨Z3830,Z7745,Z3830,Z3830⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5455 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2121,Z6478,Z2121,Z2121⟩,⟨(R u124 (R u108 Z3111 108) 124),Z7156,(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4873 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1204 u22 22),(R (R Z5793 u38 38) u102 102),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2364,(R Z6737 u94 94),Z2364,Z2364⟩,⟨Z3326,(R Z7510 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z449 65),Z5050,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,Z6068,Z1503,Z1503⟩,⟨(R u113 Z2727 113),Z6845,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3639,(R Z7636 u94 94),Z3639,Z3639⟩⟩,⟨⟨Z669,(R Z5235 u84 84),Z669,Z669⟩,⟨(R Z1894 u38 38),Z6344,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2920 49),Z7075,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3879,Z7779,Z3879,Z3879⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5587,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2155,(R Z6528 u94 94),Z2155,Z2155⟩,⟨(R u127 Z3163 127),(R Z7317 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R (R Z4608 u38 38) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4736,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,(R Z5647 u112 112),Z979,Z979⟩,⟨Z2182,Z6586,Z2182,Z2182⟩,⟨(R Z3225 u94 94),Z7367,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4930 u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 Z1330 90),(R Z5863 u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2477 u44 44),Z6780,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3456,(R Z7535 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z512,Z5101,Z512,Z512⟩,⟨Z1629,(R Z6126 u94 94),Z1629,Z1629⟩,⟨(R u86 Z2794 86),Z6888,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3721,Z7684,Z3721,Z3721⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5277 u38 38) u84 84) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2029,(R Z6394 u88 88),Z2029,Z2029⟩,⟨(R u124 Z2992 124),Z7101,(R u124 Z2992 124),(R u124 Z2992 124)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4781 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5683 u112 112),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2295,Z6660,Z2295,Z2295⟩,⟨(R u127 Z3254 127),(R Z7440 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z353,Z4990,Z353,Z353⟩,⟨Z1394,Z5996,Z1394,Z1394⟩,⟨(R u49 Z2543 49),(R Z6804 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3546,(R Z7564 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z567,Z5145,Z567,Z567⟩,⟨Z1712,Z6234,Z1712,Z1712⟩,⟨(R u127 Z2850 127),Z6961,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3773,(R Z7716 u94 94),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z749 79),(R Z5311 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6442,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3056 127),Z7134,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4212 u84 84)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4850 u38 38) u102 102),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1180 u88 88),Z5735,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2344,Z6719,Z2344,Z2344⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7497 u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z5023 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1454,Z6042,Z1454,Z1454⟩,⟨(R u113 Z2636 113),(R Z6830 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3602,Z7596,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z621 15),(R Z5187 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1821 36),Z6298,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2891,Z7034,Z2891,Z2891⟩,⟨Z3845,Z7752,Z3845,Z3845⟩⟩,⟨⟨(R u15 Z766 15),(R Z5460 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2133,Z6492,Z2133,Z2133⟩,⟨(R u124 (R u108 Z3116 108) 124),Z7162,(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩,Z4444⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4888,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1260 u26 26),(R (R Z5801 u38 38) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2384,Z6741,Z2384,Z2384⟩,⟨Z3376,(R (R Z7515 u88 88) u94 94),Z3376,Z3376⟩⟩,⟨⟨Z459,(R Z5058 u84 84),Z459,Z459⟩,⟨(R (R Z1522 u22 22) u26 26),Z6088,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2738 113),Z6850,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3656,(R Z7642 u94 94),Z3656,Z3656⟩⟩,⟨⟨Z689,(R Z5241 u84 84),Z689,Z689⟩,⟨(R Z1920 u102 102),(R Z6352 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2943 113),Z7081,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3976,Z7795,Z3976,Z3976⟩⟩,⟨⟨Z935,Z5597,Z935,Z935⟩,⟨(R u108 Z2164 108),Z6536,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3175,Z7333,Z3175,Z3175⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4751 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z5655,Z989,Z989⟩,⟨(R Z2212 u44 44),Z6596,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3229 u94 94),Z7392,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4936 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,Z5956,Z1343,Z1343⟩,⟨(R u49 Z2511 49),Z6791,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3500,(R Z7545 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z531 15),Z5124,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1654 u88 88) u94 94),Z6134,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u63 Z2811 63),Z6900,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3739,(R Z7690 u94 94),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R (R Z5281 u38 38) u84 84) u102 102) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z2037 36),Z6402,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u90 Z2998 90),Z7108,(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R (R Z4156 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4806,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z5706,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2326,Z6690,Z2326,Z2326⟩,⟨(R u127 Z3258 127),Z7449,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z378,Z4999,Z378,Z378⟩,⟨Z1411,Z6016,Z1411,Z1411⟩,⟨(R u49 Z2549 49),Z6811,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3559,(R Z7578 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5159 u38 38) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z6248,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨Z2871,Z6979,Z2871,Z2871⟩,⟨Z3810,(R Z7730 u94 94),Z3810,Z3810⟩⟩,⟨⟨(R u79 Z753 79),Z5440,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2096,(R Z6450 u94 94),Z2096,Z2096⟩,⟨(R u127 Z3063 127),Z7141,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4855 u112 112),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1189,Z5742,Z1189,Z1189⟩,⟨Z2349,Z6725,Z2349,Z2349⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7501 u88 88) u94 94),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5028 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1490,Z6052,Z1490,Z1490⟩,⟨(R u36 Z2666 36),(R Z6836 u94 94),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3616,Z7622,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z646 79),(R Z5210 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1828 36),Z6312,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2902,Z7058,Z2902,Z2902⟩,⟨Z3854,Z7757,Z3854,Z3854⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2141,(R Z6500 u94 94),Z2141,Z2141⟩,⟨(R u63 Z3127 63),Z7171,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4504⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4909,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1267 90),(R (R Z5806 u38 38) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2397 u112 112),Z6746,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3397,(R (R Z7520 u88 88) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z5064 u38 38) u84 84) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6098,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2745 113),Z6862,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3670,Z7648,Z3670,Z3670⟩⟩,⟨⟨Z695,(R Z5247 u84 84),Z695,Z695⟩,⟨Z1978,(R Z6362 u88 88),Z1978,Z1978⟩,⟨(R u113 Z2953 113),(R Z7085 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R (R Z4016 u38 38) u102 102),Z7828,(R (R Z4016 u38 38) u102 102),(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨Z961,Z5602,Z961,Z961⟩,⟨Z2169,Z6546,Z2169,Z2169⟩,⟨Z3196,Z7340,Z3196,Z3196⟩,(R Z4660 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1045 u22 22),(R Z5659 u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 Z2219 108),Z6620,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3241 63),(R Z7401 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4963,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,(R Z5974 u88 88),Z1369,Z1369⟩,⟨(R u113 Z2530 113),(R (R Z6795 u88 88) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3517,(R Z7550 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z545 79),Z5131,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6146,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2826 63),Z6936,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3760,(R Z7695 u94 94),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z741 15),(R Z5289 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z2047 36),Z6412,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u90 Z3010 90),(R Z7121 u94 94),(R u90 Z3010 90),(R u90 Z3010 90)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4826,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1151,(R (R Z5720 u38 38) u102 102),Z1151,Z1151⟩,⟨Z2330,Z6700,Z2330,Z2330⟩,⟨(R u127 Z3262 127),Z7458,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z390,Z5005,Z390,Z390⟩,⟨(R u124 Z1427 124),Z6025,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u49 Z2610 49),Z6817,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R Z7586 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z602,(R (R Z5164 u38 38) u102 102),Z602,Z602⟩,⟨Z1809,Z6268,Z1809,Z1809⟩,⟨Z2880,Z6993,Z2880,Z2880⟩,⟨Z3816,Z7737,Z3816,Z3816⟩⟩,⟨⟨Z758,Z5448,Z758,Z758⟩,⟨Z2112,Z6462,Z2112,Z2112⟩,⟨(R u124 Z3106 124),Z7151,(R u124 Z3106 124),(R u124 Z3106 124)⟩,(R Z4252 u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z4869 u38 38) u102 102),Z194,Z194⟩,⟨Z1199,Z5751,Z1199,Z1199⟩,⟨Z2355,Z6730,Z2355,Z2355⟩,⟨Z3320,(R Z7505 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z440 65),Z5039,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1494 u94 94),Z6061,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2700,Z6840,Z2700,Z2700⟩,⟨Z3620,Z7631,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z657 79),(R Z5217 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1837 36),Z6334,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2909 u88 88),Z7069,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3873,Z7765,Z3873,Z3873⟩⟩,⟨⟨(R u79 Z792 79),Z5502,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2145,(R Z6520 u94 94),Z2145,Z2145⟩,⟨(R u127 Z3152 127),(R (R Z7309 u88 88) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4592 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4917 u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1287 u81 81),(R (R (R Z5811 u38 38) u102 102) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6768 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3417,(R Z7524 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u90 Z488 90),(R Z5070 u84 84),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6110,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2775 u22 22),Z6870,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3697,Z7654,Z3697,Z3697⟩⟩,⟨⟨Z704,(R Z5257 u84 84),Z704,Z704⟩,⟨Z2007,(R Z6370 u88 88),Z2007,Z2007⟩,⟨Z2961,(R Z7091 u88 88),Z2961,Z2961⟩,⟨Z4040,Z7839,Z4040,Z4040⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z5618 u38 38) u102 102),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u108 Z2174 108),Z6560,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3201,(R Z7349 u94 94),Z3201,Z3201⟩,(R Z4696 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4728,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,(R Z5634 u112 112),Z976,Z976⟩,⟨Z2179,Z6572,Z2179,Z2179⟩,⟨Z3217,Z7359,Z3217,Z3217⟩⟩,⟨⟨Z275,(R Z4926 u84 84),Z275,Z275⟩,⟨(R u90 Z1324 90),(R Z5849 u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6776,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3436,(R Z7530 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u90 Z501 90),Z5095,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1623,Z6120,Z1623,Z1623⟩,⟨Z2781,Z6882,Z2781,Z2781⟩,⟨Z3710,Z7677,Z3710,Z3710⟩⟩,⟨⟨Z715,(R (R Z5264 u84 84) u112 112),Z715,Z715⟩,⟨Z2025,(R Z6386 u88 88),Z2025,Z2025⟩,⟨(R (R Z2989 u26 26) u60 60),Z7098,(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩,(R (R Z4087 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1053 86),(R (R (R Z5676 u38 38) u102 102) u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6644,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u127 Z3251 127),Z7420,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4984,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1390,Z5990,Z1390,Z1390⟩,⟨(R u113 Z2537 113),(R Z6800 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3525,(R Z7561 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z557 79),Z5141,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6164,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2846 127),(R Z6955 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3765,(R Z7704 u94 94),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5303 u84 84) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6436,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7130,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,(R Z4208 u84 84)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z4840 u38 38) u102 102),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R Z1176 u88 88),Z5729,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2341,Z6713,Z2341,Z2341⟩,⟨(R u63 Z3272 63),(R (R Z7490 u88 88) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z402 u88 88),Z5011,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u124 Z1439 124),Z6032,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨(R u113 Z2633 113),Z6825,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3596,Z7593,Z3596,Z3596⟩⟩,⟨⟨(R u108 Z611 108),Z5177,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1815 u100 100),Z6292,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2885,Z7000,Z2885,Z2885⟩,⟨Z3831,Z7746,Z3831,Z3831⟩⟩,⟨⟨(R u15 Z763 15),Z5456,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2125,Z6484,Z2125,Z2125⟩,⟨(R u124 (R u108 Z3113 108) 124),Z7157,(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩,(R Z4356 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4875 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1205 u22 22),(R (R Z5797 u38 38) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2367,Z6738,Z2367,Z2367⟩,⟨Z3327,(R Z7511 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z450 65),(R Z5051 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1504,Z6072,Z1504,Z1504⟩,⟨(R u113 Z2731 113),Z6846,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3641,(R Z7639 u94 94),Z3641,Z3641⟩⟩,⟨⟨Z671,(R Z5236 u84 84),Z671,Z671⟩,⟨(R Z1896 u38 38),Z6346,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2921 49),Z7076,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3880,Z7783,Z3880,Z3880⟩⟩,⟨⟨Z917,(R (R Z5589 u38 38) u102 102),Z917,Z917⟩,⟨Z2156,(R Z6530 u94 94),Z2156,Z2156⟩,⟨(R u127 Z3164 127),(R Z7319 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4612 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4740,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R Z5649 u112 112),Z980,Z980⟩,⟨Z2187,Z6588,Z2187,Z2187⟩,⟨(R Z3226 u94 94),Z7379,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R Z4931 u84 84),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5865 u112 112),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2478,Z6783,Z2478,Z2478⟩,⟨Z3458,(R Z7536 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z518 15),Z5116,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1630,(R Z6128 u94 94),Z1630,Z1630⟩,⟨(R (R Z2800 u102 102) u114 114),Z6891,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3733,Z7687,Z3733,Z3733⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z5278 u38 38) u84 84) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z2030,(R Z6396 u88 88),Z2030,Z2030⟩,⟨(R u124 Z2994 124),Z7103,(R u124 Z2994 124),(R u124 Z2994 124)⟩,(R Z4108 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4783 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5692,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2300,Z6664,Z2300,Z2300⟩,⟨(R u127 Z3255 127),Z7444,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z365,Z4991,Z365,Z365⟩,⟨Z1399,Z6002,Z1399,Z1399⟩,⟨(R u49 Z2544 49),(R Z6805 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3547,(R Z7565 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z579,Z5147,Z579,Z579⟩,⟨(R u36 Z1727 36),(R Z6238 u88 88),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u127 Z2852 127),Z6968,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3774,(R Z7717 u94 94),Z3774,Z3774⟩⟩,⟨⟨(R u79 Z750 79),Z5431,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6444,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3057 127),Z7135,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R (R Z4220 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4851,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1181,Z5737,Z1181,Z1181⟩,⟨Z2345,(R Z6720 u94 94),Z2345,Z2345⟩,⟨(R u127 Z3292 127),(R Z7498 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z406,(R (R Z5024 u38 38) u102 102),Z406,Z406⟩,⟨Z1468,Z6044,Z1468,Z1468⟩,⟨Z2645,(R Z6832 u94 94),Z2645,Z2645⟩,⟨Z3613,Z7609,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z622 15),(R Z5189 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1822 36),Z6302,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2896,Z7035,Z2896,Z2896⟩,⟨Z3847,Z7753,Z3847,Z3847⟩⟩,⟨⟨(R u15 Z767 15),Z5461,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2134,(R Z6494 u94 94),Z2134,Z2134⟩,⟨(R u124 (R u108 Z3117 108) 124),Z7167,(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩,(R Z4456 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4900 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1262 90),(R (R Z5802 u38 38) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2393,Z6742,Z2393,Z2393⟩,⟨Z3378,(R (R Z7516 u88 88) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z472,(R Z5060 u84 84),Z472,Z472⟩,⟨(R (R Z1525 u22 22) u26 26),Z6092,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2739 113),Z6853,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3661,Z7643,Z3661,Z3661⟩⟩,⟨⟨Z690,(R (R Z5243 u84 84) u112 112),Z690,Z690⟩,⟨(R Z1922 u102 102),(R Z6354 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2946 113),(R Z7082 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R Z3984 u84 84),Z7799,(R Z3984 u84 84),(R Z3984 u84 84)⟩⟩,⟨⟨Z940,(R (R Z5599 u38 38) u102 102),Z940,Z940⟩,⟨(R u108 Z2165 108),Z6538,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3177,Z7334,Z3177,Z3177⟩,(R Z4636 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4756,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z990,Z5656,Z990,Z990⟩,⟨(R Z2214 u44 44),Z6600,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3233 63),Z7396,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4955,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1362,Z5960,Z1362,Z1362⟩,⟨(R u49 Z2515 49),Z6792,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3501,(R Z7546 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z539 79),Z5126,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1655 u94 94),Z6136,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 Z2814 63),Z6920,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3756,(R Z7691 u94 94),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5282 u38 38) u84 84) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2038,Z6404,Z2038,Z2038⟩,⟨(R u124 Z3003 124),Z7112,(R u124 Z3003 124),(R u124 Z3003 124)⟩,Z4164⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4807,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R (R Z5717 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2327,Z6692,Z2327,Z2327⟩,⟨(R u127 Z3259 127),Z7450,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z380,Z5001,Z380,Z380⟩,⟨(R u90 Z1421 90),Z6018,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2596 49),Z6812,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3560,(R Z7579 u94 94),Z3560,Z3560⟩⟩,⟨⟨Z593,(R (R Z5160 u38 38) u102 102),Z593,Z593⟩,⟨Z1765,(R Z6250 u94 94),Z1765,Z1765⟩,⟨Z2872,(R Z6982 u94 94),Z2872,Z2872⟩,⟨Z3811,(R Z7731 u94 94),Z3811,Z3811⟩⟩,⟨⟨(R u79 Z754 79),Z5443,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2107,Z6454,Z2107,Z2107⟩,⟨(R u124 Z3099 124),Z7142,(R u124 Z3099 124),(R u124 Z3099 124)⟩,(R Z4236 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z4856,(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z1190,Z5746,Z1190,Z1190⟩,⟨Z2351,Z6727,Z2351,Z2351⟩,⟨(R u127 Z3299 127),(R Z7502 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5032 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1491,Z6054,Z1491,Z1491⟩,⟨(R Z2669 u60 60),(R Z6837 u94 94),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3617,Z7628,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z647 79),(R Z5211 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u36 Z1830 36),Z6316,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2906,Z7062,Z2906,Z2906⟩,⟨Z3861,Z7758,Z3861,Z3861⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5478 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2142,(R Z6504 u94 94),Z2142,Z2142⟩,⟨(R u63 Z3128 63),Z7172,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4520 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4910,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1268 90),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6747,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3399,(R (R Z7521 u88 88) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R Z484 u26 26),(R Z5066 u84 84),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6100,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2750,Z6863,Z2750,Z2750⟩,⟨Z3680,Z7649,Z3680,Z3680⟩⟩,⟨⟨Z696,(R (R (R Z5249 u38 38) u84 84) u102 102),Z696,Z696⟩,⟨Z2002,(R Z6364 u88 88),Z2002,Z2002⟩,⟨(R u113 Z2955 113),(R Z7086 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z4020,Z7831,Z4020,Z4020⟩⟩,⟨⟨Z962,(R Z5604 u112 112),Z962,Z962⟩,⟨Z2171,Z6548,Z2171,Z2171⟩,⟨Z3197,(R Z7343 u94 94),Z3197,Z3197⟩,Z4664⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4769 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1046 u22 22),Z5660,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2223 108),Z6624,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3247 63),(R Z7404 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4965,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1370,Z5982,Z1370,Z1370⟩,⟨(R u113 Z2531 113),(R Z6796 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3519,(R Z7551 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z550 79),(R Z5134 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6148,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2834 127),(R Z6947 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3761,(R Z7696 u94 94),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z742 79),(R Z5292 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z2048 36),Z6416,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3031 63),(R Z7125 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4180⟩⟩,⟨⟨⟨Z139,Z4827,Z139,Z139⟩,⟨Z1153,(R (R (R Z5721 u38 38) u102 102) u112 112),Z1153,Z1153⟩,⟨Z2331,Z6704,Z2331,Z2331⟩,⟨(R u127 Z3263 127),Z7470,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z392,Z5006,Z392,Z392⟩,⟨(R u124 Z1430 124),Z6026,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u113 Z2621 113),(R Z6818 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3579,(R Z7587 u94 94),Z3579,Z3579⟩⟩,⟨⟨(R u108 Z604 108),Z5167,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1810,Z6280,Z1810,Z1810⟩,⟨Z2881,Z6995,Z2881,Z2881⟩,⟨Z3817,Z7738,Z3817,Z3817⟩⟩,⟨⟨(R u15 Z759 15),(R Z5450 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2115,Z6466,Z2115,Z2115⟩,⟨(R u124 (R u108 Z3107 108) 124),Z7152,(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩,Z4320⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4870 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1200,(R (R Z5789 u38 38) u102 102),Z1200,Z1200⟩,⟨Z2358,Z6732,Z2358,Z2358⟩,⟨Z3323,(R Z7506 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z441 65),Z5041,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1495 u94 94),Z6062,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2706 49),Z6841,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3632,Z7632,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5218 u84 84) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R u36 Z1839 36) u44 44),Z6336,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R Z2910 u88 88),Z7072,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3874,Z7766,Z3874,Z3874⟩⟩,⟨⟨(R Z810 u112 112),(R Z5503 u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2146,(R Z6522 u94 94),Z2146,Z2146⟩,⟨(R u127 Z3153 127),(R Z7310 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4596 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4918,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6769,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3418,(R Z7525 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u90 Z491 90),(R Z5072 u84 84),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6112,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6873,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3701,Z7657,Z3701,Z3701⟩⟩,⟨⟨Z706,(R (R (R Z5259 u38 38) u84 84) u102 102),Z706,Z706⟩,⟨Z2009,(R Z6372 u88 88),Z2009,Z2009⟩,⟨Z2965,(R Z7092 u88 88),Z2965,Z2965⟩,⟨(R Z4056 u84 84),Z7841,(R Z4056 u84 84),(R Z4056 u84 84)⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R (R Z5621 u38 38) u102 102) u112 112),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u108 Z2175 108),Z6562,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3208,(R Z7350 u94 94),Z3208,Z3208⟩,Z4700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z977,Z5637,Z977,Z977⟩,⟨Z2180,Z6576,Z2180,Z2180⟩,⟨Z3220,Z7360,Z3220,Z3220⟩⟩,⟨⟨(R u86 Z276 86),(R (R (R Z4928 u38 38) u84 84) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5851,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6778,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3437,(R Z7532 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u90 Z504 90),Z5096,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1624,Z6122,Z1624,Z1624⟩,⟨(R u86 Z2783 86),Z6883,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3716,Z7682,Z3716,Z3716⟩⟩,⟨⟨(R Z718 u94 94),(R Z5265 u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z2027,(R Z6388 u88 88),Z2027,Z2027⟩,⟨(R Z2990 u26 26),Z7099,(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R (R Z4088 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4777 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1057 86),(R (R Z5677 u38 38) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6652,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u127 Z3252 127),Z7422,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4987 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1392,Z5992,Z1392,Z1392⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6802 u88 88),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3536,(R Z7562 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z562,Z5142,Z562,Z562⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6166,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2847 127),(R Z6956 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3769,(R Z7709 u94 94),Z3769,Z3769⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5307 u84 84) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6438,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7131,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R Z4209 u84 84)⟩⟩,⟨⟨⟨Z158,(R Z4845 u112 112),Z158,Z158⟩,⟨(R Z1177 u88 88),Z5731,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2342,Z6715,Z2342,Z2342⟩,⟨(R u63 Z3273 63),(R Z7491 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z5021 u38 38) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1447,Z6038,Z1447,Z1447⟩,⟨(R u113 Z2634 113),Z6826,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3598,Z7594,Z3598,Z3598⟩⟩,⟨⟨Z612,(R Z5183 u112 112),Z612,Z612⟩,⟨Z1817,(R Z6294 u88 88),Z1817,Z1817⟩,⟨Z2886,Z7026,Z2886,Z2886⟩,⟨Z3832,Z7747,Z3832,Z3832⟩⟩,⟨⟨(R u15 Z764 15),Z5457,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2130,Z6486,Z2130,Z2130⟩,⟨(R u124 (R u108 Z3114 108) 124),Z7159,(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩,(R (R Z4436 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4885 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1235,(R (R (R Z5798 u38 38) u102 102) u112 112),Z1235,Z1235⟩,⟨Z2380,Z6739,Z2380,Z2380⟩,⟨Z3372,(R (R Z7512 u88 88) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z452 65),(R Z5053 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1510,Z6078,Z1510,Z1510⟩,⟨(R u113 Z2732 113),Z6847,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3652,(R Z7640 u94 94),Z3652,Z3652⟩⟩,⟨⟨Z677,(R (R (R Z5238 u38 38) u84 84) u102 102),Z677,Z677⟩,⟨(R Z1918 u102 102),Z6348,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2932 49),Z7078,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3881,Z7793,Z3881,Z3881⟩⟩,⟨⟨Z922,(R Z5594 u112 112),Z922,Z922⟩,⟨(R Z2159 u44 44),(R Z6532 u94 94),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3165 127),Z7331,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4620 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4742 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z987,Z5651,Z987,Z987⟩,⟨Z2189,Z6590,Z2189,Z2189⟩,⟨(R Z3227 u94 94),Z7380,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z300,(R (R Z4933 u84 84) u112 112),Z300,Z300⟩,⟨(R (R u90 Z1337 90) u94 94),Z5867,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R Z2479 u44 44),Z6784,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3460,(R Z7539 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5118 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1631,Z6130,Z1631,Z1631⟩,⟨Z2806,Z6895,Z2806,Z2806⟩,⟨Z3735,(R Z7688 u94 94),Z3735,Z3735⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z5279 u38 38) u84 84) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u36 Z2035 36),(R Z6398 u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u124 (R u90 Z2995 90) 124),Z7104,(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4802,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1112 86),(R Z5694 u112 112),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2318,Z6668,Z2318,Z2318⟩,⟨(R u127 Z3256 127),Z7445,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z372,(R (R Z4993 u38 38) u102 102),Z372,Z372⟩,⟨Z1400,Z6004,Z1400,Z1400⟩,⟨(R u49 Z2546 49),(R Z6807 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3553,(R Z7566 u88 88),Z3553,Z3553⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5157 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1737 u38 38),Z6242,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2859,Z6970,Z2859,Z2859⟩,⟨Z3794,(R Z7720 u94 94),Z3794,Z3794⟩⟩,⟨⟨(R u79 Z751 79),Z5432,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2083,Z6446,Z2083,Z2083⟩,⟨(R u127 Z3061 127),Z7136,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4224 u84 84)⟩⟩,⟨⟨⟨Z172,Z4852,Z172,Z172⟩,⟨Z1187,(R Z5739 u112 112),Z1187,Z1187⟩,⟨Z2347,Z6721,Z2347,Z2347⟩,⟨(R u127 Z3294 127),(R Z7499 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5025 u38 38) u102 102) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1470,(R Z6046 u88 88),Z1470,Z1470⟩,⟨Z2647,(R Z6833 u94 94),Z2647,Z2647⟩,⟨Z3614,Z7611,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z634 15),Z5191,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1824 36),(R Z6306 u94 94),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2897,(R Z7054 u88 88),Z2897,Z2897⟩,⟨Z3848,Z7755,Z3848,Z3848⟩⟩,⟨⟨(R u15 Z768 15),Z5463,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2135,(R Z6496 u94 94),Z2135,Z2135⟩,⟨(R u124 Z3119 124),Z7169,(R u124 Z3119 124),(R u124 Z3119 124)⟩,Z4460⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4902,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1264 90),(R (R (R Z5803 u38 38) u102 102) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6744,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3380,(R (R Z7518 u88 88) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R Z480 u26 26),(R Z5061 u84 84),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6094,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2743 113),Z6854,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3665,Z7645,Z3665,Z3665⟩⟩,⟨⟨Z691,(R Z5244 u84 84),Z691,Z691⟩,⟨Z1923,(R (R Z6358 u88 88) u94 94),Z1923,Z1923⟩,⟨(R u113 Z2947 113),(R Z7083 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3992,Z7816,Z3992,Z3992⟩⟩,⟨⟨Z941,Z5600,Z941,Z941⟩,⟨(R u108 Z2166 108),Z6540,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3194,Z7336,Z3194,Z3194⟩,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4757,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z995,Z5657,Z995,Z995⟩,⟨(R u108 Z2217 108),Z6608,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3234 63),(R Z7399 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4957 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1364,Z5966,Z1364,Z1364⟩,⟨(R u49 Z2518 49),(R Z6793 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3505,(R Z7548 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z543 79),Z5127,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z6140,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u63 Z2815 63),Z6922,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3758,(R Z7693 u94 94),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5284 u38 38) u84 84) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2039,(R Z6406 u94 94),Z2039,Z2039⟩,⟨(R u124 (R u90 Z3004 90) 124),Z7117,(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩,Z4169⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4810,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1130,(R (R Z5718 u38 38) u102 102),Z1130,Z1130⟩,⟨Z2328,Z6696,Z2328,Z2328⟩,⟨(R u127 Z3260 127),Z7451,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z383,(R (R Z5003 u38 38) u102 102),Z383,Z383⟩,⟨(R u90 Z1423 90),Z6022,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2597 49),Z6815,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3561,(R Z7584 u94 94),Z3561,Z3561⟩⟩,⟨⟨(R u108 Z595 108),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u36 Z1770 36),Z6256,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2875,(R Z6989 u94 94),Z2875,Z2875⟩,⟨Z3813,Z7734,Z3813,Z3813⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5445 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2108,Z6456,Z2108,Z2108⟩,⟨(R u124 (R u108 Z3100 108) 124),Z7144,(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩,(R (R Z4240 u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z4858,(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨Z1191,(R Z5747 u112 112),Z1191,Z1191⟩,⟨Z2352,Z6728,Z2352,Z2352⟩,⟨Z3317,(R Z7503 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z434 65),Z5037,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1492,(R Z6058 u94 94),Z1492,Z1492⟩,⟨(R u124 Z2678 124),(R Z6838 u94 94),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3618,Z7629,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5213 u38 38) u84 84) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1831 36),Z6326,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2907 u88 88),Z7067,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3866,Z7763,Z3866,Z3866⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z5480 u38 38) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2143,(R Z6510 u94 94),Z2143,Z2143⟩,⟨(R u63 Z3140 63),(R Z7307 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4540 u112 112)⟩⟩,⟨⟨⟨Z244,(R (R Z4912 u38 38) u102 102),Z244,Z244⟩,⟨(R u90 Z1271 90),(R (R Z5808 u38 38) u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2399 u102 102),(R Z6765 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3412,(R Z7522 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R Z485 u26 26),(R Z5068 u84 84),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6106,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2753,Z6866,Z2753,Z2753⟩,⟨Z3683,Z7651,Z3683,Z3683⟩⟩,⟨⟨Z697,(R (R Z5254 u84 84) u112 112),Z697,Z697⟩,⟨Z2004,(R Z6366 u88 88),Z2004,Z2004⟩,⟨(R u113 Z2956 113),(R Z7088 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z4028,Z7832,Z4028,Z4028⟩⟩,⟨⟨Z963,Z5605,Z963,Z963⟩,⟨Z2172,Z6556,Z2172,Z2172⟩,⟨Z3198,(R Z7344 u94 94),Z3198,Z3198⟩,(R Z4680 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4771 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1048 u22 22),Z5662,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2224 108),Z6628,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3248 127),(R Z7407 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4979,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,Z5984,Z1382,Z1382⟩,⟨(R u113 Z2532 113),(R Z6797 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3521,(R Z7553 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z551 79),Z5135,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6154,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2837 127),(R (R Z6948 u88 88) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3762,(R Z7698 u94 94),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5294 u84 84) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z2049 36),Z6424,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3036 63),(R Z7127 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4188⟩⟩,⟨⟨⟨Z141,(R (R Z4829 u38 38) u102 102),Z141,Z141⟩,⟨Z1154,(R (R Z5722 u38 38) u102 102),Z1154,Z1154⟩,⟨Z2338,Z6708,Z2338,Z2338⟩,⟨(R u63 Z3266 63),Z7486,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z394,Z5007,Z394,Z394⟩,⟨(R u90 Z1432 90),Z6027,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2623 113),Z6819,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3589,Z7588,Z3589,Z3589⟩⟩,⟨⟨(R u108 Z606 108),Z5173,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1812 u100 100),Z6286,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2882,Z6997,Z2882,Z2882⟩,⟨Z3823,Z7739,Z3823,Z3823⟩⟩,⟨⟨(R u15 Z760 15),Z5451,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2116,Z6468,Z2116,Z2116⟩,⟨(R u124 Z3108 124),Z7154,(R u124 Z3108 124),(R u124 Z3108 124)⟩,(R (R Z4336 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4871 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1201,(R (R Z5790 u38 38) u102 102),Z1201,Z1201⟩,⟨Z2360,(R Z6734 u88 88),Z2360,Z2360⟩,⟨Z3324,(R Z7508 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z446 65),(R Z5043 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1496 u94 94),Z6063,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2707 49),Z6842,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3635,(R Z7633 u94 94),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z659 79),(R Z5219 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6340,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R Z2911 u88 88),Z7073,(R Z2911 u88 88),(R Z2911 u88 88)⟩,⟨Z3875,Z7767,Z3875,Z3875⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5505 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2153,(R Z6524 u94 94),Z2153,Z2153⟩,⟨(R u127 Z3154 127),(R Z7313 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4920,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 Z1317 90),(R (R Z5815 u38 38) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6770,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3420,(R Z7527 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z492,Z5090,Z492,Z492⟩,⟨Z1606,(R Z6114 u88 88),Z1606,Z1606⟩,⟨(R (R Z2777 u22 22) u38 38),Z6878,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3703,Z7669,Z3703,Z3703⟩⟩,⟨⟨Z708,(R Z5260 u84 84),Z708,Z708⟩,⟨Z2010,(R Z6374 u88 88),Z2010,Z2010⟩,⟨(R Z2986 u60 60),(R Z7093 u88 88),(R Z2986 u60 60),(R Z2986 u60 60)⟩,⟨Z4064,Z7850,Z4064,Z4064⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z5622 u38 38) u102 102),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u108 Z2176 108),Z6564,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3209,Z7353,Z3209,Z3209⟩,Z4708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25768 ok25768)
