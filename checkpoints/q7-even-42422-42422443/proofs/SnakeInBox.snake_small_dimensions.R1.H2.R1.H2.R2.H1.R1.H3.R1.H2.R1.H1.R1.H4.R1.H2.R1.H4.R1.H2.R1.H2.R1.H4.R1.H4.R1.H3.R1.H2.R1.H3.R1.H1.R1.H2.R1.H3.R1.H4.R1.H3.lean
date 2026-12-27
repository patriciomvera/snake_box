import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s26019 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211625) (lf 1044950569250865232) (lf 90117)) (node (lf 1035927981531652258) (lf 981863891926204432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5973254153) (lf 1004406080123928584) (lf 5973254153) (lf 5973254153)) (node (lf 16108044492) (lf 738667310071709708) (lf 16108044492) (lf 16108044492))) (node (node (lf 11476885643) (lf 107212853379100) (lf 11476885643) (lf 11476885643)) (node (lf 102816619602099) (lf 131948911886376) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448785) (lf 1004403883113906214) (lf 5436448785) (lf 5436448785)) (node (lf 7986667575) (lf 6789203550022498926628) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286277) (lf 918841538044854318) (lf 1286277) (lf 1286277)) (node (lf 106115288719541) (lf 98961684070444) (lf 106115288719541) (lf 106115288719541)) (node (lf 12765561280206010400794) (lf 1004413780731969604) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2105583) (lf 7231925411090868355114) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 107215269625920) (lf 270359) (lf 270359)) (node (lf 1564735) (lf 864790090139303988) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 6789140484234552836104) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 8117450201319434911804) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 837755296490553372) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813212455051) (lf 1004393985764278284) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040714415) (lf 7748398199865981878284) (lf 16040714415) (lf 16040714415))) (node (node (lf 112710479126669) (lf 107214597963816) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538930286629) (lf 981883680853491752) (lf 33538930286629) (lf 33538930286629)) (node (lf 102158438002440724053245970) (lf 1099000915765919782) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 113643749955258445950943320) (lf 8560136017098110894116) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1237129) (lf 837768497676632116) (lf 1237129) (lf 1237129)) (node (lf 94905178124558541550600218) (lf 918839882200645676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869901) (lf 1004423676470984774) (lf 6241869901) (lf 6241869901)) (node (lf 1056889) (lf 990885382684540970) (lf 1056889) (lf 1056889))) (node (node (lf 1237135) (lf 13087244372) (lf 1237135) (lf 1237135)) (node (lf 17248559293) (lf 864791189650931766) (lf 17248559293) (lf 17248559293)) (node (lf 1876165) (lf 6936741458422261956616) (lf 1876165) (lf 1876165)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 734172510832263184) (lf 13221601413) (lf 13221601413)) (node (lf 33538124849165) (lf 7084369465202851627036) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140365) (lf 1044940126306500620) (lf 51132727140365) (lf 51132727140365)) (node (lf 16577896691) (lf 882782498147827724) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 13087244328) (lf 13892706443) (lf 13892706443)) (node (lf 16443220149) (lf 918839882200645672) (lf 16443220149) (lf 16443220149)) (node (lf 64327403610181) (lf 1099000916571226162) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445854497302812360888) (lf 9002983975657512042532) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107144219) (lf 107214598209590) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026805) (lf 117653516222508) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718491165) (lf 120952453726271) (lf 68725718491165) (lf 68725718491165)) (node (lf 3350935) (lf 1098976173398556722) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 702640715028725776) (lf 1319057) (lf 1319057)) (node (lf 1026932878448541828) (lf 927853679062138956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266164902) (lf 7305757404690416893960) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260747) (lf 8560235113882099269700) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 1080971122617221136) (lf 1122313) (lf 1122313)) (node (lf 16174817455) (lf 981870486714220572) (lf 16174817455) (lf 16174817455)) (node (lf 12322785372643846045710) (lf 1004413778584485924) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 66528305913909) (lf 6789149506826970382372) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 720655664502898824) (lf 117658683621420) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 8322187304) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1099000916973879352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 7231970444888118886438) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 1080971125435793466) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33538661785629) (lf 819750795330633774) (lf 33538661785629) (lf 33538661785629)) (node (lf 942181) (lf 1044957723592818776) (lf 942181) (lf 942181)) (node (lf 3473695) (lf 7969885253729721565240) (lf 3473695) (lf 3473695))) (node (node (lf 88255274414891845003001860) (lf 79170474704912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575395639430) (lf 117656066375764) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255266859) (lf 9002902895471056437256) (lf 8255266859) (lf 8255266859)) (node (lf 3473751) (lf 7969939304621831503942) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 1098997064119550032) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 810733698323644444) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047094281) (lf 1004411577682149384) (lf 7047094281) (lf 7047094281)) (node (lf 7584211023) (lf 8560027917512914272268) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 1080953531236483100) (lf 1155085) (lf 1155085)) (node (lf 6863008549520194945170) (lf 819750793317302312) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 663569) (lf 1004410480183771174) (lf 663569) (lf 663569)) (node (lf 16712130743) (lf 9002812838871671652388) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 107214061338670) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 837769590141796396) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439131) (lf 1004418178778546244) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056431) (lf 7969822195638356869162) (lf 2056431) (lf 2056431))) (node (node (lf 188431) (lf 981896882039767116) (lf 188431) (lf 188431)) (node (lf 516143) (lf 9150503893848021368884) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 738665111048454152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227955) (lf 8560181066288524214332) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 85767544471580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634004080183119200394) (lf 860290892316508172) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657386792662138960) (lf 9002776796880513089548) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 918820095555379338) (lf 107215269134376) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 101716973740197) (lf 837769590141796392) (lf 101716973740197) (lf 101716973740197)) (node (lf 981902380672499858) (lf 1004410480452206634) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955257345633878072) (lf 7969876235535350530084) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14563860617) (lf 927840490224205876) (lf 14563860617) (lf 14563860617)) (node (lf 103916399583387) (lf 981890277923356716) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605909) (lf 122609103142986) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056833) (lf 6936804531906789441586) (lf 1056833) (lf 1056833))) (node (node (lf 1826959) (lf 1080983770423492698) (lf 1826959) (lf 1826959)) (node (lf 581699) (lf 100063880314934) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 8560054936911655288840) (lf 15369543845) (lf 15369543845)) (node (lf 3473729) (lf 909834882237677636) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 89619861700624) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 837755298235498524) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 860278799299035172) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 891789697402585100) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 107214463729708) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 1080969471201902632) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 1004410481391730744) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854496202495295672) (lf 6936741474914936373286) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12550643867) (lf 1116992774085738550) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504365) (lf 8322187308) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510666272924) (lf 134153237332048) (lf 121510666272924) (lf 121510666272924)) (node (lf 3293453) (lf 846777890384609336) (lf 3293453) (lf 3293453))) (node (node (lf 352291) (lf 819734300642836496) (lf 352291) (lf 352291)) (node (lf 5302181895) (lf 1117004865827668044) (lf 5302181895) (lf 5302181895)) (node (lf 7584161833) (lf 7305793433487435923464) (lf 7584161833) (lf 7584161833)) (node (lf 3440975) (lf 9002983993249698086980) (lf 3440975) (lf 3440975)))) (node (node (node (lf 9731907717) (lf 89620666974236) (lf 9731907717) (lf 9731907717)) (node (lf 16107700398) (lf 981870488995971100) (lf 16107700398) (lf 16107700398)) (node (lf 999912930287337614) (lf 972882533879054372) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434676543674628493180980) (lf 7969741127546529169444) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570453523) (lf 136350381572140) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 1117024657037197352) (lf 1515577) (lf 1515577)) (node (lf 729175) (lf 1004413780195098684) (lf 729175) (lf 729175)) (node (lf 14020102025499227422780) (lf 9002857875967457067046) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12684861595) (lf 918841539252813888) (lf 12684861595) (lf 12684861595)) (node (lf 95507501207548606221221916) (lf 918829987132964910) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 106994141370981130044981282) (lf 1098999268176199772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 1044936275599687736) (lf 3227941) (lf 3227941))) (node (node (lf 125355399856260) (lf 8855247882485865283600) (lf 125355399856260) (lf 125355399856260)) (node (lf 7047012421) (lf 131949717749844) (lf 7047012421) (lf 7047012421)) (node (lf 1925323) (lf 1044909887320621064) (lf 1925323) (lf 1925323)) (node (lf 3490139) (lf 9002983994349209714758) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 8560262143176444936274) (lf 1335429)) (node (lf 57728185999399) (lf 918820090991149084) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033081294923) (lf 1004423672310235144) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449731119) (lf 6936723446222775697420) (lf 7449731119) (lf 7449731119))) (node (node (lf 42334217805837) (lf 107212853706780) (lf 42334217805837) (lf 42334217805837)) (node (lf 8929061901273685835922) (lf 1116988373152940072) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 50033618231379) (lf 122606687223846) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 7969822192339821985828) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237127) (lf 981891932828155950) (lf 1237127) (lf 1237127)) (node (lf 16711622837) (lf 1080963973643681836) (lf 16711622837) (lf 16711622837)) (node (lf 138003407790235) (lf 1044942878508122180) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023647) (lf 846770193803214890) (lf 2023647) (lf 2023647))) (node (node (lf 1319063) (lf 981897981551394894) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 981883680853753908) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 6272640657369000624136) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 1044938474622943292) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 837765199679471754) (lf 1116978477548273692) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388921925) (lf 1004411577950584844) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974511) (lf 8560117989505461846028) (lf 1974511) (lf 1974511))) (node (node (lf 3154255887) (lf 117658683621416) (lf 3154255887) (lf 3154255887)) (node (lf 134702322573477) (lf 1080963973643681832) (lf 134702322573477) (lf 134702322573477)) (node (lf 51133264076883) (lf 860288695843356722) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303956283625) (lf 8560181053094384680996) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1777801) (lf 98966986260532) (lf 1777801) (lf 1777801)) (node (lf 138001260109995) (lf 963882476215304236) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369941) (lf 1004423676739420234) (lf 8389369941) (lf 8389369941)) (node (lf 141303889133760) (lf 846774591849726002) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 4362346525) (lf 131954482577520) (lf 4362346525) (lf 4362346525)) (node (lf 1630403) (lf 1116994970223018042) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 7231952413996934955016) (lf 16040927463) (lf 16040927463)) (node (lf 3178821) (lf 9002920942854914785348) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 878301992559493136) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 9150449837458353291292) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832738501) (lf 860288694903832612) (lf 14832738501) (lf 14832738501)) (node (lf 16309182643) (lf 8117477196528920117260) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389081661512728588) (lf 107214866432044) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 65424633258023) (lf 963882476215304232) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748167) (lf 945860937456959544) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 9002812839971183280166) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 878307492936286266) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 1080983764853276716) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 1004423677276291154) (lf 1827023) (lf 1827023)) (node (lf 3490065) (lf 7305793459875714990136) (lf 3490065) (lf 3490065))) (node (node (lf 1400995) (lf 79170474672144) (lf 1400995) (lf 1400995)) (node (lf 56630687948871) (lf 981897974504915022) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803301) (lf 8117450172732132589576) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227987) (lf 7748542346939895201862) (lf 3227987) (lf 3227987)))) (node (node (node (lf 5033271307) (lf 878297595318222876) (lf 5033271307) (lf 5033271307)) (node (lf 16107700368) (lf 100059182366760) (lf 16107700368) (lf 16107700368)) (node (lf 5436465229) (lf 1044940127917113380) (lf 5436465229) (lf 5436465229)) (node (lf 1117027414004498612) (lf 6936741473815424745508) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1728659) (lf 810743601377476654) (lf 1728659) (lf 1728659)) (node (lf 35737953558569) (lf 819750793317302316) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901717) (lf 1004421476776607804) (lf 8120901717) (lf 8120901717)) (node (lf 1056887) (lf 8560172046994641551398) (lf 1056887) (lf 1056887))) (node (node (lf 14832378013) (lf 963877535526600768) (lf 14832378013) (lf 14832378013)) (node (lf 103916399665309) (lf 1080959575597416494) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876163) (lf 6051162634893771505672) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 9002983986652628320312) (lf 3162407) (lf 3162407))) (node (node (lf 30239724216359) (lf 7600977371862391160848) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436399625) (lf 1117012562677792858) (lf 5436399625) (lf 5436399625)) (node (lf 16846250187) (lf 8560262102494514708488) (lf 16846250187) (lf 16846250187)) (node (lf 3440993) (lf 945866977925791818) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 9003056058540317540434) (lf 1335431)) (node (lf 57727112224777) (lf 85770228793372) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233316286277107722) (lf 1099000913752653832) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 6789167508031340363788) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720907) (lf 107214061027368) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864371) (lf 918833285130780712) (lf 64325255864371) (lf 64325255864371)) (node (lf 50033483997203) (lf 1004423674323501094) (lf 50033483997203) (lf 50033483997203)) (node (lf 66528306077785) (lf 7231970443788607258660) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642899) (lf 1116999921649516590) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 102260219002924) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 1004413780866187334) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067569) (lf 882798990822244394) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269911) (lf 117660831105108) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705601568) (lf 981883683135504436) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443580645) (lf 7305658325498614562824) (lf 16443580645) (lf 16443580645)) (node (lf 3391803) (lf 8560280145480326545468) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 7084360458003596869660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 1004418175020449804) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 7969840193544191967244) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 131952334995496) (lf 9731956871) (lf 9731956871)) (node (lf 134702859493557) (lf 918836583665713192) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327672045651) (lf 1004410480989077554) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641107641) (lf 1044925280483409956) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14564139145) (lf 864791194952532022) (lf 14564139145) (lf 14564139145)) (node (lf 9224227824150620029082) (lf 112158508154924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369885) (lf 115461539381328) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 7969876243231931924530) (lf 3285391) (lf 3285391))) (node (node (lf 532513) (lf 6641530507245635469328) (lf 532513) (lf 532513)) (node (lf 97926681115943859833552900) (lf 1116998268757901376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 7969822176946659196936) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 1044942872669454404) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 878307490117713936) (lf 11208417415) (lf 11208417415)) (node (lf 11745419407) (lf 918820094212669468) (lf 11745419407) (lf 11745419407)) (node (lf 990904631520952460) (lf 882810541331480612) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867109) (lf 1098955282677628940) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956873) (lf 112163272884268) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669491) (lf 1117005965339246632) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 1004423675531460664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250171) (lf 828753596270444582) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 107214866645050) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 136347764326444) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585337443753328672) (lf 1099000918718709842) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3490077) (lf 8560172056890246201400) (lf 3490077) (lf 3490077))) (node (node (lf 55528357437477) (lf 819734300642869264) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486173319) (lf 981897976786665550) (lf 127007486173319) (lf 127007486173319)) (node (lf 136355549880550) (lf 7748524298456525225992) (lf 136355549880550) (lf 136355549880550)) (node (lf 3424597) (lf 972886377069412422) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11476770955) (lf 864780749122306076) (lf 11476770955) (lf 11476770955)) (node (lf 63225878470707) (lf 113254932512808) (lf 63225878470707) (lf 63225878470707)) (node (lf 7583965263) (lf 860280998456541222) (lf 7583965263) (lf 7583965263)) (node (lf 136355885383860) (lf 7969759141945038684196) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 14161240211) (lf 837765199141748782) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023605) (lf 1080959575597105196) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 1099000917242314812) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 8560262118987189125158) (lf 974959) (lf 974959))) (node (node (lf 14832607389) (lf 1080971125838446656) (lf 14832607389) (lf 14832607389)) (node (lf 864795044787683484) (lf 7084369478396991160372) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1892547) (lf 7969624018563054534664) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 7305793462074738245692) (lf 3309867) (lf 3309867))) (node (node (lf 56628540203047) (lf 981863889644453904) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352517) (lf 1004393985495842824) (lf 5973352517) (lf 5973352517)) (node (lf 16175112397) (lf 6125057699778824273932) (lf 16175112397) (lf 16175112397)) (node (lf 3539297) (lf 8117540281008563880010) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 1098993765584617552) (lf 155653)) (node (lf 1035923583015338118) (lf 9150666003643397701648) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7046995977) (lf 882810539452432392) (lf 7046995977) (lf 7046995977)) (node (lf 15705342156) (lf 7748371178268217606156) (lf 15705342156) (lf 15705342156))) (node (node (lf 13624369291) (lf 963877533110681628) (lf 13624369291) (lf 13624369291)) (node (lf 133602945179827) (lf 136347495268392) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965261) (lf 860290894061338662) (lf 7583965261) (lf 7583965261)) (node (lf 16712130803) (lf 6936777502612443775012) (lf 16712130803) (lf 16712130803))) (node (node (lf 1482909) (lf 927837191689322542) (lf 1482909) (lf 1482909)) (node (lf 12416639157) (lf 1080962874132037676) (lf 12416639157) (lf 12416639157)) (node (lf 12765696388745191374874) (lf 107764957970500) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105567) (lf 7748434245155675324458) (lf 2105567) (lf 2105567))) (node (node (lf 270351) (lf 927853686511222860) (lf 270351) (lf 270351)) (node (lf 532543) (lf 9150449850652492824628) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 6936714436824497684488) (lf 1990851) (lf 1990851)) (node (lf 3408175) (lf 8560172059089269456956) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 32438613270539) (lf 864776894657429532) (lf 32438613270539) (lf 32438613270539)) (node (lf 120410282221707) (lf 1004400582834143244) (lf 120410282221707) (lf 120410282221707)) (node (lf 8855513644349823500462) (lf 7969759128750899150860) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 102265520603176) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325524332597) (lf 1080962874132037672) (lf 64325524332597) (lf 64325524332597)) (node (lf 102158438020455122562727954) (lf 860288695306485802) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 113643749955258445950812216) (lf 9002857874867945439268) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1515671) (lf 878304193998700596) (lf 1515671) (lf 1515671)) (node (lf 103916399648939) (lf 927847081589604396) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369947) (lf 1044943978019749958) (lf 8389369947) (lf 8389369947)) (node (lf 8658034753) (lf 1044928579018293290) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564823) (lf 981902379597906006) (lf 1564823) (lf 1564823)) (node (lf 9445602264933595545760) (lf 9150449851752004452406) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876133) (lf 7231889363602151653384) (lf 1876133) (lf 1876133)) (node (lf 3375425) (lf 8117459212916736180292) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1351813) (lf 878287698908119056) (lf 1351813) (lf 1351813)) (node (lf 1351112876580225060) (lf 819740899725983772) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 51132458639373) (lf 1044957718492545036) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846332147) (lf 7969876222341210996748) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 95668450738220) (lf 11745222791) (lf 11745222791)) (node (lf 16443154597) (lf 927847081589604392) (lf 16443154597) (lf 16443154597)) (node (lf 64327672045637) (lf 860290895269298232) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445854497302812229816) (lf 9003001990056021557284) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107389979) (lf 963877534855512118) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026797) (lf 119852807913516) (lf 35738222026797) (lf 35738222026797)) (node (lf 121510733389981) (lf 122610311200848) (lf 121510733389981) (lf 121510733389981)) (node (lf 3482023) (lf 9003001997752602951730) (lf 3482023) (lf 3482023))) (node (node (lf 1581217) (lf 79167790317584) (lf 1581217) (lf 1581217)) (node (lf 1630279) (lf 8855365009061525962828) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 846751502105542664) (lf 1908841) (lf 1908841)) (node (lf 3293515) (lf 9002956971651933814852) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2751602697) (lf 1116999919636250640) (lf 2751602697) (lf 2751602697)) (node (lf 16174669969) (lf 1080949679992766492) (lf 16174669969) (lf 16174669969)) (node (lf 12322920481182758551566) (lf 122606553006116) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 68727329169461) (lf 6936723459416915230756) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 117660831105068) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1117010363385823272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 882810542942093372) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227619420) (lf 846767994779959334) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10478164998020038606860) (lf 1116999922454822970) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723570810925) (lf 8043600166933097791534) (lf 68723570810925) (lf 68723570810925)) (node (lf 876647) (lf 1098997069152944216) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 8560181064089500958776) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414894044026257412) (lf 1080943082922672144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466157489704943750) (lf 1080983764853276756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 945830694042075144) (lf 7181262891) (lf 7181262891)) (node (lf 3490135) (lf 8117513257211776352326) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1044956066809086032) (lf 1106053)) (node (lf 22542605918217) (lf 819740897712603164) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047159817) (lf 122604673957896) (lf 7047159817) (lf 7047159817)) (node (lf 7584210991) (lf 9002749775282748817420) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 1080971123422527516) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061901273753084066) (lf 837765192095219752) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7583965201) (lf 1004411579695415334) (lf 7583965201) (lf 7583965201)) (node (lf 16577880279) (lf 6936804524210208047140) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838659603) (lf 963865988708352046) (lf 5838659603) (lf 5838659603)) (node (lf 16711622839) (lf 864791188308672556) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139035) (lf 1004421477313478724) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056415) (lf 8560118005998136262698) (lf 2056415) (lf 2056415))) (node (node (lf 516111) (lf 1117004870861127756) (lf 516111) (lf 516111)) (node (lf 1581247) (lf 918833288352202804) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 7969732104954111623176) (lf 7852597349) (lf 7852597349)) (node (lf 3277107) (lf 8117477222917199183932) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 963856087935975452) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058123378647646346) (lf 1004406080392364044) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200723024) (lf 6789203536828359393292) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 918820095354028164) (lf 113260637044776) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12416622771) (lf 864791188308672552) (lf 12416622771) (lf 12416622771)) (node (lf 1089988771729391762) (lf 1004411579963850794) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554793) (lf 8560172045895129923620) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319049) (lf 107214463991860) (lf 1319049) (lf 1319049)) (node (lf 138001394393259) (lf 1080969471201902636) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398294557) (lf 1004418179181199434) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018097) (lf 828760193340211250) (lf 17249018097) (lf 17249018097))) (node (node (lf 8191210140627507527822) (lf 1117012567442522202) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614467) (lf 9150449853951027707962) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 6789203534629336137736) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 7748542345840383574084) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 783715955024183312) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 9150422815860589019164) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832738507) (lf 1004393987374891044) (lf 14832738507) (lf 14832738507)) (node (lf 16577880243) (lf 8560181039900245147660) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 100066497314860) (lf 1187857) (lf 1187857)) (node (lf 31339772796951) (lf 1116998268757737512) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104419557713788998) (lf 1004411580903374904) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056315) (lf 765703201487142950) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 100066497888310) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504349) (lf 1080981565829988396) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832730268) (lf 972892981051457618) (lf 14832730268) (lf 14832730268)) (node (lf 3326221) (lf 7969840217733447778360) (lf 3326221) (lf 3326221))) (node (node (lf 417827) (lf 837748699420753936) (lf 417827) (lf 417827)) (node (lf 6912925767) (lf 112158508220492) (lf 6912925767) (lf 6912925767)) (node (lf 8121032745) (lf 882780299124572168) (lf 8121032745) (lf 8121032745)) (node (lf 3457359) (lf 8560280149878373056580) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79174032212100) (lf 89620667007004) (lf 79174032212100) (lf 79174032212100)) (node (lf 16107552912) (lf 9150666010240467468316) (lf 16107552912) (lf 16107552912)) (node (lf 1071978770998050958) (lf 1004421475165995044) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641320629) (lf 8560036937906308562980) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237139) (lf 136352529055788) (lf 1237139) (lf 1237139)) (node (lf 35737953558581) (lf 131949717749800) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901719) (lf 122608163618876) (lf 8120901719) (lf 8120901719)) (node (lf 14020088513050675216444) (lf 7305793449980110340134) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14832345243) (lf 927847087293972544) (lf 14832345243) (lf 14832345243)) (node (lf 95509714816837451367415836) (lf 927837186387722286) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892581) (lf 1099000919389798492) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 1098979471933440056) (lf 3260709) (lf 3260709))) (node (node (lf 1026919682161262724) (lf 9150395787665754980368) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4765294601) (lf 136347764326484) (lf 4765294601) (lf 4765294601)) (node (lf 1925291) (lf 1098953083654373384) (lf 1925291) (lf 1925291)) (node (lf 3318163) (lf 8560280150977884684358) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 9002984000946279481426) (lf 1597573)) (node (lf 57727112241161) (lf 85767544438812) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979623499) (lf 1044940126038065160) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194347) (lf 747674509326467084) (lf 16175194347) (lf 16175194347))) (node (node (lf 80999653353768227677749252) (lf 10939105320) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 819754091852234792) (lf 1482805) (lf 1482805)) (node (lf 63227757764691) (lf 1004418176765280294) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577650871) (lf 8117396144929766834212) (lf 16577650871) (lf 16577650871))) (node (node (lf 1499287) (lf 1080959579020197934) (lf 1499287) (lf 1499287)) (node (lf 16711688377) (lf 1116992771199516716) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675210) (lf 1044957722250641476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023615) (lf 7969840210036866383914) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 1080977173353726030) (lf 1319055) (lf 1319055)) (node (lf 1581121) (lf 1116991671688134708) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 6789149491433807593480) (lf 7852564517) (lf 7852564517)) (node (lf 3506487) (lf 1098981670956695612) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 1053944579064422562) (lf 85770228826140) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132727140427) (lf 1004413776973873164) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194345) (lf 9002839847275296391180) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301739535) (lf 117660831105064) (lf 5301739535) (lf 5301739535)) (node (lf 16443154611) (lf 1116992771199516712) (lf 16443154611) (lf 16443154611)) (node (lf 48933972369477) (lf 1004403883919212594) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303956283609) (lf 9002902910864219226148) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1777849) (lf 107214464319540) (lf 1777849) (lf 1777849)) (node (lf 138001260044443) (lf 981896874993221676) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241820701) (lf 1044957722653294666) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 8117414167024857743410) (lf 3162371) (lf 3162371))) (node (node (lf 270365) (lf 136352529088632) (lf 270365) (lf 270365)) (node (lf 1663171) (lf 102262903570490) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 7305739390291907379208) (lf 15638257863) (lf 15638257863)) (node (lf 3260741) (lf 945863679390908484) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355786375) (lf 837759150552727568) (lf 13355786375) (lf 13355786375)) (node (lf 11745452199) (lf 864776898684125212) (lf 11745452199) (lf 11745452199)) (node (lf 121509793800333) (lf 1004403882979688484) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007157) (lf 972854491232206860) (lf 2007157) (lf 2007157))) (node (node (lf 10035389081661512728584) (lf 105564055535660) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93696104730989123407855638) (lf 1117004865827602472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 1004418177973239864) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315739) (lf 6936804525309719674918) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 927843788759089210) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 119855089664044) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241853521) (lf 1044950575089516626) (lf 6241853521) (lf 6241853521)) (node (lf 3522833) (lf 882806687403638840) (lf 3522833) (lf 3522833))) (node (node (lf 1466531) (lf 1080943082922639376) (lf 1466531) (lf 1466531)) (node (lf 47834057990151) (lf 1117005965339295822) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117024664621465828) (lf 8560172030501967134728) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277139) (lf 7969903275824812474438) (lf 3277139) (lf 3277139)))) (node (node (node (lf 5033517067) (lf 819744752848519196) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 102258474057768) (lf 1466419) (lf 1466419)) (node (lf 663631) (lf 1044957720103157796) (lf 663631) (lf 663631)) (node (lf 136355885498548) (lf 7231889378995314442276) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 12013723795) (lf 878300895061114926) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 837765192095219756) (lf 66524816023607) (lf 66524816023607)) (node (lf 991321) (lf 1044940129527726140) (lf 991321) (lf 991321)) (node (lf 1056879) (lf 8560181054193896308774) (lf 1056879) (lf 1056879))) (node (node (lf 103914654638221) (lf 981890282822516800) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557138589) (lf 1116988373153251374) (lf 106115557138589) (lf 106115557138589)) (node (lf 1876131) (lf 6124949611188743929864) (lf 1876131) (lf 1876131)) (node (lf 3424553) (lf 8560280143281303289912) (lf 3424553) (lf 3424553))) (node (node (lf 30239321546759) (lf 927820693713305616) (lf 30239321546759) (lf 30239321546759)) (node (lf 7047159879) (lf 1004379691844468744) (lf 7047159879) (lf 7047159879)) (node (lf 16846250155) (lf 8560280116893024223240) (lf 16846250155) (lf 16846250155)) (node (lf 3473761) (lf 990902974870585418) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 8560280160873489334360) (lf 1597575)) (node (lf 57728185999369) (lf 783712100156801052) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291233317385788735498) (lf 860277698176778252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 6936741460621285212172) (lf 16040943823) (lf 16040943823))) (node (node (lf 112709673787531) (lf 98966985670696) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538661834789) (lf 927840484519739432) (lf 33538661834789) (lf 33538661834789)) (node (lf 63227623530515) (lf 1044940128051331110) (lf 63227623530515) (lf 63227623530515)) (node (lf 66528306077753) (lf 846766895268331556) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 95668451377198) (lf 12282159239) (lf 12282159239)) (node (lf 67624059232307) (lf 1080966172666970156) (lf 67624059232307) (lf 67624059232307)) (node (lf 9224371956382669815962) (lf 122608834707526) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056893) (lf 8560172049193664806954) (lf 1056893) (lf 1056893))) (node (node (lf 1269903) (lf 119859854393428) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705568800) (lf 9150666023434607001652) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241477) (lf 747672310303211528) (lf 15638241477) (lf 15638241477)) (node (lf 3473723) (lf 9003002003250161090620) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898341) (lf 8855247889082935050268) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458688525) (lf 972882532268441612) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 8117414146134136815628) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745239183) (lf 131954482479144) (lf 11745239183) (lf 11745239183)) (node (lf 12416622757) (lf 102260219002920) (lf 12416622757) (lf 12416622757)) (node (lf 64327135158341) (lf 1004411580500721714) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956185305) (lf 1098968476817162276) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 972878685320429704) (lf 878307492667850806) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9224227824150619963546) (lf 113255335444524) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556749) (lf 122609640030288) (lf 68725718556749) (lf 68725718556749)) (node (lf 3293443) (lf 9002893911361545863218) (lf 3293443) (lf 3293443))) (node (node (lf 1319069) (lf 7084252365015470014480) (lf 1319069) (lf 1319069)) (node (lf 125358017388738) (lf 105561438453824) (lf 125358017388738) (lf 125358017388738)) (node (lf 16577781959) (lf 8560117987306438590472) (lf 16577781959) (lf 16577781959)) (node (lf 3457353) (lf 1098986069003206724) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355901063) (lf 927848735286345744) (lf 13355901063) (lf 13355901063)) (node (lf 16040452263) (lf 927827290783072284) (lf 16040452263) (lf 16040452263)) (node (lf 44535523139655) (lf 1004410480049553444) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867093) (lf 8117540246923703418892) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731940489) (lf 113260637044780) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 119852807913512) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1044940129259290680) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846119099) (lf 7969822193439333613606) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569869) (lf 963877535123947578) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 6715425586424339398702) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585337443753263136) (lf 990910678095855704) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3522845) (lf 9002893914660080746552) (lf 3522845) (lf 3522845))) (node (node (lf 88253503491431971867082756) (lf 864770297587662864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575865442498) (lf 9150666037728258162766) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355549880548) (lf 7969885227341442498568) (lf 136355549880548) (lf 136355549880548)) (node (lf 3359063) (lf 990900775847329862) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13624254603) (lf 878307490923020316) (lf 13624254603) (lf 13624254603)) (node (lf 92484965266054652776169490) (lf 5637505064) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5436465169) (lf 860285396503117862) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 8117333094534983532580) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 864786796906020910) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119913) (lf 819754091852234796) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398278219) (lf 891820491177246788) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093889000144529899582) (lf 9003056034351061729318) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 121508719730829) (lf 1116998271643877440) (lf 121508719730829) (lf 121508719730829)) (node (lf 105565801365660) (lf 9150404814656219037748) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892515) (lf 8559919828922833928200) (lf 1892515) (lf 1892515)) (node (lf 3391789) (lf 7453367414664683094076) (lf 3391789) (lf 3391789))) (node (node (lf 88859811084653856798556166) (lf 1080943082922999824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094341) (lf 860288693024784392) (lf 7047094341) (lf 7047094341)) (node (lf 131957100675276) (lf 6272631652368769122316) (lf 131957100675276) (lf 131957100675276)) (node (lf 3162467) (lf 9003002010946742485066) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 990910671452045392) (lf 155655)) (node (lf 1035927981061849222) (lf 1080943083728535568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047159889) (lf 1004410478170505224) (lf 7047159889) (lf 7047159889)) (node (lf 16107995340) (lf 7969732107153134878732) (lf 16107995340) (lf 16107995340))) (node (node (lf 13624500363) (lf 981874339434151964) (lf 13624500363) (lf 13624500363)) (node (lf 133603213615283) (lf 8321859624) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436448785) (lf 1004406082137194534) (lf 5436448785) (lf 5436448785)) (node (lf 16712130791) (lf 801730898994544676) (lf 16712130791) (lf 16712130791))) (node (node (lf 1482885) (lf 927848737299611694) (lf 1482885) (lf 1482885)) (node (lf 136901614297269) (lf 1116991671687872556) (lf 136901614297269) (lf 136901614297269)) (node (lf 12765696388745191309338) (lf 122608700489796) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2105535) (lf 9002812842170206535722) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 112155823800355) (lf 221207) (lf 221207)) (node (lf 516155) (lf 864790092823658548) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 7231862342004387381256) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 891816085681651772) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 918820090991181852) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456770) (lf 860288693293219852) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974385) (lf 8117333081340843999244) (lf 1974385) (lf 1974385))) (node (node (lf 7526974222789667537028) (lf 107214866432040) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64325255864357) (lf 1116991671687872552) (lf 64325255864357) (lf 64325255864357)) (node (lf 102158438020456222074355730) (lf 860290894329774122) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643491687329514818043960) (lf 7305793448880598712356) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1777815) (lf 878307492533633076) (lf 1777815) (lf 1777815)) (node (lf 103916399648923) (lf 105558753935404) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869853) (lf 1044957722384859206) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 8560262121186212380714) (lf 1056881) (lf 1056881))) (node (node (lf 1826967) (lf 1080981571400237142) (lf 1826967) (lf 1826967)) (node (lf 1597507) (lf 981884780365381686) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 765686708812726280) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 8560181070686570725444) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1613957) (lf 89619861667856) (lf 1613957) (lf 1613957)) (node (lf 1351112876580225036) (lf 9150404801462079504412) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 121509793849541) (lf 1098983321835044876) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443662547) (lf 8117450174931155845132) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 98966985670700) (lf 13892706439) (lf 13892706439)) (node (lf 9002857885867424759972) (lf 105558753935400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262711230546) (lf 1004406083345154104) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9187586568371679461560) (lf 9003056033251550101540) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537361555) (lf 981884785264377910) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 131948912214060) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832845004) (lf 127556167467088) (lf 14832845004) (lf 14832845004)) (node (lf 3293449) (lf 9003056040948131495986) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 783705503087001616) (lf 303139) (lf 303139)) (node (lf 5839118407) (lf 963882476215369804) (lf 5839118407) (lf 5839118407)) (node (lf 8121098345) (lf 7969840191345168711688) (lf 8121098345) (lf 8121098345)) (node (lf 3342667) (lf 8117540277710028996676) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740061023700435124228) (lf 89619862355984) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16174817425) (lf 1116978477548601372) (lf 16174817425) (lf 16174817425)) (node (lf 12322920481182758518798) (lf 945860936114782244) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 112434676557187077582389300) (lf 7305658340891777351716) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3422773267) (lf 119857706909740) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 1117012562409111592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401685) (lf 1004410481660166204) (lf 5973401685) (lf 5973401685)) (node (lf 14020102025499227619388) (lf 8117414160427787976742) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10478164998020239958028) (lf 102265521143866) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 68723570810909) (lf 837765193840148526) (lf 68723570810909) (lf 68723570810909)) (node (lf 942183) (lf 1099000919121363032) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 9002902921859335503928) (lf 3178789) (lf 3178789))) (node (node (lf 98967120789636) (lf 1116971880478507024) (lf 98967120789636) (lf 98967120789636)) (node (lf 5436399685) (lf 1117012562409111636) (lf 5436399685) (lf 5436399685)) (node (lf 1958123) (lf 972852292208951304) (lf 1958123) (lf 1958123)) (node (lf 3359067) (lf 8117540278809540624454) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1099005860212703312) (lf 1138821)) (node (lf 57727112241189) (lf 837755296490520604) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098593296392) (lf 945860934235734024) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7449960527) (lf 6272640659568023879692) (lf 7449960527) (lf 7449960527))) (node (node (lf 42333143965709) (lf 1116999920441557020) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929043885775664726162) (lf 864786790262095912) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7583965201) (lf 909832139229970470) (lf 7583965201) (lf 7583965201)) (node (lf 16577880247) (lf 7305739405685070168100) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 963877534318641198) (lf 5838921751) (lf 5838921751)) (node (lf 12953526453) (lf 918834384642424876) (lf 12953526453) (lf 12953526453)) (node (lf 120410684874907) (lf 990899682979577924) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056383) (lf 9002839863767970807850) (lf 2056383) (lf 2056383))) (node (node (lf 10551816850932691550222) (lf 112163273277516) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1564859) (lf 7896134304032744914996) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 8560027915313891016712) (lf 7047258181) (lf 7047258181)) (node (lf 3326259) (lf 972880879511273532) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649227) (lf 981870486713892892) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634058124478159274122) (lf 882810539720867852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323209296) (lf 828739302619283468) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 918820095555379332) (lf 113262784528424) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12685058227) (lf 918834384642424872) (lf 12685058227) (lf 12685058227)) (node (lf 1089990970752647314) (lf 972882534281707562) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554777) (lf 891802891542118436) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1777825) (lf 963877534721294388) (lf 1777825) (lf 1777825)) (node (lf 138001394393243) (lf 1116998268757737516) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605853) (lf 972888583004946506) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018049) (lf 8117396152626348228658) (lf 17249018049) (lf 17249018049))) (node (node (lf 1318945) (lf 119859854671962) (lf 1318945) (lf 1318945)) (node (lf 680003) (lf 864793391358541882) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 9002812823478508863496) (lf 7047274567) (lf 7047274567)) (node (lf 3522881) (lf 7969903274725300846660) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 878297594512916496) (lf 9597689991) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 837755300919853084) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121509793849485) (lf 860280998322323492) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846315731) (lf 909804095912099852) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361882121) (lf 107214597963820) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508531) (lf 105561438289960) (lf 65424767508531) (lf 65424767508531)) (node (lf 12618104419557713788950) (lf 1004413779926663224) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389615707) (lf 8560054953404329705510) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 107214598537270) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 1117010363385823276) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827035) (lf 1004421478253002834) (lf 1827035) (lf 1827035)) (node (lf 3375377) (lf 8560136028093227171896) (lf 3375377) (lf 3375377))) (node (node (lf 1351843) (lf 918813493921382416) (lf 1351843) (lf 1351843)) (node (lf 5839052807) (lf 981896877275037772) (lf 5839052807) (lf 5839052807)) (node (lf 108807751488355205487820840) (lf 7748515291257270468616) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490127) (lf 9003002007648207601732) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1138699) (lf 107212853051420) (lf 1138699) (lf 1138699)) (node (lf 131954281660560) (lf 95660598984744) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998018190) (lf 990896932388569124) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641205941) (lf 9002758795676143108132) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1269907) (lf 10939760684) (lf 1269907) (lf 1269907)) (node (lf 31339772813353) (lf 136347764326440) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120901719) (lf 1004418178241675324) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025498824769596) (lf 882796791798988838) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 103914386186381) (lf 927848738507571264) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187765) (lf 963865983540953134) (lf 106115557187765) (lf 106115557187765)) (node (lf 1925349) (lf 1099005865245966440) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 8117540271112959230008) (lf 3309861) (lf 3309861))) (node (node (lf 1026919682161262724) (lf 8855301925681393827856) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973352519) (lf 981902374833176662) (lf 5973352519) (lf 5973352519)) (node (lf 16040943819) (lf 8117513223126915891208) (lf 16040943819) (lf 16040943819)) (node (lf 3375457) (lf 9003002008747719229510) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 8560280157574954451026) (lf 1138823)) (node (lf 31338833158153) (lf 1080949679992406044) (lf 31338833158153) (lf 31338833158153)) (node (lf 58829979639883) (lf 1044957718224109576) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194343) (lf 8560036924712169029644) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000834017446539126980612) (lf 13086588968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538930286643) (lf 837768490630152232) (lf 33538930286643) (lf 33538930286643)) (node (lf 47834460741651) (lf 972882534013272102) (lf 47834460741651) (lf 47834460741651)) (node (lf 9150697582724241866934) (lf 8560118002699601379364) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1761431) (lf 1080971124630487086) (lf 1761431) (lf 1761431)) (node (lf 1116998273120780468) (lf 100063880069164) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8191345281055680184474) (lf 1098986074036666436) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 8117414162626811232298) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564833) (lf 1117005970372755534) (lf 1564833) (lf 1564833)) (node (lf 11806208975238779568160) (lf 98964368687156) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6778560549) (lf 6936723444023752441864) (lf 6778560549) (lf 6778560549)) (node (lf 3326265) (lf 8560262131081817030716) (lf 3326265) (lf 3326265)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 1053937981793255562) (lf 6715398554930970476572) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535388921869) (lf 122604942393356) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974505) (lf 7231970430594467725324) (lf 1974505) (lf 1974505))) (node (node (lf 5301985295) (lf 119857706909736) (lf 5301985295) (lf 5301985295)) (node (lf 103916265447589) (lf 100063880069160) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610195) (lf 1004406082942500914) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641238745) (lf 972867685371740196) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12416458889) (lf 837769597188259894) (lf 12416458889) (lf 12416458889)) (node (lf 7010609527555859234970) (lf 1080976068271767596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369933) (lf 1098989372571549770) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 9002857882564526833714) (lf 3187075) (lf 3187075))) (node (node (lf 4362346513) (lf 702640709391581200) (lf 4362346513) (lf 4362346513)) (node (lf 1728707) (lf 8855365002464456196160) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 828737103596027912) (lf 15638257831) (lf 15638257831)) (node (lf 3293509) (lf 972885277557784644) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 878304191582781456) (lf 11208351879) (lf 11208351879)) (node (lf 11745452175) (lf 918820091528314908) (lf 11745452175) (lf 11745452175)) (node (lf 13758931085) (lf 860290893927120932) (lf 13758931085) (lf 13758931085)) (node (lf 68727597867123) (lf 990868890010124300) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035389081661512712200) (lf 107215269134380) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 93696104730989123407757334) (lf 112158508154920) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 972882535221231672) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315707) (lf 7231952430489609371686) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 927848738104918074) (lf 14698373275) (lf 14698373275)) (node (lf 35738221977645) (lf 1117024657037197356) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585337443753328720) (lf 1044957723190165586) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3375389) (lf 7748515317645549535288) (lf 3375389) (lf 3375389))) (node (node (lf 29140078370853) (lf 1116971880478474256) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768159698950) (lf 113258019848270) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957033582820) (lf 9002893888271801679880) (lf 131957033582820) (lf 131957033582820)) (node (lf 3293523) (lf 9002920943954426413126) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9597722763) (lf 878301993364799516) (lf 9597722763) (lf 9597722763)) (node (lf 32439284441139) (lf 105557411594280) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965263) (lf 1098983323445657636) (lf 7583965263) (lf 7583965263)) (node (lf 1117027414004498612) (lf 765702101975515172) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161207443) (lf 819750800632234030) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 864786790262095916) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885015) (lf 1044957721713770556) (lf 16711885015) (lf 16711885015)) (node (lf 1007735) (lf 1044926379995037734) (lf 1007735) (lf 1007735))) (node (node (lf 12684861581) (lf 981891934036115520) (lf 12684861581) (lf 12684861581)) (node (lf 864795044787683484) (lf 95665833803822) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1925351) (lf 6936606350433440595976) (lf 1925351) (lf 1925351)) (node (lf 3162411) (lf 9003002001051137835064) (lf 3162411) (lf 3162411))) (node (node (lf 56628540153895) (lf 8855364976076177129488) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973270537) (lf 1004392885984198664) (lf 5973270537) (lf 5973270537)) (node (lf 15772246187) (lf 9003001974662858768392) (lf 15772246187) (lf 15772246187)) (node (lf 3490145) (lf 1098989367538090058) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 9003002018643323879512) (lf 1204363)) (node (lf 10920940896786378440712) (lf 810733698323677212) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120410416455883) (lf 1004392886252634124) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943791) (lf 7231889365801174908940) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 107214463729704) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325524299827) (lf 98961684070440) (lf 64325524299827) (lf 64325524299827)) (node (lf 63228026216531) (lf 1044957720237375526) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528305946681) (lf 7969840206738331500580) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642887) (lf 107214061666350) (lf 14429642887) (lf 14429642887)) (node (lf 67624059232299) (lf 1116994970222805036) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810525) (lf 1004418178912763974) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 8560181056392919564330) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564827) (lf 131954482479188) (lf 1564827) (lf 1564827)) (node (lf 12953559225) (lf 1080962874937835572) (lf 12953559225) (lf 12953559225)) (node (lf 15638241445) (lf 7969741112153366380552) (lf 15638241445) (lf 15638241445)) (node (lf 3506491) (lf 9003056046445689634876) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155205) (lf 95668450910254) (lf 1155205) (lf 1155205)) (node (lf 24741897609229) (lf 9150395794262824747036) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132727140421) (lf 1004421473555382284) (lf 51132727140421) (lf 51132727140421)) (node (lf 7852679219) (lf 8560136003903971360780) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892722831) (lf 136350381572136) (lf 13892722831) (lf 13892722831)) (node (lf 16443187381) (lf 1116994970222805032) (lf 16443187381) (lf 16443187381)) (node (lf 51133264076869) (lf 972882534818578482) (lf 51133264076869) (lf 51133264076869)) (node (lf 136904835801273) (lf 8117540260117842952228) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 918841538581725238) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 963883575726948396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51132995575837) (lf 118760074313808) (lf 51132995575837) (lf 51132995575837)) (node (lf 3318163) (lf 9002902918560800620594) (lf 3318163) (lf 3318163))) (node (node (lf 10805813393) (lf 702640712344371216) (lf 10805813393) (lf 10805813393)) (node (lf 112163408068740) (lf 981890280205271104) (lf 112163408068740) (lf 112163408068740)) (node (lf 16577781927) (lf 9002839845076273135624) (lf 16577781927) (lf 16577781927)) (node (lf 3162443) (lf 7969939303522319876164) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13356032135) (lf 107212048072720) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 8855364982673246896156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806795) (lf 1004411579561197604) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727597867061) (lf 8560262104693537964044) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10805715085) (lf 10939433004) (lf 10805715085) (lf 10805715085)) (node (lf 135801968418983) (lf 131948912214056) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 1044957721445335096) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1130536563082215610) (lf 8560118003799113007142) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10478020867438799962124) (lf 981886984287633466) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723839311917) (lf 810743596075876398) (lf 68723839311917) (lf 68723839311917)) (node (lf 1585337443484827680) (lf 1004423677678944344) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3359007) (lf 891813886658396216) (lf 3359007) (lf 3359007))) (node (node (lf 88255274414894044227608610) (lf 918813493921415184) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 963883583311200390) (lf 981902372551442516) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 8117459179931387346952) (lf 1925227) (lf 1925227)) (node (lf 3408215) (lf 1044943972181082182) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11476787339) (lf 927831143905607708) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319406406334308386) (lf 117653515894824) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62127843434513) (lf 1004400584578973734) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147479) (lf 8560054952304818077732) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286291) (lf 878307492130979886) (lf 1286291) (lf 1286291)) (node (lf 66524816023593) (lf 837768490630152236) (lf 66524816023593) (lf 66524816023593)) (node (lf 67626072694859) (lf 1004411581708681284) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105595) (lf 6789203553321033809962) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939724) (lf 1116999922857476160) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916332548252) (lf 9150422829054728552500) (lf 103916332548252) (lf 103916332548252)) (node (lf 1990891) (lf 6125057697579801018376) (lf 1990891) (lf 1990891)) (node (lf 3506477) (lf 882808886426894396) (lf 3506477) (lf 3506477))) (node (node (lf 127005338427527) (lf 1116971880478834704) (lf 127005338427527) (lf 127005338427527)) (node (lf 5436383241) (lf 1004403881100640264) (lf 5436383241) (lf 5436383241)) (node (lf 16108044516) (lf 6789140486433576091660) (lf 16108044516) (lf 16108044516)) (node (lf 3309923) (lf 972892974139195472) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155659) (lf 3375473) (lf 1044953867785797712) (lf 155659)) (node (lf 8486322024707295297670) (lf 85764860084252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973352457) (lf 891817738707189768) (lf 5973352457) (lf 5973352457)) (node (lf 1957999) (lf 8117306059743079727116) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 981891931620196380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816619585683) (lf 810743593928343592) (lf 102816619585683) (lf 102816619585683)) (node (lf 925777) (lf 882810541465698342) (lf 925777) (lf 925777)) (node (lf 16712130775) (lf 8117369123332002562084) (lf 16712130775) (lf 16712130775))) (node (node (lf 98966516678788) (lf 95668451049518) (lf 98966516678788) (lf 98966516678788)) (node (lf 12953526455) (lf 98964368425004) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439179) (lf 945863686705791044) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 828755795293700138) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 112163272949836) (lf 221199) (lf 221199)) (node (lf 516151) (lf 918833285667848244) (lf 516151) (lf 516151)) (node (lf 1597603) (lf 7305649318299359805448) (lf 1597603) (lf 1597603)) (node (lf 3162419) (lf 7969885255928744820796) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 927827290380140572) (lf 58827831894059) (lf 58827831894059)) (node (lf 8043708269824413548682) (lf 1004403881369075724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132323209296) (lf 8560054939110678544396) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 918813498284261508) (lf 105564055535656) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325524299813) (lf 98964368425000) (lf 64325524299813) (lf 64325524299813)) (node (lf 1089990970954113218) (lf 882810541734133802) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445145505848) (lf 882795692287361060) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12416376969) (lf 918841538447507508) (lf 12416376969) (lf 12416376969)) (node (lf 138001394393267) (lf 963875879145439276) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398294605) (lf 1099000917913403462) (lf 51133398294605) (lf 51133398294605)) (node (lf 8657969217) (lf 9003001993354556440618) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564815) (lf 117660831416406) (lf 1564815) (lf 1564815)) (node (lf 565315) (lf 1116992771199762486) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 7969759126551875895304) (lf 16443547813) (lf 16443547813)) (node (lf 3440961) (lf 9002902928456405270596) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 107212047712272) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 7084387479601361141788) (lf 1433647) (lf 1433647)) (node (lf 13758980293) (lf 1099000914021089292) (lf 13758980293) (lf 13758980293)) (node (lf 16443662515) (lf 8560172032700990390284) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 98960543219756) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 981890277923356712) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230532) (lf 882810542673657912) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9445854497302006923448) (lf 6789167522324991524902) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10537361547) (lf 981891933365026870) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 136347495596076) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832844956) (lf 127558314950736) (lf 14832844956) (lf 14832844956)) (node (lf 3244301) (lf 7231970454783723536440) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 810727101253877776) (lf 319523) (lf 319523)) (node (lf 6912860231) (lf 981896874993287244) (lf 6912860231) (lf 6912860231)) (node (lf 66528037642281) (lf 8560136001704948105224) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359055) (lf 8560262135479863541828) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9731907719) (lf 107212048400400) (lf 9731907719) (lf 9731907719)) (node (lf 12886327440) (lf 85770229153820) (lf 12886327440) (lf 12886327440)) (node (lf 1071978770998051014) (lf 1004418176631062564) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434528969722038816768052) (lf 747687703466000420) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570256915) (lf 119859854393388) (lf 5570256915) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 119855089664040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 1004411581171810364) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792889672658288700) (lf 8560136018197622521894) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361549) (lf 107214866972730) (lf 10537361549) (lf 10537361549)) (node (lf 68723570745373) (lf 864786791604420654) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 1044957723861254236) (lf 942187) (lf 942187)) (node (lf 3195173) (lf 972878680488017976) (lf 3195173) (lf 3195173))) (node (node (lf 125356406513826) (lf 783705505637187600) (lf 125356406513826) (lf 125356406513826)) (node (lf 5973270597) (lf 119855089664084) (lf 5973270597) (lf 5973270597)) (node (lf 2056427) (lf 990866690986868744) (lf 2056427) (lf 2056427)) (node (lf 3391835) (lf 8560262136579375169606) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 8117540285406610391122) (lf 1204357)) (node (lf 31338833174537) (lf 864776894657396764) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 1004421473286946824) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 6789149493632830849036) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217707533) (lf 89620667662364) (lf 42334217707533) (lf 42334217707533)) (node (lf 8929061900174174208146) (lf 95663149137960) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728595) (lf 105014501179430) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 828752496758816804) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237139) (lf 981880387217866798) (lf 1237139) (lf 1237139)) (node (lf 136902151184565) (lf 927841584031383596) (lf 136902151184565) (lf 136902151184565)) (node (lf 138003407855771) (lf 1004423676336767044) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023663) (lf 7231970447087142141994) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 113262784577614) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 9150512901047276126260) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 9002749773083725561864) (lf 7047258149) (lf 7047258149)) (node (lf 3359031) (lf 990895278289190972) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 129205167055019) (lf 1080949679992438812) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 1004410478438940684) (lf 1679437) (lf 1679437)) (node (lf 1657395039200673872) (lf 7969822179145682452492) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 1171471) (lf 13086916648) (lf 1171471) (lf 1171471)) (node (lf 12148170917) (lf 100061195714600) (lf 12148170917) (lf 12148170917)) (node (lf 8929206034056095482002) (lf 1004423674591936554) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456473) (lf 7969885242734605287460) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1515657) (lf 981891933230809140) (lf 1515657) (lf 1515657)) (node (lf 102816351084699) (lf 105561438289964) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820749) (lf 1004421477716131914) (lf 6241820749) (lf 6241820749)) (node (lf 17248952513) (lf 9002839868166017318962) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830097) (lf 1117024662070427760) (lf 2214830097) (lf 2214830097)) (node (lf 1614019) (lf 981886979388637242) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 6936804508817045258248) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 8117477227315245695044) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 819744752043212816) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 864776895999770652) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980237) (lf 1004400584444756004) (lf 13758980237) (lf 13758980237)) (node (lf 16846315699) (lf 7969903243938975268876) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389073414974177288) (lf 102265520603180) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 30239992635415) (lf 112155823800360) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419557713690646) (lf 105015709139000) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8389615675) (lf 6936777503711955402790) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 864793393975787578) (lf 14698111123) (lf 14698111123)) (node (lf 33539064438813) (lf 117656066375724) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827031) (lf 990907379560972370) (lf 1827031) (lf 1827031)) (node (lf 3457297) (lf 9002857885863061717048) (lf 3457297) (lf 3457297))) (node (node (lf 1368227) (lf 927820693310341136) (lf 1368227) (lf 1368227)) (node (lf 6912794631) (lf 1117004866096398412) (lf 6912794631) (lf 6912794631)) (node (lf 136905372803303) (lf 7969876220142187741192) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162451) (lf 9003056050843736145988) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2885787659) (lf 783715955829489692) (lf 2885787659) (lf 2885787659)) (node (lf 131954281660560) (lf 98959536521256) (lf 131954281660560) (lf 131954281660560)) (node (lf 8781650092016033906830) (lf 1004423674189283364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136355885498596) (lf 6789167521225479897124) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1466515) (lf 13087244332) (lf 1466515) (lf 1466515)) (node (lf 66524279136309) (lf 810743593928343596) (lf 66524279136309) (lf 66524279136309)) (node (lf 729173) (lf 972882535489667132) (lf 729173) (lf 729173)) (node (lf 1056891) (lf 7969876236634862157862) (lf 1056891) (lf 1056891))) (node (node (lf 10805813389) (lf 107215269298240) (lf 10805813389) (lf 10805813389)) (node (lf 106115557187741) (lf 981880382318870574) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990885) (lf 1099005867393450088) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 8560262128882793775160) (lf 3326245) (lf 3326245))) (node (node (lf 1368103) (lf 864770301614358544) (lf 1368103) (lf 1368103)) (node (lf 7047094343) (lf 1080983765658763354) (lf 7047094343) (lf 7047094343)) (node (lf 16040943787) (lf 9002956938666584981512) (lf 16040943787) (lf 16040943787)) (node (lf 3408225) (lf 9003056051943247773766) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 9003002015344788996178) (lf 1204359)) (node (lf 57728185999397) (lf 1116978477548240924) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 1098983321566609416) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 6567806579146423091212) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000834017453136196747268) (lf 95668450738216) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339638579237) (lf 864790088797028392) (lf 31339638579237) (lf 31339638579237)) (node (lf 63228026200147) (lf 1004421475300212774) (lf 63228026200147) (lf 63228026200147)) (node (lf 2039929) (lf 9002839860469435924516) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 1116988376039227438) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 864793387331960876) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1099000917779185732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067577) (lf 8560136020396645777450) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826977) (lf 113262784905294) (lf 1826977) (lf 1826977)) (node (lf 11806492703664705601592) (lf 9150566944242804670516) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908965) (lf 7231871349203642138632) (lf 1908965) (lf 1908965)) (node (lf 3359035) (lf 9002983988851651575868) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122437) (lf 3408255) (lf 1122437) (lf 1122437)) (node (lf 1053944578863022218) (lf 783712102706954268) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458688581) (lf 945860934504169484) (lf 51132458688581) (lf 51132458688581)) (node (lf 2105585) (lf 846753701128798220) (lf 2105585) (lf 2105585))) (node (node (lf 9731956875) (lf 119859854393384) (lf 9731956875) (lf 9731956875)) (node (lf 12685090997) (lf 864793387331960872) (lf 12685090997) (lf 12685090997)) (node (lf 51132995625029) (lf 882810542271004722) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641238713) (lf 990882084149657636) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14563942537) (lf 878304194132918326) (lf 14563942537) (lf 14563942537)) (node (lf 9224227824150620029098) (lf 1117004865827602476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241755165) (lf 1099000918181838922) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 882803388868755506) (lf 3219847) (lf 3219847))) (node (node (lf 270353) (lf 702640709660016656) (lf 270353) (lf 270353)) (node (lf 1613893) (lf 981890277923520576) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 7748461248061741924360) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 990899676335702084) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 864780748316999696) (lf 13355835527) (lf 13355835527)) (node (lf 16040452267) (lf 8043699236229295472668) (lf 16040452267) (lf 16040452267)) (node (lf 14832738445) (lf 1004406082002976804) (lf 14832738445) (lf 14832738445)) (node (lf 66528306159701) (lf 1044912086343876620) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956877) (lf 112161125400620) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957927) (lf 1080977167783411752) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1004421476508172344) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 7305739406784581795878) (lf 16846250203) (lf 16846250203))) (node (node (lf 8043618171440365453450) (lf 102265520816186) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 131949717749804) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585317652275527712) (lf 1098993770618060882) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3391773) (lf 7969876246530466807864) (lf 3391773) (lf 3391773))) (node (node (lf 24741763391493) (lf 79173159026704) (lf 24741763391493) (lf 24741763391493)) (node (lf 118211393151111) (lf 963883578277150798) (lf 118211393151111) (lf 118211393151111)) (node (lf 136355080093924) (lf 891787498379329544) (lf 136355080093924) (lf 136355080093924)) (node (lf 3342675) (lf 945864778902536262) (lf 3342675) (lf 3342675)))) (node (node (node (lf 10403029131) (lf 837759151358033948) (lf 10403029131) (lf 10403029131)) (node (lf 32439284424723) (lf 112155286667304) (lf 32439284424723) (lf 32439284424723)) (node (lf 5436465169) (lf 1099000915631702052) (lf 5436465169) (lf 5436465169)) (node (lf 134706416615604) (lf 7748398213060121411620) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12013756563) (lf 878301994572759086) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542185) (lf 95663149137964) (lf 35737953542185) (lf 35737953542185)) (node (lf 16644776150) (lf 1098983325056270396) (lf 16644776150) (lf 16644776150)) (node (lf 1007727) (lf 1098969576328790054) (lf 1007727) (lf 1007727))) (node (node (lf 14832345229) (lf 1080969474624847936) (lf 14832345229) (lf 14832345229)) (node (lf 105565801365684) (lf 6863008549512073887796) (lf 105565801365684) (lf 105565801365684)) (node (lf 1990887) (lf 630578719991365640) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 9003056044246666379320) (lf 3244331) (lf 3244331))) (node (node (lf 30239724199943) (lf 963849490866536464) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047012361) (lf 860278797419986952) (lf 7047012361) (lf 7047012361)) (node (lf 16175161549) (lf 9003056017858387312648) (lf 16175161549) (lf 16175161549)) (node (lf 3514795) (lf 8117513259410799607882) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 9003056064037875679324) (lf 1335435)) (node (lf 1400875) (lf 819740897712635932) (lf 1400875) (lf 1400875)) (node (lf 129206509478091) (lf 860278797688422412) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911055) (lf 765688907835981836) (lf 16040911055) (lf 16040911055))) (node (node (lf 112709673787525) (lf 100066497314856) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412517) (lf 963869282075574312) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033618214931) (lf 1098983323579875366) (lf 50033618214931) (lf 50033618214931)) (node (lf 66527500640313) (lf 8117414159328276348964) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429905047) (lf 878301994975412276) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 102262903357484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869909) (lf 1004421477447696454) (lf 6241869909) (lf 6241869909)) (node (lf 8658034801) (lf 972870983906623530) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 136352529055828) (lf 1826971) (lf 1826971)) (node (lf 12953559201) (lf 1116991671956865076) (lf 12953559201) (lf 12953559201)) (node (lf 2007269) (lf 8560036922513145774088) (lf 2007269) (lf 2007269)) (node (lf 3277117) (lf 891820483728162884) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11074117765) (lf 13086916643) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898317) (lf 810733703155580956) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388872717) (lf 1004423672578670604) (lf 44535388872717) (lf 44535388872717)) (node (lf 7718199347) (lf 7453367388276404027404) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 10939760680) (lf 11745222795) (lf 11745222795)) (node (lf 12685058213) (lf 102262903357480) (lf 12685058213) (lf 12685058213)) (node (lf 64327672078421) (lf 1004423675128807474) (lf 64327672078421) (lf 64327672078421)) (node (lf 9445854497302812360920) (lf 8560262117887677497380) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3959660571) (lf 927848737836482614) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 1080977167783411756) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 122610042732624) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326211) (lf 945853783786258482) (lf 3326211) (lf 3326211))) (node (node (lf 12953329821) (lf 8855139796094808195088) (lf 12953329821) (lf 12953329821)) (node (lf 125357547602052) (lf 9150666030031676768320) (lf 125357547602052) (lf 125357547602052)) (node (lf 15503777959) (lf 7231970428395444469768) (lf 15503777959) (lf 15503777959)) (node (lf 3244363) (lf 8117513256112264724548) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7305658333200028598407) (lf 981891930814890000) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953444497) (lf 963856087936303132) (lf 12953444497) (lf 12953444497)) (node (lf 61028197556295) (lf 909832139095752740) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306045013) (lf 6272640672762163413028) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10805715081) (lf 13086916652) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 136347495596072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 1098983324787834936) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926889558077) (lf 9002839861568947552294) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10478164998020239958042) (lf 981891933633462330) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723839311901) (lf 9150395804158429397038) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 1044953873624399960) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 7748524324844804292664) (lf 3408159) (lf 3408159))) (node (node (lf 88255274378863047984037892) (lf 927820693310373904) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177349128326) (lf 1117010363385823316) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960491) (lf 8560181037701221892104) (lf 7449960491) (lf 7449960491)) (node (lf 3424599) (lf 1098987168514834502) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624270987) (lf 927848736091652124) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 119852807585832) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 663629) (lf 860288695038050342) (lf 663629) (lf 663629)) (node (lf 8121147447) (lf 9002776810074652622884) (lf 8121147447) (lf 8121147447))) (node (node (lf 1482899) (lf 918829992434565166) (lf 1482899) (lf 1482899)) (node (lf 11511308765289750364200) (lf 864790088797028396) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12765696388745191374922) (lf 909834889686761540) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2105591) (lf 6936777505910978658346) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 105564056027200) (lf 270363) (lf 270363)) (node (lf 105565801316508) (lf 837768495059386420) (lf 105565801316508) (lf 105565801316508)) (node (lf 1925315) (lf 6272631650169745866760) (lf 1925315) (lf 1925315)) (node (lf 3522861) (lf 7969876248729490063420) (lf 3522861) (lf 3522861))) (node (node (lf 819750800901554310) (lf 79173159387152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7047159877) (lf 860290892048072712) (lf 7047159877) (lf 7047159877)) (node (lf 131957100675276) (lf 7231862344203410636812) (lf 131957100675276) (lf 131957100675276)) (node (lf 3342691) (lf 990907372917112912) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p26019 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x166c81c47d180861f4212ec39104b9079e0e681e688df1544237423183a208c211ac1d1046908ce0e882328a27153428943bb875e0eea216c3b30859109e1d98426884b0ecc212467983a619e2234c55108d1119e2a8846688db154423642e1871e0b82172c38f05c90b9e1c782e6894f0ed4253433d871a0cf219bc38d066d0cd61c68334840b073c1024201839e0802103c1cf040d08de0e882368513074c144428d83a60a32254c3b5095107fe0e781fe87c30ec41f044e18a9e138226fc54f09bd13762a784dc85bf0e3c16f42e3871e0b8a148c1d305210a2e0e9828a851f074c147423983a208e21f1c3b107c50f7e1d883de87b70ec41ed43dd87620f72215c3b3085512b61da84ac89b3153c26c44db8a9e136a1d1c38b074540be30b902e8a37153428d45178a9a145a28ac54d0a2914662a68518a1970ec487a50c5861643b283ac5a320e9424e1da90c48b0f161c86545a78b4e424a0f2c1cd03c941960e99064a0a30e3c82847d3808a1f4a880c53117251d7e3af818ca1ff16642e985770ce11dce40f8772a1fb1e4c3f1c7f70fc51e4640f8790a1f70d7458250f984aa01f411a50f78b7a16d436048018b42200287ac05d0b7e0f8a879c0c3017e009a878c0130ae207a2877c5790036080a876c38f0d12044c17150eb8e521562255c3b5095543a61ad90e78a662eaa872c1b1068a438e09f815ea1c3054c05b81aaa1bf1c8486c84910fca1f9c41a882b0fda1f7484f8181099943762cb85d6a1b71fe40af875b8f5e1d6a5d5c1b9175543660a186d121af124428143bf80760efa86ac54f09ed434e30a86130b1143461c7811305bd433e3f8881d903e2072866c1b30a6615626fac25304652c762d48df4895719442554a4b963a29445258343146112ae07d84aa97571ca42ac907917452c765d58b2d068a2c72823c03d208d432e2bc801b04090f0602083c086730e3419c50c981e212b2863c051040943162a6854f094d2ec62de85b90e292eae1a7835b175529965328bb1068a2ee2861c3b501e212aa860c3b5095542fe2d181e88e8b1fac3a24f358e261c4479a50bd838204ea85dc11305c942e67d38fb108b63eea85bc1cf0b6a080285ac0b104a10cee1c6833aa16705240be50b18e2e19743734229839201bc11450af839201bc11550ada15a3f1c1fb8fa0a15b100c1f58fe6886b110421f84351f5d42ae38386fd0d8d42a608a84dca14f0e34321864706791de61d585e30ef242960e48073045507b60e681ec8f6b1fac3da41eb831e066409d41e58b52011c0f5403f807e07920f6c03f03d9428e2cf86709beb011c0f44ded9bda37d425d8dd0a14315d42bb86dca06316fc81841fd8e1a1c240fe825ca13f13c42ac509d8c161d0a1ccc71b070606e41ae8398a137182c31550998e4a12342ad5093839a0b0c8495097876215442a783e28f0f20943c35095839a0aec849c04303d542460e0908f817a0382257c0fb095d0b4e1c382d2a0e30e0c838508d8762015c06383e2a11701ec2134781906a1e02844c195034e0382843c7ef0eaf20ac3ab5085838640de08a813a815b40dc3e340a9815200340564203839e080a214c07b085140c60e79030a107061c068508182821412235c551018e11aa83fc07b085541f62f485fea0f7156c83cc7ab0feb1fdc3fa50778b3a41d601f81e8a0e70e1c178907183720e6a837c03d01d6009a836c11303860c1c09d506b8da2050c18f5069871a1b643098714a0cf15341c686db0e29419632880fb0519418e2c781e0a0c303bc364c03d02ea041a362c6c90dfe1b1282fc21903bd413e2d0904f1ead417601a80db014d416e0e282a70476078a82cc0a302ce05bc0d550578376070c1ba50518d26047c171504fa09e414282ac3fb1edd414e7b083e51ecd41462cb8f6ea09f0fec7b3504d802a0034035504b804200341df4453825604840d543c188a60f02824c64f0db60a3a823c0790145411635786bb0e29410e1d985f5010a10a2076c07904a608d2075c0ed01d606aa235c62108d541062a8862108dd0ef61d783bca057074c159902aa07f1544235503d8df618b44199037906a201a3dec8250f791ee61d783c08e6b1cd43dc47d3875e40da3bac8250ee91e5608a81aa8e831d043ca47398e721f4a400c45107811cde39b88008f171ce43c547d1839a0aec0f247bf8f7e20643e8503b8b3a07a281cc3af077d1de620b873d0ef140de2d283c08f8707340f2478981de041a39ec73d0f8507a60e681e88ee320943b847778f1220643bb5035839a07b2819c0d50e9f1fcc302c80f0e9d046608c811d004d1806302856d0c01045e08d8117004d043e088810f004d40c602e8204a05f153420e846a8317062c0c386cf06421ba4816c797106a209a5d1c38307311d0e3f98743101a18aa33cc2ab01de0a32339c6790ade19ca555caab05f20bac17b8ab295572aac5d182ed15952aae17782fb155540ae0778647051940a60dd81130275409e381870107620ecc23750258292051c8134f3582d605c40d54f2f8326066c0be4ea387d2100c1ff8dda83bf07140ef4e899d1240948148ea3052e3cd2744cf2f05460a541508e88a0530a641528e82a04b3cbc812502781de009c2c1828e9e5f3cbc14e82a71d013cbe74b829b1e5d40967458f29053e3d3a811c05500b206aa810c03d020d) (q (ReplayFast.packedGroup 6 0x3adc3f982190c5d420e58289eb147a022c0d79083170645345cd826116be02c48c6c0d10c0a1fcc8b0514d960a27ac1b3914ca3171f9c3f75189974605848c3c7590f55461604489eb0a3a113484c846b0fe62e3c302918381660342841c9eb035e44f43d587590ea20d7c8b180d121062d7c05985410a5a2e3c5c49133172d460630480b30ea545fe3ed87ed0ab945f608a84e0a2bb04fc8ae517b828a051c013515d86a645728bcc503096a1b8a8bbc8070c5545d60db80b101a218143f9855b0e362e7a8b9c725213a440484c51718d161c52231c4110c22118a8b7c64b0e2945b6308822aa16706fc859513186ba44c28b5c7370ecd45a63d587f50ab94166121851d0a4641640be51678e661d940f151658162182c3a9513d86be44f289fc353227d458e05880d0a2c314e438d855aa25f0d7c897515f827e45763678320a2b717ac11947958a9e1e528acc71d20491eee3dd87f296fb04045be515784420c828aac7df099d41ee0dc907aa21b443431550338e4a40cc84c515380820ef28a8c76f0f6d1d3e3a7855c8e9b1e043a6514f816a11928a6c539223944be0d88539225d452e36d851aa23b06cc246808b213244743f981870c0a03428a2c4e9078a450e340810d099d44fe36785390e3640ca897c48d20f5448e08982e2a237182488d510f9746448c068510b82aa1462783c75b10613b2e0a186d10641090e1218b9f22020cfc8854b7d81fa009a121cb9f225e2a9419f8243227e443c1b78b0516fa1b3c1ce826504c227ac5af81b70442450c5c491451e0e085c10a82091e46369476591498b6a451a887d13f173e44bc51e8265221e27aa8a3c051040545162fb8232a27f44fc24489eaa2871c6c29a9108a21f06dc38d833f0a72156c3f787f30eae18148879083a1060582812cba3204a1e928a0c5a1077544fe132912ea27b1c745d1513b80c6034a89cc5bf07c144de0cd80e0a26b1b34282511d83664472897c33f173e44bc5c181b9225a44c6880907aa25f2e6c5cf912f067e0dbc5828b7d2262441c5af825f13d644048925133883a11aa892c719224a4262883c6cf101e182c11088070f021e5c883822aa2631c6424689eb04be2d7c30582212202062e36786e90316209c3c0822aa25f2e6c5cf8719067e28f48968539036644942ad512d890e2e6a895c41d2253055436d85188c5f2034314c62f0de618a2892c7ef0fe620544069124a24f1c9c5d151258dd21bdc31551238ea21eaa890c7291745447e01c9034a23b42648438160a0f71ca483d8ba2a23702cc2315119817a40ba88bc5990bad445603d80aaa2270584843855aa22309945cd510f81162c12121cb9f2202090a886d0df0ab9090e19f824322172e0c5d58b9389de2e4a85ac6cd0dd1090e85a8b9f067e0dbc5828b7d0d9e1c6c12189eb091206dc884d0330ab5441e0c38320a20b20ec03550f98b46079a85acb9f147a42d487c837ea207050436690d6a1f328f45cf8aa50e3606cc87c89eb0912018c2ad8b050fe6022c30280d4a1f31c6c132825f17362d7c243880f21c3156c86fc7f5102142ee1ce837ea16b14fc5c942518c22094284fc5b5218d426e3048626a1031fc43ef84cca0e7068409d5063902a1fba41ac617205e20d481f505b8ff61fb282cc14b172d40ce3f79025902a1ba26fac07d010a40fa41dc04d009e06aa3bfc73b0ec1090e13282430e322e6a121c6cf04be2d7c11082430dd21dfc4184839891a40cc84c418d831a1ff23a9c0d10c561d4c40948378c2e11b241acb97081e1b3484047c380721f0a419c71b0a721562415c00b002e041a414c03d20b1209633e90de903f0e3c85d48198e42427a407c71921351fde0e990248fd71534870477980e61de23f4c1cf1be91ebe1c490b48943164c82d441b838a418a1cdc72920e503b60e880ec84f7072c13d41db838a076a127c383073508ae1c4824e8393072411544178756106a16ac38705a907ee0e381fa84a30e24128424d871209321dcc3ab082d07860e281e083bb07140ee41e3838a078a13fc1cb04fd09f60e5827c872f0e0c1cb439587060e521d3c3a707710f561d684a087530ea41ea44a5875a12923d6c7af0f591dfe3d7877e8ea71ebc3a9418d8fee06323acc7f70eb11f363fb87cc8f431fdc3f447518fee1d42004c7a100111dbe3d0876e8e971e843a5478d8f421e3239dc7eb0e751d263f587488fab1fac3ea480d901e20323e5c80f0f951eee40787ba8f0b203c3c247d9903e1f623efc81f0fbd205641588288fcf20ac3f3479990561e623bdc82b0ef51fee41a87fa8e7f20d439f47e5906a1f923edc8350fb51f1e41a87c68f2f20d43cb478f906a1e3a402c80510291e7e402879e8e8f20643a34569904a15a2399c8250e651f3e41287ce8df720ec37d47ff906e1bea3fec8390df51fee41986fa8ad31fec2b447638ffe15a23b0c7fd0ad106363b1818c8ebb1d840c6473f8eba0632004c73f00111cee39d80088e671ccc004431f870a0c7a190c385064110661d5841889470eb425150eb83a243e2400c3af100143260dc90ea877f0ebc1df50c7839e431a1e0c3af078142a62a790a8a14b0ed4864403f839a00fa84cc1b7213141c6394907083fb178c85240c3818607f2845c3b3211512be32884aea0ff0ecc83f504983a64122835c38520d510a61d98428a1eb) (ReplayFast.packedGroup 6 0x9bc1df908897ef31e40388c8f192a321c3b68749012a03341df8bf698f30b0c62491e5047a31e2900c3910716099a64acc8f07f20ff464a813117ed47fe2cd83baa3fb141c83f51fb89a247e602983e0a3ef01cc2f18418a3eb18d42ec51f382f60e341c5837a878316941e051f186a62c5a8f7c4550f7147b622a8c1ea3d70e341c791e981f6194414851e780761ee264fc1db0e8e0252000c001000607243bb827e9907036c1334a4b871a0e448bf42c385960afc16582c31496320a63fc2f1140d292e64f91e718fe0b2c3828713008640ec64d86c10d360e341c581031495479e15d82caa3cb0e341c8915aa3c704c436151dd82ea0dd28edc64705151da603780968e8f1d1c3b4502182ee40828ecc38d07160dda8bfc079046143f62d084510775420626890c298f716cc1f04b5b8b4a0efa165c2cb23a631ea165d1db18920e341c8838b05960a5c14d8c7f190604bc1ba81752112099a165c38f07220b2c5ad838d16ee2bec110915b18f12a7e1c6838f05160a242b7800f20691ae68ec831485970b2c09786b9192a2fdc2038c8e8d730b2c17491db1892477435c84e30d7a04e427a8c9b17ee08641fb8a9f0d0204348da90fd099d0b2e8ee87050e2645fc36082cb190e2e062cd82cd808a40e2165c38b0d7231fc8ee87050e2645fc3618b8109ea138c64f91db18920e341c784bb0986420c0988c7b17ee0b2c1668215152e420454f4b81953a0bc45c051df8b360efa8bfcc7f23b631248ee86b9071645fc178821719361ad464a84ef170145fe63f838f071a420c63d82cd059645fc8ef51e18c8a42928efcc950d7213bc54e517f87161ae454b91dd09c61ad409884f519362fdc54f81b90e520fdc204917f099d420684090c8a3b7169c35c91daa3bb1ae41c7838b04860c5463f82f305ea2a5a8edcc9f071e0e2c02190350b3a326c8ec8243062a1a6c63f51d98e0a1c4c8ebd1d50d811ae6382838f0e260e2c8e98c7b0d7231242d38c9f053231fc84a83150b3a475235cd1d318f60e3c1c58297053e31fc64f83150d7204bc35b8c9517ee102c64d51d582661afa8e9c38d071e420a8e8c38f0722473e02881fea39b0e1436787faa21f06d488751cba2a2077a8b7c64f22dd472636786e8a38f19f427686a0972f148c366871b036645841b28b968fc302840de817c8f9702cc3f087db0f961fb423286f3236d47160aa86db0a2d2e6e38d8b9aa38702dc05c8026828b051c0a291c180d2019c01351bf827e1b3c18f51bd8e36148c2ad51bb8a4210442388ff2a30706dc23d9182a37316842fe51b7836e12242ae51b58d02043416a515f86ce08848af51b38a7205828d8c76f0ec546be29c8ae0a35b418c37651ab8df2189a837c07903a241ba5edc48717b52976243847314b946a60d985391725469e8d38b530a4a28ca8d3c5230a7228b28d2c5c515d9468e08f84e0a3431b345c9519f8cfa1a8a07ac0f901ea06aa8cec5350a6e1484534519b855a448a8ccc5350a6e14bc5335197871a05240d54bd382920cea4fecbd308f627f25edc47317b5440611a861b2201465631080c708d92e0e0868b829d970d0c1108ecaa3270abc0f351918526420c744518f8642463c5d15121837208841a186d102864484190918f8f321e928c2c079230317ac11a51778372448233ac6470ce945d60a0852b02bd2dee5af815516f60cea2edc7fb22ed17662ec856b0bb545ce04681af090a46328aac0b3035e11ec8c6514d8e4a06dc8c05125806a028a884c5f3046d4126383904905c543ee3e587f2a0d709d4835508381de0a2282cc11f09bd2e7e08a84de973715645cbd0630dcd062e110818a97271c6c8844b89876a0ecc28a4b838d020b4a5afc42302a614623e4d1550f912c160a781aa93d73c1c0b04835891a4492407c03d014509360cd851884872e4c121880f210627aa121cb9f049a090c23f8b8884872c145cd8b8f017a2e4c30b903f081e20d45af824304ca2e0c0dc91210f561e840de80a1205e05f482c8b97027a44d25cdc47304992e4e5c98b9aa10743ec5cf4b5f96be420a898c04110012d7e5cf8b5f160a2e4c5cd90fb84ca43ec5c1512d806e20ec0134b5f906a2e7c38d8543172e1b3428e8b5f170606e48125111a0c6156251ec0b5043e45b241acb9f210628f45828b5f170606c489e87ab0f4214e4126848708e62e6c41a8b8e877b00ec1de510b86b64622841d083171144062fa903ea10711fc1264835817a20d25c9c48704992d7e1268b0504ca44b2582c80f13d52a9622b80a8901f1224126cb9f049a2e0c58281b9226109361268265154a203c0508600901f2e7c1268aa5037a09945cd825f16be203c40887f50e3241645c9855496f708d411885f522152a965cf8a3d036628f48b0824d0fe61fe440687ad227a2e0c12f8b5f101e444241cc7df0fe109365828b9f049a2e0c4f581b5226118be6f48d89041a366a126c24d01122e7c4f5862f173609845af910122e918be5cf871b13d609340448aa5007e20e488081b70c5e156a41cc9eb036e2e7c8b98b5f0c4a4614300424d973e20e40df8b0513d6090c0db871b20b2156c3f687ef0f0220548418b9b0e5e09841d18b5f154a02c48ba830716f607c43d7824d0dee08fc37450838e3627ac0db8839037e41642ad87f3101a18a42e48aa49073420c5cf462f9072))) (q (q (ReplayFast.packedGroup 6 0xb3289cc2470196099a0fac3a722a207d25f0c54f0aa235841ed8be0a26f1534533852517cd42de2a68551010a17d4216507f99ea337c6394d6999a2111c6a38d1307ca35a46925025802a028a6b6cd031aa9109e2a68551084e1094006856d0f7112be2a7854d095d35a62a7854d0aa20f6c1ee8575002a10b26afd1cb074d2fb622183a697c313246924bd7816a45b259ecb3d1ace2e365f68be0967b153c2a685511a8e151c2398b3d17ae05e40818cf506c62e320f3c10303cd355e2258cd09aa706cc69c855a97db153c2a685230a622f725f0c54f0a9a2f8428f8bec9a9f036c22a8c1507fa344a6a4c725091a426469cd0df0c59328e6518c429a6b18942fe4d038a9e15346814d238c8a424a681c0f1095112be1da84ae99f705e42a34cf7807242fa610cc312196308266fc5a3057e079a668c54d0aa2330e2f48424996315342a24ca38a9e154420183e917e630c464ac05307b9320e38d86ec98eb299c530c52314c131b636d81550675319638e86cd2049317e02e9138989b14c432d8819219e1a8a622c72b0d8d31060c79136986f16cc1ef49f388b627ca60fc48f0a3a307a612c2a70482078a60fc51309f610ec5e34c1b8bd6180a609c5f5085530360a5851a8a9305642a44c0785ae08123c5c2d70519136e08a84da8ac31a4c8d141f58066078a003c0e9053609fc0fa81e2800300042b081dd0eca1dd43c38006800309f4000878b0ed6076a5fdc56103c519d6159867486f309bc1c7838b041a082c18a812f0d6e304a13dc2c1071a0e2c0bc8378800f09f413d8567000e0722113c5950066089a3bfc38d07160ae41bb41f58f0e1d920f9c1c703e607d43bf4af38362462255dc38d07162bf457f834514390bfe16482fe80cb167c032422784de0e441c581e1041a089c1334a9f8eda1ed41d34a658b3e19da411c34715fd1e363d68822889b11348fe476384fe1e343b147bf96121ece57981f114e510661608378856315f43374065982e19ba001c0650e8a474c00182b318e9000e032874518b20ac460d91d32406000c8f58c650c7612ec2be8a65189a305c2178457089e31b462f80730bc613ec25187bf0831000e8f58c65097618ec1498003055a315454f87b3100a19a43708c6d08ae305a54fcc6509763252154c2a9153d1d161c6838f055e420a158c0650562162c2c88d1118b241dc61642b180ca0e341c782b10b1a1d1432382b305151d1663a8c4520ee35b2158c27318b242dc1588d1480cb09cc03285950b2642dc1598d148a2f003c00e80a688370054053422784de082c1c8838b01b609a431a8c1280cb106c137838d071e480c841857d05260aac15685171a2230b46638ce314ca0824653823b03ba1db43a28c1f180600ac0328391071618d4136406584de012c065806483f307e411385688a2f0e3c1c6908305560a4c1378391071600cc28b88170ede07841048bfb1906309228bc38f071a420c14992030ade18e42bb902b23d6145c6208c37188a12ec33386970bad145e1c7838d21060ab415592030ade15f42bb902b23d62aec60685170d2e29946038cb119461a740988cac996332c4661869d026233ba658c03309421db43da8c95874e10bc60bc56f0afa180a603c5d71ad929961c683911abd145e8f5838f20563034019838d21060ab41558293240615f431c826f0e1a0674603820903c21db43da83a70cce10bc67b8a650a2e35a483f84371a6929960bb838d0e0a1c4c1c591e314c930366068d57096604c46b14c0d898212ec0988d4a95770e3c1c6908305560a4c901856f0afa18e481591eb17f62aec60b8c0d0976130c6a784570c05303660b8c951819305e3338c17192b0ff46a44c07871e0e3484182ab0526480c31c82731962301c3334bfb84de08241058bfa95771a5c1c7838d21060ab4901856f0c7215dc81591eb0bae0a4c1c68d531ada33cc25d8669192a0d1c55d4c9587162b12606cc0d0976305a603c38f071a420c15591eb04e632c425d8cd0883747ac137838d071e083460380332056480c841863905260aac20d876b100a0fec69c8d49199e12ec34d86668587113c1614c07985a301c6018c1f87220e2c6414c078812340a137d20704de115490042cb985a08f4653426f859609bc60f8c0700c2337c67d4c07859609bc60f8c07192a09ba165c26f23a20b2c60982cb04de307c69183f11a89480613791d12112480267dcc0307ee33ea906c00b2071337e165826f183e100c1f58d2299630e3c66f902b196133fe0378071194e323c67f520b854a0782904c17906f5481e137838f07220804902c56b0aea180a901c38d071e03bc14851ed8dc219a25d3c2f1174d10a62f48428a3b7167c33746b9871e0e2c35c516ba2d6173285bc38d071e34548ed8cb6980f0fa42018c069abf01e411c4c9b80de025264ad1d11805301e8e88c06991f0e341c88c8d8bea021411c4c8780560a7c20d42cb859609ba63cc00b0f7131262f183b88e771cec3b64c1f871e0e442df805d040d2fde5fb8c1f1ac61a6c6af4c1f8d3e1a746b64bf799aa336c34c8cde85970e3c1c890b6858717a483f426f992a321c13780450f7232542d08c8684df325464382c3189209bc01791ec84df10bc64a8c870b4211542238c1f191a2fdc60f8c79192a321c2d082c318920b2c14983910716078c2c78c9b0c6a) (ReplayFast.packedGroup 6 0x1b246424c818a9e154466590cb1901321e10c8c869843153c2a88c209a67475418a474b8a9e15443a54d2b80f208d2692c12f17e933ee2f580ec93fb00a44fe8c3e99d305d46254cd399a60a5c1508cb499a7331414d8cb2971f2e3c5e84ca3994630ba666c54d0aa201ec2164cbf8a9a1544224908a99530fcc1f48d0a93fb328c87e8c2e82b70a3419e4029805201b4668844713f9025e11f815b012d2cee3ad86fa882318ec333406d83ce00a485b8cd1088e01b411e87b7195101b60148cd1088e079c3db8d050a9a00a42a885e9085a01b46688447005e079c2c78b3b0e921db40ef8411042e30140978cc8967710bc0178489012916a62d483be83f71e1c13e404b8b5e012c10981fa8823163c82f402980522cec2084ca18266314a59dcb3b192f1edc0f34c4b873a0adc1bf4c1f826633c260dc54d19f52cee87e854d0e8e316c1208cfb19c91046208802895b717ac11b4411882243f44fec1e70f6e316c3a3c043217d104620890fd03ce153401785450a8e10bc0ac81790f6e340465c8ce500e20a6c04b87471a651ede20183e907f6346c2518c0a8e9716bc2d6858b9896432c62e4411893a12bc87e81e708220f4c2a88c5b18ee319c630858d006212ec038843923962cec3db874b012a11ec631449d8c8e0acc532441183ce43f424e858b0822083410c812f17f110461558be505d212bc87e81e708222b6c1e189fc97cb191c5324adb83ce163c01781df0eda1ed4174851d0e061c4456d86bf0612138c53a8b8383721ca4127907921912b6e2a78a7d150613ac0998d0b1a5e35946a684bb239527f62a78a7d04e61c0c388902b14e21a040868b830f261f8c26784e309d61afc541458b805e079c2c784af034a1c0c38882e520561b042c58cc919a633346408ce10872083425d8d5e8b171c0c0cb821714e22a0c17782f314de29d415683a2893b43f42a785512196127420882170b160aac385819f05ae420c19d8179217510462088d0107d23462208c58f005e077c3b687490a9a29fc2a88a7900e2104404a847b1a0a0fa468d449d8aa2153c86585eb04a61fa48c08323002a07fc16b82810b16085c24e8a7919d233ac22d8ce68b1733241f48cca893b085c1508a6e8757153c2a88c7907b900a61d5802913fa162c24e85538e061c448d1449d9a061c0c388854d0d7e12742a984fb09622f922a9c5531a7512762a68d651a9a12e424e458b80520eac4fe8d031836153c2a68adb1aca3564258858a95b702240f386991a9a12e456d4c1b8d2e43524fec1e71a6e306c4fe869b0d3233340998d2e98371c0c38891d693fb34dc6818d2b097202240d481970aa2353c6978d29026203844fe4bc588f602cc0db874f8e9e034a5e0c54f0aa216bc2d68b339912432c67e49858a9e154464b90cb1a3d162e27d84eb17b9127e2a785511942432c693449d89f62f92024c0ef051d00a61d58049005200c40178d0f18de16a481c40499ad6340c6a8863b03ce162c6988071130a12748a08d0f097610e42a7854d0aa22f145e38bc1074e127c20a80490f6126164c2916d1a1d2cc62d09038930b02241db8458893b07140e58c6f197e0f4e2d191928773153c2a885af0b5a32648658d20875702240f385911ac2307c687845907a501263de83ab00920ee21e9c4390062079c2c68d231aa201c41d5854f0a9a15445988bc5178e2f044c283a7093a127c20a87b100931ccc2b4804907a63492598c4391a46354460d854f0a9a2ccc2488b309837169c637823d195e167c60d4c1f9ac2348c3858d691ada307c1fd8d3a983f12dc60f4d6d8876348c385854d1a1213ec60f8531179935a604484589acf17ac2fe4d619a4602246958d311a02110c25b84590a9a35565e3852317952e3e2988bd895b713ec0d481970a9a15445e88adb0aa6116c23d8d1f171e27e256dc54d0a9e2f740f385511a7e132468d90cb09463244605821315b5353e69885531a5128062988a009a8f14cc29c8be69a67163c01781e29a4b16ac84b8d209a270c640fe4cf58c8e03bc159828e99bb01042d091ee9887433c3534be180a6425a5c7c0e10947153c2a88c9483cf35b40f38c430a9a128c5f08d6689472e3c6b78d691a6613ec25c84a298e711e45f14b8f83ce310c60a8b8f1acd30562a68be188ae15125c7c1e7188635a469984fb094612dc6898b3d88aa1f4a251c1e7188635a4699854d0aa22f446a3843308f62f1c6a789f883cf35a4699854d0112079c2518d67087616446898d231aaa13ec25b8459178d16462cf82cc89472cf42a690fd1a26340c2a38d550206351c532857717c204c41fe8c1483cf35a46998071167a1c0c2a787110aa235bc8c48d671a0635545c790fd1a2612ec0f380310b22472c14990350f6233740998d610d7e13242518d2500160f720f3cd031aaa43f468984bb1ad234cc0f38c730b2600bc67a91cb88720e9a67ac02f0b2615343db876f03c6090467d8cf483cf15342d181e70a8d2e3e6818d55167a1c0c3888495093e2e3c8d1c13320ff1b0486a5035854a0a8c83f4b8f8a9a1c0c3888d610d7e13ac5f244a38aa2153c59e84c91a4a432c64e81c70f9e18ec6b48d330756128c39980490096425c60a856b0b5604bc2b4903519ba1054639869d054a2e3a8c4d16d1ada35a46998d6f1a26130c28e80890e16116460f516d8b42)) (q (ReplayFast.packedGroup 6 0x90a888d11123911f261e286810f913bc66668ef09ebb3da47ae83e91ea535866b08fcf07de3e9a920c4912005436e86d8556a47f0a04828523d9e46100c78c411f823e0b9a91dd111190548e608684cca35b14e484b83652359277e24689dea46f0c2436049df88f2277a91ad0870ab135de6bb8e5708063902919c05308d148c61f28eaa8f23121c3c8522f8e3614c42ac47c98f921192916cd691d7148ae29c835f23a548a66b08fba9ad335a4753522783320b9a8e8c35523a1429685290a8a44b1c942ae4d398e4a15523c8c5c51a710b563c882d4a447287c1af8b14a15b06242324ea3a15a3a8a752c40307ee3a92910cd891d4e100c75c521f823a081a90ec4f3243711cc8e84d3989e634e290cc033074d34e63928d390ab9485e08f82e4a42b00cc0f052078f1e0b524f5c0f7240d05960a089eb2169058e0b1817f02c92cee59d910695632b241798ab0a4270164102507f9d6a41fc75f520180ee4802908c1550679483e02e8202976b11cc5da42db80b20b6a906cd8b08123afa626c67f18993a8e6f88ea31b9d135602d84d507c1481e192828ea04b002c8124e859d760a6474251e3a3c62c4c1758b2ca40305b405142db85b608128e8c1b923a147f603b816d015547be8f78a788f771eec2ae51ef878a29f28f1c2ef05f22c2a8ebc3c5099d4756077828c82f705ec05451d3a19241e484a51d18e5245a484a4c4389e6310c2ae51cb8cfe1a9a61bc053186d46fe23d8b3ea367052419c51a3a3460d641a08b1ea3472c5c1a68b2ea34301e4053519b81e60a328c9c05307bd46265668367141d458600a8234800f18fc003409780de025a626c7171899453629191a08f9711dc3e5513d88fa4532883c1b32365377e181919a96f71b6c5bd4d4f86a2441a412c4eb104916c62d88dde9a33353c68c4c878366321a0fac59503e934ce2c78d32a22b167c2fe510b8062472a1bcc2bd06f12fb60188bec88c702d423151038a56440a35cc2bb0d71433e1a991bea17706c489e50978366458284ac729072d327601c903a906f02f441b4427884e3272494c4731251424e849909512ca0d144475095868e0d7c43b5093929e25fc1a98878a1170fbc1fd8ea4a0ff10141f78eaea0c3074c0e8905f86ee0dfc224c149067901060208449222941660758106a06b1a4c82c42ff84120a5c17f50338a7240ca626c4f118990b4e33f82d29fdf156c87d84649de7016c1ee4ead9d5a0ff41f88fa09d5b376c1f28dce9bbf17942cb858893eb1224243847313e935be02b81aa93e311fc244847313e135b60de80b9035534de6b68d6f1a9e0fdc69b4d6f9ada34646e583ef1ba535b66b78d4f1ada34da6b7cd191b9135b66a784091f3d34de69b8fb89a9f0ff46a74d6987d20fec7564d619ac20fa41f2900c9ac33fbc1fd8fde9a9f100c1f58fdc9a6f10241f88fa49a3334646f483e91bad34661fd83e51bbd333620183eb1de532fe137820d0412336a35cc5a7212a167435c4cab9762408c1024c91a2de0a3a645c551017a06aa643c5250ab10eae27583aa8c37186c2c44c2183661ca48854bf9816611f4304846483eb00cc0fa4b0580f208da3f5c1c10fd647042a68b0497e706f4050908e966706fc1d1474b8366057a2c5c1b708f646f21d5c721233d03b63fc87ad20e1011e2e180ed008e0eac0148c3c808f33740768ca9008d03b602380ed0b160fdc0988c048b5b05d4823458b808e0fdc5ad85c300522cf45f944a98b3e359a24fc59f214615f42fe4427808e0fbc64843b98a9e153484984a90ade003c81c43ab87e6011a076c3e9008d01b62238426808f03b416b806d17f242fc023840316650b5e2a785510b1503b63a585c3005230840368bf90056163c0e283b9075a32ac24f863b0756322c07685690eca34cc64382a705ae16b2076c5dd199a03b468c43ab8b8600a4610806d17f2100c59985a108aa0eaa655c5c3005230846558b3d166532ae036840317f12cce2a7855116652f0690683dc83d315dc2b5867680db128c5e0856b1956308403681e918b932ae2518c8b00a232ea649c56b190315d42fe4be182ea203a076c5e301da32aa0f4c03903d12f065f08bc10e8e31725e0cd4f0b5a2f046408be10b86324c14982a10052339c8308c209927353c2d68bc11902085c2c781c5095e324c1d68be107721c0c38885c31ac232ac3db8cfd00da308465f8d190bc634dc24f86c10d3618ec1218569055a1d94673823b03b934de38187111a6e1694363867480db170c0364d619a9e16b45f08c8b00a2073c2e18029184200dc0778079004e0ebc3db8cfc9a9f2f846458051034a1c44139812f05c6081265dc03518fb036c0354bc197c232ea4c2c017051916b62a7855118f90ee62d685af07722f0409989849a6708640f04cbb991601446034bc1978216bc2d6840b17f12f0609783b88e97340c64943b98b5a16bc2e18d33130a00a46108d0319261d2c25884b3096a0ee45e083c1093d1d2e2d785ad1902170c3a3874b042e34cc4c2869f0e221c0c3638ade98fb32ec8658c7c9927153c2a88c932196347269dc4bb1a3934de381871116b641fa699c5af0b5a16ac0988bf9190a102468d4c858a9e15441ed4bf98a9e154460490cb17f10b5e077865300523084381871105260a946408c851916339c16b839d1a6532162a785512196) (ReplayFast.packedGroup 6 0x11f431552c78616207a962c373166546ae39292c48e3f1c7c24692c50fe21fcc40e880d23561a82962c1b7091a1572961cc9d01c14b065fb8242a57f1a1c26f52bd8bd210b295dc3db24e23d962dd87149b7b2cc422c480b9b7a3d92276c4ed1015406625b84c320314ae608080fd072243cc0d5814716f94ade0e7825ca56b004400c806aa56715ac81c405780ae0f72941c1b5174542b638f92829017182438f85c50c5a202c40887df0f9a42b2158c59f056217f2958c57f0ae217f2914c57b24514abe33e84ed23ad4ab6035804d00a611b2955c3db07c2015c81f482395fa208c58352a980a601aa8c7c1af06ce022c0b244258be210928b4c5e70bf9449e1b9830d16651e6639181b920e213cc8b4478386860884393860b0f0608ac0c18187231d1e0e3c187810f321e8c190817f224d011e02381e69903165c31a8c810ba94a9e2d985d48e771cec0ed4d538e4a354a506c34714192ade5078acd06a62ada943c5c90c51485e08787ea9ebb3d749438f5907ca3d8a412c51f104934ce0158d3285071a3414142858daa0a12907c693242d1d8e2df920e8397072c3b152a59ede3a441068edaa5474a8c10b82111cd14a8e75f82091df14a8677782091d514a7e7b48ed9041a3a3a7fcc7210ab1396e7e28e5b08723fe27eecef504123ae274bcedf041a3a5a4d2c9a5135212444ce43f39fba3e7c1f98fb89fbb0ffc1f38fdc9787121c23f847317854a761f383ff07f23f7294dcea11c7a08f478b5299949e14945db4e4d897e12f47dd4e299c3a39d411f8e00900300ec4004e2187ca0fec7c44e0b8b420efa701c4371c9937be6ff8e211bde08fc70184bb1c153886120823b1c4212ec7145297847a3c42713cdf9047e397a70ec241047639dc1068e269bff37fc11d82411c393b867708e99041a3e0a94ac07b089e02aa557c2f3155d438639287431a7116e62dc82009e2725841a2888a9af71c94870862a8b3b16742ea4d739af608446b94e9d94ea2a0c1798a709cff37c46ce820d1b1539ce7b38db908123dba624c1b90366283a039c073189137fe739823f1bfd2c665928a29068a2c6273bc2410476383271cce391d3a08f47894def9cfe39cc25d8e769b23130c25b8dee9aff38241058e149ae336446b8823f1afd3646949823d1b214a4e6b9820d1af54a4670482131bf14a3e17e82f5161535f69478da91b1a35f41088d809b5336a410b82091b3d36a66d48dbaa51f4a3c10d820f042a39aa947cedd1cc2084c74a4edd8432082c76e4da9841a364a6c8cda9041a3642334c63b0cd136569478dc71b0608346ca528fa51e3a841098e62a51f082c10c8ee6a51b165c2ea5153a2fa13da6d2d1531a6d2ac65588ae895c713cc5714d9b9b363692945cbab14e9366e9458d9b1b114a2e10782151ccd369676c8e8f041636d2317cda50c5d366e1048d9aa5133d4c6da84031ed149f676d8f6f042636e291ed23d0426086472f523d9cfa082c7664da59b4a084c10c8e669b4b3ae41058ef49b4748f46d18da907f6369291ed23d081249f26dfd2891b8e36fc1fd8dc2a5134a2420484031ef94a267c183fd1f211946087813a81f7194407d4c9f80de08f464f4bc78a4a2f1a943cf5d07f60fbc7a852858022007c05552838b8a18b25dac48717694a06393824ea4ff34e486fd0df0c5149f61fe8f1aa21b1c94886527b83724976394855d20f245da7c5c09b013e045a6bcc4091af13dee0c881a101c1132e33e84ca9e0f3c1c21e84331ef53c1e7c584311f010c7e367813f1e0e1ba2169c1990342021c087418585a6061418f4537836e14da889c65b09e214c45cd4537811a14dc889519fa4ba45723c6c78d233d40267b486991ed5401e7b390090d36401a7adc1b90ab903ee07d84ac9b7b36f41f58f5aa4f33eec7ef83eb1bd5498e140926306713fbe38d8feea4ef0f5c02f498388e611fc4c151119ec23dbc1f48f568f7714e4888440d8f76103293ac5b707c53f6605e84689bcb02e402f4ddb9bca3f6420483ef1bb53f666f883f11fcd37966f28fd907ee401a756cead1bca3ed41f58fd8a4e737947da8403200d49c62db83da9fd73fac1f58fcaa4df01dc03a81aa939f11cc4e7432581ee0c94144526d80ae0f7a856c67d078a42b426745ef8bde08d2571c4e915c549ae04081aaa4d314cc8e9526781fe009a8e8c47323a149960b380aa8c3f13cc30f526383320b8a930c00b002a02aa92fc69b2039497681691c8a4b70ed48e289aca46b14e491a9106a36b06dc62651b38bde08ca142c371050a46ca8bac35722e9453e0f891b4a1f711cc1e2855d21f6453a914c01907bd1f2605a84730f9135866b0922885070c0c1415259836e11ec2ae46238aee15f4311525785c60b8408d8202a48b14fc922461f8e2e06cc30f434b827e0d2c0af50b18bca17f230fc3650a72197485885588c37187c30d52558e2e196c35144d9876a0ec426c525391d223ac2c4525185e6472a927c113061642f2141c28322452d3627984e91699493675883eb1d551aa62e285cb15011a9635486f10d49492e0a584aca1b71c6c86d44c58cc6131286dc5350aa92ce62978531167142c63f887ef103a205435186f521612f3e23984ef036614cc86d4b8b979e19845c55249a00e3ed41f48fd88f9304343e452478d9a0504922c6e71e0f3c1c0af52438cc6)))) (q (q (ReplayFast.packedGroup 6 0x165411d84a106321d943b580070eea20146a581fd1a5a17a4161844d15de47b46ad4af3871a0e2c8ee4003871a0e3c00182932105000e1c6838f210647ac6a58af31ac612ec1db8003055a33bc120843f83ea10fc69e4af3871a33d220cc38d07161062578c38f14e12bbe25d84c31a96141c6ad4aa984ea3ca2546c54f22e12a2e8b7829089af135c1f140f18b26309206ac03701e1033e067818301a92a260cc8338950f1c740a0852d15e514de2428536946b1c648e448c7840207fc2ba91608f670d8c41a478f891a437c84c4185869a06123bfc23100fa49aa39dc2fd20e109f631e831904f91b7e18486890d8d1ae639291ab091a427231ccbc90c9a2e2a2e9c58f03b90eb67c18f7d07de3de21bcc58125f90dae95e845886d34bc416242cb8f1e3e8215ac57b0ae6174a154c57f0ae217ea0fcc56b07c107de0e892b683b740d43b1920e831b1a24171409386d6024c1b486df036a06320e3c2a918b20ad40178cff03f2076c3bf826f071a0e3c8418cb70596071c57d829f052e3454663837914e1071e0e3827704ea07c40fb88c70e750b2e1c7839115de09d457842b583f2076c3bf838d071630b40018a4b196e329c18c91dd19c507e63bf870d033a0e3c1c886b90596338c616817514962a246538221146a30448f98d0d0a3214945b141db856a0e3c0fc81db196e1dfc1548c5904de0c6467182b7198e082453841f983b632dc13782c9198e07e415b8ce283f32a1c3bf41db85261dfc1548c5904de071c1c6838f07220e2c8f480031a0e00bc1d682ab055a480c1598cc719c618e42be8d15041208cc2c981db194e1d943b588050f662a2c0fc8af495170d1c17986648f670e3c1c58b0b068a040c50f477f8efe09bc1c683910f662a26137838d07161ae41658ce3185a000c0ba8cb706ea0b2415b8cc68eff0e341c78b090596000c3bf8cb685970aa462c808923ca0b2a3bfc38f071a2c2435c8ce305523164137877f056e331c1048aa88eff0e3c1c68b090d72338c1548c5916ee0a5c14f8cc70efe345235cc2a918b208ec15a42a98e8a32dc13786b9198e0b24154838d071e300c5548a7104420ad2543c319056b479465342a998de0ad41548cb6856b310c137838d034e06541c8838b056a327454542b5951231bc13781a7032a0e441c5827504ce32646888213151a2a1c53682b50686338a544c26f034e06541c7839107162a2464ec21304ce344464cd077258531be137838f0722331c3a28cb705922a24601c26f041e08446018c9d1a21310e67b8c02987f0e341c782ab0511304696c8c2c979700dc82c816b08a5206e27987210b960bd40f891cb1886206c0c092068f6f295429c8bca8b37010c81d43bb99ee0382036c06d18de1edc58e8d0e83bf153c2a892fe80db1edc6878cdd250215441dd8c11195e077c66c8c371a4201b46a18d310aa2116c31a8487167d077e61f81df1a1e2e0401441df8776304461f802f195e16540ef876d0f6a3264885859b1a6132663888551193235ac6918d51096600a46ae8c370d6a454a64cc4bb2601166e98483a687770eec698923b00da343a1ddd3071ad6164c61f83bb19b2082c64c85b50b3648ec687459b8b364c1631a85d4877701c40178caf03be48ec3b68d0f0e9200a42cd9305012a10bc1dd5309885e3342983d23b0b22343a982c0cd1a854c0e2f58fe8a5031edc687523b8a9e154420183eb03ce4bfc69047b78aa2350c3db83e507fa079c6908c37182132be9408caf047a30fc6a1923b0a9e15441f283fd1a42325460853019a063542940c5eb25023fa40f352818b8600a461f87b7247733746874fe98b2e18d42fe4cd983ce085c10c8cd9025e3042741c71b24751e3e7f484bb1fc11b961ce8e82830b0bbc13a86cf0e2e19740c288270dc906163c78797030941e63b180c720451f9e29c81b317351f768d5907925011bc629490d88ddf1bc43778491099a140c3f387dca5ff16cc1ed414f82a6053a97ec5730c054be60aa86d709564be297dc15525f31b6c19c52f78626070c1d152f58f5a2e8a979c59f21614bc62b985850cdd4b9e1d9859f25cd4bbe06d8458829f053c01352ed8bd210aa975c46708d21c3c0d084e0849b119c23487090499452e05084588daf05548a546d38da61b5c2c452e98c2e40fa334c59309721b841538668a5cf17a42c452e58c621c52905c21724154b6601e92d880f7113c03d80a6a5c709941bf52e1848e09aa052c0db01494b7e03a807b207d4b76065806a81e303c401352db808a168422387b8a5b305d494a52d7896e07d295fc0672179354e304853308f2354a6fac4f5257d07ee30b8df52301000610482c903b600043b2856703f532368d98c8d207d49361c786890e29304e0428c12a047017496b45d18ba2173c2c44ea58d0e1b02103d023040d361e6c38ea524994b5e2df83de9b0f36346c283e91b0d44261959108a5ab45bc1455243a48626844d986611265490e326899f0cba24aa326c65b2485192632686490e291a2e34587150c9a13825e4cbcb170e19745e4502da05a0c828aec7170d9e457481686e6a5a7190c32087148d6f1adc339478d836a1c8c3c6824ea5a306bc1b3808b02c1335e36685290dc509460da8477227502d605a825099ab335c66a81aaa59f1a143418588a59b17ac58252cb8e5a0c3c96252c98c12) (q (ReplayFast.packedGroup 6 0xed480d9011096e3f1a608c5330a3e210e421853b10bd161e6088586984b1c8439289ae98230984958454986a61522601cec31d0e0a647494bed8c1244325e4c5390a6222022c3c58717112e2e34384d8971315c42bf860296ff0ed4161487f87620ed433f867d127615844b845878b0e2164237896d08f606dc1d783b511aa260438d887f0fde20545bf887b0a7625d429186cd0dc63edc7ff84bb12dd2dfe29c8b7e90ff425c8de887e8b0f11bc4b6885908f606dc059851d11aa260438d855b0fde1fcc40a860516fe21ec2a18b7912ea25bc4be90b519ae0cfc1a883630ca6254449290f10b0e0c1414082c48b0f216445490f10b0e034c03083111b352dfe0db871b0ab61fbc3ab83b3076a0d9c968918f235204f44ba86cb0a352de62a1897512de196c66b4b7789de25ba5b1c35323912bbe2a1853a88df1884237488392a21b3436b897490ff25d429d887a8f970f148a284e90f9511be1d883b3018e11ba3a9c1ed0ea613bc43f8b7716f204c41d783b51bda2bbc1d783b111062d8c7d14aef875e0ec45774b79875e0ed45844b778b0615c4081867696c70fc47db488387620ed425d88829613403c7e284bb20392bbe7f683eb1f99220e7f183e51ffd21fe29d85310a3e26b23a9c1ed0ea607b45778843091206dc27783b107660ed42ab87ed200a35047f98fff1fb6220c59e887e91070ec41d983b5078a117c441856109ea21d444691530e4219fc38387fb0a2613f44434aef89de0ec441b887f08e61d4c1d783b1200a3f6c7db83eb0262379a3a9c531112114ee0a58b888a4f14ec29389ac8e9b0fdc7d141ed91021d340f6814b13361d4c42e83af0766116446f89870a42023c2428e548ea7237c3a681ed0296266c0a48959075e0ecc577896f04ca1d4a577c3af0766448448482630ea71164154474d83da052c4cd814912b2066c1d783b30e9a25bc3a9885d0142261c46f852106863c1c7c747538e5202245778753131e11ec46f8343221d1d4e1d883b308de1884484912111bd1d3604481ed029225641d883b3161221743a9826111be2424110874d131e2cf630b84668e9b460c3a68bd68ea707b40cd8b0910ba2bbc0db808907620ecc4ce8725091a11a44c786090ea52c262b8857f04ca02842ff4aef87620ecc05880b315dd07b60f6810312552bce063904085570cec19a86fd05564b120c6c28103192bc64a0856113312bbe4c79041121107b60f681bb02f907b64d081ed06c6237a0f6c2930ae226845c4899b0a4607b446f8e9f03aa22ba55dc68905c243dc92b4a9f8376465a4e0c1432269206e27984ef15bd205e1a391128f7f3dac75d82a11f251ed6225903e8f3f0b942dd869323f11e1e18390d08ed319fc40d4745868e472236fc4f30b9610322fac069242d17962dd868723f117862f285e70e29177e1ad89c08a931c6c29c919e8a0f46fc4f144a18e1e1c04363444d8e5a1b7a21fc1bb257102fe1c880bf010606aa214c179020d10662dd868707c50f5e22784288703112c83e42cf817a4ba2161c1150d0e13d426e427d836614942ad427ba52e3a6a124c2f516f108a60899212823f1a4c08f42278db20cf2042c0850bea08d20eec6490959069e097909f21da175a0b2c689258d058614090c481cb04fc1a9816081c714b40b240938c2e0f5c236406f8e5a4bda003c23101823232001c56d0afa19da000c38b000233bc001838d06ed00060018001038e001c0f28c68800f00040e380930a3a00040e3806f071a000c1c79083197a0a6c19f8195033a2cf4003817d157501be1c68003071e420c65e829b0716358c0378d5b0dc22dfc5c28343160d024e87e8d5a800709bc0d181a7032a06741498003197a47ac6a5806f1ab6024c677874505560acc6348cd51ac608243348593102e1dbc00381dc8127000c1568cbc80df000487e81c68007000c6348001163a071a001c0e5000633bc003826f071a0e3c1c883190f7d001e11d80e480070afc634826f032a06740d181a7056e335410482c915e247946568001038e08f466e8c3a8003000487c8003000247946568cdf19de08fc3a28cbd063209bc0d1838d034e06540ce838f057633541648b088007000483a8c3a8003024c000800318760b0457940038002000c14991d8800700048f28cad18d208f404980330b2a078c3b687490006356c221876902b21062001c00104f6024a000c09318d2000c65e80330b2a33bc000822701ca0a6c12081e30eca1e1c3ba806f0632072400381fd0ace352c696827f0c8a141c07184ac800331a40018cbd19de0a6c049859f0066165413781a3034e06540ce83911876461465683190476001c0008d4b19aa191415e8676844f356c6348003197a0a6c04980330b2a1c340ce82410886078c96b876d1a961d248f080970a32323c656409398d2358c113844d19de09040018cbd053e10fc04980e5a3ca32b2049c595006603c43b687b50586356c3b5879f0e921d943c387750482000c65e863d053e09bc1c0806f063209f4857822903fa09fc16782d10bbe17841248d2d01ca024c2258aef0a9111360018cbd1ac60a7c0198595071a0e2c8f28cad047a078c3b687b5058648246ad42c389862fb2113cc69000632f414f80330b2a30ec1618cef23e64b646ad8d2d044e130c21b8a9e85870e448c28cad000632f431e829f0066) (ReplayFast.packedGroup 6 0x26ac4d98547075226cc4cf851f057a23ac39cc4950b171c6c1ae90c920c642d21d4c863167a26542c587ef102a1b3438d899f0a3e0ea437147359ba237741f48df28e67098c48c40ed81da3d6a393c47917d91aae2398487132511863f687c70fe21f7c95783c50312118231fc721190d105e1d883b50cfa105a316c36f0011178e11e8e2e893b127424389b08acf0c1c877881e8abf0d6417c90948a070ecc1da86cf0d9a248c36b892e83eb0ec41da867d0cfe07d226dc39d1b2912962b885790bad12762398b3d132d126e30890fa89330bcc3cc449785fa48aa24ac2650315124e2178b8888530d4c87143ab8e420af41d883b50d460eac20bc67f0a05104e1d883b511ee1584486440d85da453a1e7c52503661c6c92343cd86be2a1a052c63f01490f2e855833c879310147d243c78e4e18b215ec4e909c60af427789988753040c32643938c16264a17fc3070726161c87790d083931c741cb407180e208f42f181c8857b0ec41da84da84ff067c38a41f5923e158449641e385d243420e2c5952429069e160837e81d31a2417040ab8b0e2422052c0e9063209fc3bb81fc800b43c4002400982920cd2002c005075e0ec40048095a4920f941fd8fe6801315c42bc9304800b07d442c801b074a0ebc00983b107660ed47d08fad1f7a3aa446f8429000a124424b84990012390c01780710156078c052876d08261d2496e8094815721642c18571075e15e42c785931f8e3f2424e8a6523b60af479c81a717161aac7ab8eef05c20b244a140a5805e071420681e3079e46c2004c8590036004c63e400583ea0ebc7548429076a3ef41d98fad07623e8417f80a51c8600bc004855f0ac6159c0f187650e6a1f3c252800511520ea2004c3af1d5207d446f80a51c8600bc0558429038a0ed47de83b31f5a0ec47d083a5001203a424d8f39093a3f242c981e30eca1ef42b483c7082d029642c8021002605dc22b80a485ff07d405583af1d52237c21481c5076a3ef41d98fad07623e8442c8583004a15c41d2857907960f141e6849509260f2420b80090f8a1cf401787410ec2390c2c7859320423f1c7e482b3057a069c8ed8f391eae3bbc34b82fe81570ebc1d98fad0042004c03880aa87930ebc1d98fad00420e94009855f081a02ae721817708ae02aa004c1c50e720f241e280090e661f5c3b288828e73071420b887b0f8a1f041e6876f0e72220e5fd84a490f700243e2841688530a4c42c83af085204bc7bf82a11ead10360e2802f00e2459a0fac0130036216403583af076207d47548eaf07ca3ad20fac8d510b201842b88579076224ec47e89510b8617542eb883704ca2e2c0c5896d12de12dc0fa88ad10f611cc0dc8729081907d642c83af07660bdc0fa80db110525be1d883b51fc20f947fe496d876220dc1d78fa110f64a844b4c26321dd254647e83af076225444b48c2d07de49224b4c8fd075e25a47e38217115d25a64a883af07620f949244951875e0ec41d983b51fa63e847f08fe7086e165401984b7042e357a49dc12f10b124967ec898e91fb0ebc1d890531ead23561d783b11f8a3f941f290049107396c4418fad0876390a454c45b1f69220e21b84431c9d21fe38d923490f722cc1e288ac90b30ebc1d88eac90870a0417082df0e0e2a22214c025002610a2404c5830ae219da3a9c60b0c12265423789188de31c1c37e86c28a0725342b089a689b3147429c852310850aa61d883b31fb1062e0c5898081a306dc068418b92de2ddc43d818b0a7625d4291880919321c6c441858711fa0e2415487fd0ff61fd43d088270ab61554371817f096a140a154cb7710f6062c29d89750a46202415489790e36220c33d84d90aaa1fbc40a86e9067e1d4a0c5c18b19320aa44bc871b16ee21ec441858711fa0e241da851d0a8625d44b7885916f21b8c4be86530cc6249443f87ed0fca1fec647872b0b0e1a04378893b12a20c141408aba90ff1474441871b10b21b8c4b78809075e0ed42aa84c1096a3eca42cc96f0a3a202464c871b1106161c47e8389105e209c3fa87fb0aaa19ec26cc4e309ca13644b848098316326415489790e362ddc43d88830b0e23f41c480210afe0ebc1d98b3d12da11ec42c80a1115243bc22c851d046a2354878896f1012209c3c087fb016a21fc0f8897d02ca24ea404c3af076a1ba437186531bdd062e4b482a912f22ddc43d818b0a7625d41d98b3d237625b20c5c18b09f215120c5c9750b0e23f45bb887b07660ed460687090762119c4b686110dae25442c389690a6a1c6c47e88d506a2062a154c6250552329c28e8c9d18de161c47e860b0e362ddc43d88830a8625d44b7862b1af64384408880902fe1e8440a9178994f18945bb887b0a7625d42918c9d075e0ecc8a582a898df0ec41d9847918dd32762c388fd0c1621645bfc1b7091a35ea441c3b3076a1b3c4414b7799322dfc4be871710fe161c47e838907660ed40d9853916ee15643f687f50ffa47344414c998b0e23f41d883b30c0e1844233896c96ff14e40d9871b07660ed44b78c990dae254409f835316fe25c427285590fde1d5c3a54c9992de0ed44ba8c8d191f0b0c4b84c8d8a7206cc38d84e52206462c2ac4b3d87620ecc59e4c6f9fb225b22c3d2b104c6161a634c1b71af5316612c81aa98874a4410c8d7e9877063c1d14c2d875e))) (q (q (ReplayFast.packedGroup 6 0x86010815f05560c6c440865b17921c5c36781ed10da0d4488986e702ff05fc81641ed82be0aac18d888108e2161c438822110d9008618e853b0636057c15582bd072600840f6899b0a460b1c4a08185082624ac1b9818a804314ec155831b0b0615c43378317004a00842bf83af0766196c2988471058e161c14882391e863c9c18c8f9b02ea11621c9c53b0636160c2b8866f062e0aac010857f130e2624290865b08e2161c11c89011e4e088446c431d87660ed418e8545181a1bf4155831b130e11c40c580250726044c893830720910e4e1d983b5063a151460686fd05560c6c4c38471031624f40c29127124d0c7628e82ab06361c5c3678385057a150c163831d08c62504209834b0b0e263c48486110ffa1fd42398554863b14742a1831d05560c6c1d883b5072619ec8be439388e2161c2a1851d07520e4c48886110c16264459e89a88753196c38b86cf070a1fec41386e2872711c42c383b107660ed421492eb07520e4c4824429828611c40c5851d0d9e2cf4214845d069a0d44464445d8cb61c5c15e91130dce06dc41787f50f42155489a845d04ca216a238c6cf0372205a214c18b0e5e449a209c34705e6474a18ec31b05560b1c209831d12860614081892c88270aac18d87170d9e0e1415e8463133626644a0834b0286263c20987ab0ffa18444848587068e10a2163c2ab06361c5c3678385057a0ec41da8561058e118c4cd899902860d2c4c784130ffa18444848587068e2eaa209c7f50fc61e842ac8555226a060422d84ce86970af423782a9167a242442e899d2356182c82d42c786360aac32d83b1076a158416387170d9e0c744d1814311c60d4488986e70372209c2c3879722ae104a18ec31b0556209418e835111cd0c76412867d0cb61c5c36791130dce06dc0dc882710be161c8e682a9122218444c8431b82be0aac1d883b51342224418e8561134e0c6c4c6882515de26b218dc3b1076a0c742b089a70556268418d882513590c6e4d0815f11220d2c18d82ab082e0e1415e853d132e1c8423885550fda1fe43fd87ad0c2224742c3873b11810d2e28e853b0a4d0c761a5815f11220c6c155841713420e141d883b30e42131c4d6851f063a1fb43fd86070c56119c4cb462b8c2224742c3834311dd131e15587210696057c448831b082e0e1415e83b107660ed4606853b0a7a1c1c28e8543132e263423885550fda1fec308891d0b0e0d0c8a98004869725340af889106360aac20b8385057a0d2c29d851d0a861c844c6853d132e11c42aa87ed0ff21fec3d68611098e247229ec15f11220ecc1da8c0d0e120ec4233434b935a25340af889106360aac20b89a1070a1c8428f831d0fda1fe43fd834b0f5a131e2c3842985e642521a5c4c712390c7639082bd093a155218dc3b3076a1b2c3688c0d1359057e2c185710cde0c5c15582bd004a00842bf813f085226842998721036615643f687ef0ff21d5c3d6853d0c56161c11c834b0522057c1d783b5063a0c6c7808f0509763c0a1a5c4290c56161c48e818b055606cc15e8721134214cc2ac87ed0ff21eb429e86cb07660ed436889ad0a36066c0c787ef0eae0d2c499878106021bec19f831d0746409c5eb89968df710a415589a10a6606cc15e87210ab21fbc3ab90e28c570aac21481b3057a1c844d085330ab21fe43d68345212a0bf4460453d83661c8420b83850ff6131c48e8587068a2e8a263c6110c16265c59e89b0885305645e481b30852131c4c7846306a60aac38b853d1212161c97a82ab0e2e20c45b1453d8d9e0e1430887ff102a2d8a214c4c708c60aac38b86cf070a11bc1548b3d121221744ce81af0c161bec3ad8428898f160c2b8866f027e14f436782ab0e2e0d4c32d915d0dce20bc3ac882d0fb20af40ac80250026041c92284c702c6439414981af0b0e062c18690f1057a18ac0988005047a3b02315c031085e0ec43158c9f1b1e0fac759462ba1de12946be4557a5d6265a29ec53d0d9e124c4c6453d8aae18ac2a0853d134118ae4c6853f130d155e1558493131a261c38b83530cb61b9c41388310f2e1eb485d85871202457c46c446385560ec41da84628a5f39dc71345218a3e14844c34495892248e2231c67d0cfe2bc21d4c6090c222452155c2bd0556262c23189af0906267c2978d390fe620343a983a888c7155c4cf82ab131614bc15e83b107660ed441b899508e2118c4d586d712c626cc38d90db0fde20543a2849488c70aac4c583b10aae20dc4ca8471133e14bc15e8265031643243f687c708c61cca2abc8630e820aac4c58485133e14bc15e81b70aae1fcc302808f22c62464237918313290ea6612862a85570ea41558c25135e1d4c39e87428e83160c2b8857f0af2494a39ec2ab135e123439e43a9933e0ea44d5851f055630944d782bd2356155439ec86308f20aa44ca458b891a18aa1d4c3a915de22321d4c9b3076a0ecc36b89630556309415e83a885570af41d983b505561b5c4b189b30e361cf42a1858a8e7b0aac4d9871b076a0ecc36b8963057a14ec2c5c88d075306cc1a987ba85572cf44ca899f057a00841d789ab0a3e0ea44d9871b0d9a162c2c3818b06d6461447582ab105e1fd48669259111a028443142ab8e36267c37486e3067e0d9c1a8864d111a258c0a482aa8b1726cc4cf89ab0a3e0af42c588ea8753) (ReplayFast.packedGroup 6 0xaac1d8810b057a00941d7801302620b1c083818d0566202c126898f110225641a2921a849b093408582bd09722e0a163c005061604c4126812d02ca43bc23790c502260aac1d8838f0216006c1d7801302061fdc404880b058e12ec6648c58858f042c15e898f11be474449542ab8b0e43ba11cc239000a0c2c1d8810b057a15c41d78579026217548884239800a431418583b1076a158408582bd0b0600941d9899d049a269436b828f020608e4934888a849b042c1d783b1076a3d7c7aa83eb1b6d08e60898005061606340818f1283eb1a0424a410b821606e41748005057a07d411c88c1093a0bdc178925d126625341a18113031a259a11cc10b03720af41d883b306ba49745d5848908e61364298892483eb042c1748005057a225446f88ef05ee0bc429888c9119a2eac089818d068e23420f1cfd90d55042e2b8810b0afe17f2085c18b0b0e006c009826500d643bc0f1884721e2042a0f1c013000a062c132801b00d6161c87783b505860594878810b116622840e5c7cb02bf2cf4456410b85d218d46be40e78e5a1cac13640ab8e361562016c36f1665008633082f90f190016010858707620ed411c8561057a0aac0af802d021614c418d87ef102a039c39086ed06ba13dc00240218472072c15e82ab02be00b4085853106361fb439080ab03ea0e0c16382e9049a008428188f30c221fea010c2ab04720b1c0fa82fd004243bc452828103c50b1e0fa82bd005a042c154c531170507d611c81cb057a0aac0af802d021614c418d87f1103a062c154925503ea0c0412642a9831608e40e582bd0556057c016810b0a620c6c3f8881d01ce1c842c185710cde0084174824d0d4243bc15482111ded0aa6452889d06da210a126c3b1076a158401082ab0cf619f40fa895b0502448a11cc2bd0556057c016810b0a620c6c3f8881d004208e449b867f24aa0bd44524239857a0aac0af802d021614c418d87f1103a1fd439080ab07660ed436b8239070e19fc92a82f305ea161c12687fd0d9a22da126c611113108e61da83b30dae251c07382ab0e42042c01682bd02be14c4126831a83970af4155815f005a042c298831b0ff21eb43f687810fe2207407380ab0042160c01283b3076a0a4c2af85870316072c146823911ee24dc36b8947172e21d451e862c847319fc177925483970af4155815f005a042c298831b0ff21eb42af818b0526160c01283b3076a072c36b828f05fd072e15e82ab02be00b4085853106361fe43d6855f0316161c3f788150fe22074073872103961bd4366925505f622da0e5c30703861b9c19f83a30dfe159a085c0e705560af40af802d076a0ecc01089670dae26b428f831b0fe220741d585830ae219bc1d8810b129a158492089a682170bd446040e785561c84055802d02be008415e83af07620ecc1da865b0cc2197c32b924312ce105c36b89ad0a3e0c6c3f887f50fbe0b1c20a80e7129a0e1c08584bb09fa3e7c22f87fc82170ed41d9802112ce1b5c0af83a91ffd039e1da83b312ce1b5c4d682bd074a0ec42b08281134e12447eb84cd1e7e0f4408581ca815700b40af85830ae219bc01082ab057a0ebc1d983b501563eec80184b701ce1c5c11c89550dae0c6c4c8824d8fde205466b423982be0af41d883b3076a2cf4234846725d6066c30387090a3643844d240e787620ecc1da8967132e1b5c97589ad0922269a055c02d02be008415583b107660ed432d8967132e1b5c1548b3d08ce26b443389b10c0e147c634402d82be008415583b3076a118c4ac89a10dae1c5c4cd86cd015600b44c7846f167a24244ce860b0b8a40f2016c02d02be0af415589a1076a0ecc01089590dae266c291831b0fda1f9489a86cd09fe039c38b846301561fec307860d107e0e9411c86590caa1d843ea846107a908e60af85830ae219bc11c402d857a0aac0af89a1076a0ecc01089590dae266c291831b0e2e1fb4366846301561fec30889090c1e18342c185710cde0ec422f824d1fbe161c0dc82ab0e2e124c41f83a50cb219542b487b1074e00b436f88ae849b0ebc1d88f9e81570e0c1c480aa82bf008415583b3076a057c231895913421b5c38b899b0d9a0b2c126898e859711bc1a58389121109361da83b30dae266c29182bd08f611e442e899d0e72237a0afc5830ae219bc0af831d07ca0af41d783b1076a0934165431d82be160c2b8866f057a0ebc1d883b509760f941fe82cb02623762126c3fd026237820afc24d02be040c921424d863a160c2b8866f05560ebc1d883b3076a0e4c12684130852196c448925b0a563efc7d1849108b6155c4d34429875e0ed47e68fc309f6221c29f925a8827160c2b8866f00420aac1d7896712be196c2948fcc849b160c2b8866f00420aac1d783b107660ed436b824d12ce255432d90b88727160c2b8866f00420ebc1d883b3076a0e4c85c85470dae25541548b3d10aa12344b0439380420aac1d983b50cb6259c36b8546863b160c2b8866f00420aac1d783b3076a0e4c7d58fb10cb612e49218967063a1b5c1d4c1030a8d0e4e1d883b3076a0e4c25d83e51fa10e4e2c185710cde0ec41d983e51fa90c761d783b3076a3ebc7fb84bb1ff50c6e3908554858f0ebc1d983b51f5212ec7f8423987663fd20f6c67f05e61a8a010c4930041057e2c185710cde0ebc1d884a51ac1)) (q (ReplayFast.packedGroup 6 0x70c09783a28827074c0e7878686d3074c0e78845117e06dc38d841311460da43c3889e882721140e981d102be18b445a88690116038a1b4c1d703a607441108eff04ea01bc1b4889a869b104c214834c8827075c0e981cd003e073c0e880110c5a0cdc19a80a30e0e066429782e7082622fc0f8894a8827075c209836703e221ca224c22111450f4631a83d0885301bc1b4441783ae16140e981cd0ae6073c47681c300de0da41d188e90ce22314183865d119607c47688ee9053639b220ac8770116214a209c1d303a2224c1b38351114618b443443d5a1a2227a1e8c1cd039e136c6be436983a607341868368869b0d34462892106a224c21a6c3d1069a0d8c46743d191da0d244b243c58606074c0e790d0876b04546fa43b38a6223721d8c3af039a073c94f81cd039e3f721d7c1cd039e170c94f8211042e399a1c9c5730b0217f20ecc1d303a211220ebc1d70ae616040ec85fc844b234c4bf8351129d07660ec85730b02004413192b5245240e47f48d3683ef0d1c94141d9818e18840fb41d7872608940eb81d9121e057c1c2c10306ed076648d81d90a52241a0ecc91b03ae23ec0ec83848727246c11281d710de0dec0af81d711f60764487852d070b31940eb81b911f509e62919158844b246c0ec81d711f645dc3d288150e52089443781d303a214e408583b10d960cda112c1d9118607342b98581039e09e448d8fe90bfa0de431880a1112e365406c827b044a40bc3da890f0a463a7a112c22508e6240a13dc1cf056a38441068e3c844b09e40ec81cd039e09ec74d8ee301b608946e142b5839e074411e8ec9041a3c5a13dc1d9118607340e8827b03b238da13cc1d704cd09de94b8e36844b082c44b41d99186075c47d835d1235075e0e981cf03ae1e1c47a41d787260e141d988f903ae23c4081891b10de230c367813f0446212c0ec8759105e0ebc37542238ae616040f9c2650bf90766045910683af075c18983b3078a23e20ebc1c307a2225c48b83850b020bd40eb8913056a171c88a8f7683af0ecc47c883d03a6073400f81cf03a2004439782650746230c42583b511e20dcc43780a30116383c70c8e2b1bfa0894111827904ee07640eb81f2876b09d41da43d187260ecc47c81d3039a0c34478889704ea230c0ea86e487270ecc47c83d1072623c21e8c30d067e0ecc47c81d3039a0f4447882c512360d4c43792cb25e10e160e981cd0ca60e1419f83d51d120b1447843d587aa0c3447843d5870a0f461d988f907270d244614385870a23c448d865d122e0f441c988c287a30e14478891b0cba245c1d988f903a6073c07488f5078b09d44618897076b074c0e682ed03aa3a021c9c89703aa0ecc47c81d3039a0c2447a82750dc90e161c2886f0ca6074c0e68373061a0b121c2c91b076a0ecc47c813f120e14fc3a587550eae1d643f2882f146a244c132884b070a242c27a8392870b06bc29f81cf02ca23d409f8385021a4364487875f015e02cc481902f11fe1c6c29b43b5922e196c48343b383a607441d9836d066a063c19b86fd061a0e8a1d9c1d303a218b40118011020d057e0aa815e876323e4437891b03620d143679158875f14fc48343ab8c3a09721d3c313061a19ca1d2c005038204045be91c3013203821c9c687173e09941899085070700dc954434b86024b1218ec1b30a723fe218dc7070dfe0db461d833885ff0f143e387db08ca1be48eb42cb850e0cf210ecc4100c20872163c339066a17cc69542138426086473442bd8d5a1acc38a42b3891a120c4ee42398d0a17020e5c03b00d5068675681cb03420fe41f38dd683c7001436a86d90ba1072e0d08dc907da372a0d0c3f5080e10047cf418d898212d47df418b897e12f42588fc282bf074c0e886db0679042e29c86e88197031c18980bd04cd009600281a10182031406a813a800b15c42bf8d350009006e0db848d22c9004e1fb8f50800b078c065815f0396006c0128013000a08e41d8883702160af41d783b305fe2e0c4c1851d25de0632002c18b0b0e006c2bc8205000a0af41d7801307620994428806b109a216415981f10d7a36646cf83e91b2d078e0658579021600142b883af076221842ea81e303160c4c7ae41e387620ecc0f182fe8197072c009801b019608e6035818d857a21640858005075e0ec469b86bd0319057e0e5801b004a004c45d88a10472211c03582c708ee057a163c00505fe062c18982b28473098c44c83b1106e22b43088005057a0ed416187c91165072e0128005057a0ec41da82c3047222ec45088b3039620dc13188ad113218443e441cb8396211a11cc01b004a15e41028239058e0c6c16542ff82160af407642cb82160af403182cb10ba07c442685871706147460842c780c6214211cc2bd000a0ed4161802507620b1c41b826304ca062c18d82ff128624fc47b872904710c6e15e80610266216217fc01b0af2081413183b1106e042c165820b03e2243448283c521e23a32163c061003600942bc82050ae20ebc1d885d5058e082c8788d868597042c1d783b11dae0fac76a42c79de233341fb8eea81db1ca407642b382160ebc1d8818d9b6206346d942ab9b660fa46dd424d87d6100c7b142398372126a0c6c3e51b69009600282bd0036004c0b282ab0472009442c896900d50096002816521de11bc18590c50226) (ReplayFast.packedGroup 6 0x3a2213c2650286049c188837708ba1c2c06c8a9e83b306f40e6857b01b20764108847107de13d48fc8e8c83b3075c0e681cf03a2398472f8427044203a40ec9197025242aa074c0e9129d0b9e01180b5023e075c0e981cd0ae6073c2bd85d704ca0b9c86880db01b2087409483e30926172c4bd894903e20bc4730449383ae07340e781d103ce39f47358a9f044207c449a43e3839e07441f18217092508760e681cf01b6074423892a307da0fe4202821d0927082470a823d1d9908760e685730af63ac47559193043a479a238c1cd07c63a542028e9087c7073c0e883e3047a3b1c1068f0a87c7383c1068e3085cf04bc011427f8c6218dc125c19d04fd07ce0e981cf062a092c22e402384ca07cc0e681cf1ef6008c1128d7d05ce1c1c081845c85cf074c0e782e702060c52011d0910286161401181cd039e08946be831106ee057c256857b00320b0c1f1846f8ae60044234d0391a6d0d360d9834c88cb06cc43f41f78e3a07da0c6c4bf0319118e05e87b488c306e43ee445f8b1e482a128c0b304a10b461688da888bb41840a142cb829a0b2a214c5bb09ad024e062809281e300bc07843b382224afa0bdc45702f50ec60778c3e86d3001412381d721e50c7e1a9831e869b1c6c3dd433789d2126a190c71b23590b568458d6885a3085476e42b5836245d213dc72324a1092e38382e6844b16047f4421d888e0b3a0f9c0a106f1047e13281cd0b02073c7f483b10c5e03640a1811f06ee41848ec81490e16114a08fc2b7028502d60a1833f016a23b413288d3076641ea05ac1bd02860cfc0f988ed016a45dc10e40b583ae074c0e7811f119607c413787ab0f461e843c080b511b602f4167840f08fe235c88c879511ca04f4291913483e707cc0a1833f03ae238446581f1021a1a0410e917705e20b543d341f383e6087613288d283e7050c19f91770f561fd40f981b911da48bc46e41f383a6073c08f88e10b0a15cc2c0857b09d611720e4c0bd207d03a60e981cf05d20bc4074893480371c9400d417fa5c2075a0a1c1d7048e07cc133817f0286072422f821d03e6075c125827b044208941c9427b8a7221da125c53910f1089622f817f028609ec1bc81c9044a08740eb91770f461e043cb8bd72232254c8af887c82ff050c28e822508be08740f981d7039a16040e8817f04421b3c738837908521f84050813d1c360c847f482b50f2e229c3d1839882ff072422f81430a62255a0a1c379043a0b440f981c902fe253c0a1822508be07342c0824b1d3e08f47f48e3b1f3211547c783fb1f010b460f981c902fe253c0a1822508be074478a83790497150c4ae81b918c905fe112821d03ae16040e882211e2a0de42288f0f1e223fa41fd8f1682870724112845f043a07cc0eb814310f221dc11086cf0e3a1d140bf91588287050c0e4822508be08740f981d70496253c110813f22be1e743cd87970eb21e1441392d1146a215c4bb833705a1092e10e81d708be42ec3d187810f4a1dec3cb915f049620543d58759044a320c1a68225043a073474f823d02c50d360e48225039a16040e7837908a2255c7f48bab09823b844514337817a40bc1bc424b82860724112821d03ae15cc2c08bd712a609142fe8379223210520a1c1f3043a117c11281c90496075c43c888510ee1b341108ecb02861e0c3ce879b0f2e22243d087850f4614145eb8461081e0b3c43e424b8392089422f821d03e6075c125897312ba1c74110919e84970724112845f043a07cc0eb86cd0282092c4a7822122be1e743cd87970eb21e843c2882725a2141451a8857081e25dc16782d197ae25aa125c225069a117a0e4c22508be074c0e8815f066a0da40a4824b039225141e8887284f714e413d41c98496117c38e81d303a20cd419b86cb0292057c11282d122b21ba40d8883110d21eb417881c885a31c748bb87a5102a042c13dc5231109092e0f98369127209ec0e981d1066a0524942808903e621e422f815f12e614b41b48939027a0cdc365822503ae0e240e784571e663c5477282d104961c6c59d427b844a08740f981d7039a16040e78fe9114e07c413d8e62844b117c10e81f303a607441ae8367044a002443c445f843a07cc0e981d112fe117c1a1835b12ca0024447445f843a075c0e6858103a222fc22f81f112960da44b282211ce208347f48f1688bf22fc22f8865043a07342c081cf03a2398c764823d1c22036c7f48d9488bf075c0f9913886830d0422f44618e3a4a0c85d884088bf0bac554445d82ca494a214c1f3082f075c1238266843b117420b81f303ae091c0e981cf11a623b4449886b119e1c741a391770f4e1e8c3b987810852099c0de845f04de3b3c05a88db106e02f47718461023e232c178827508fe3b4c46288d70f2a0c44050821d0b9623a2230c0190af60f8222fc78103ae074c00c81cf0af607c4465811f08be2f5c46d83e1106d117e0e981cf03ae07c4465824b239a19ec08982e688bb105c0f98159212623b446988cf217604fc29c87ab0eb21d2a214c1d7048e09a220bc8ed03a6074419a814910d607cc20b835f11a5105e0e981d1066a05240af81f311a6239443583d18a5a0d360d88c6483e715cc2c081f306990da60e981cf03a20cdc19a8707244d06460c883a2869b075c123826b0e5e0d3420b8892869b1cbc1a6836907a2))))) (q (q (q (ReplayFast.packedGroup 6 0x169409981ef041a309c0e68aa1052e308a0c0c2850a62147c5c684e5171a15442a68bd90b8618d429d8bef0c1218a488688070306060417f428581a20cfc14285230732201c40987970f5a45dc19f81a50e222e547f48bbb0afa0dbc1ce804917660b8c8358ba887330a1431a85230b8615445ea8be90e4a11e484d42858a9a15445e8854f17ba170c0688285034a1c445f3871b1fd218d42be853717c61824313880710261eb41cc8bb706de0e745d78049239a0b8c3408ba4869700a427d84370052149c2238c32850b0a1428f85310a9a2d4a142c54d050903462a680d1033e0a165a485231685067e298851f16a503460cf851d032e05f421b8555171a33ac04487e10a9a154414285310a3e13945ec853d036e02cc1a583a701a215721d3c7210e522fc49658bbc86971c0c0cb854d17320d545de83a30fa204cc1d3852c850b065c2aa8ceb1a061c2c38182850a46040c5ca835506922eec5d983a317a642dc099806f0a5213cc5f540d18fe6181406842858e161c0c0cf854d17ce0d8c1ae835117222edc5d7834b258a0a1433c83388aab14740cf84370fc215442aa851f0a462f5423d89fe8aab15342a8853d08f62e3a29eca0113f114ee2a685510a6e14c45f7847917b114de2a6855118e62f4227dc4fb187114be6508c6a8a5b33c463582a71ac914a669784fb1a99149e0148ca2886f10dc2a685219aaa14c428f8bcc8a0b14142998bc68a0b295c28f8a54886f33442828433086e34146688505087610cc66e8c348a0b1414680843d1a511416694844119ba30ca20dc00b083512be31d863d1a1212bc65c444989e243321eac30b0d12059436385b5228e080c814882a816b32fc05a431b8a5e3b24708823d1cc50c06340923883230c0418d926305c61bf40c843cd8c6e4b921b9c5f70bf2047a164c66d0cd6047a0e6c67502ca40aa0aac1550db631b419c808520ca1b5a00cc10b003105fe045918c8033006444d81d7048e050c0e6801911360f1444f88bf112621140a181d703a6007c0e781d10022056404580a302fe0db418688a30442385c70682c91c310736434837304cd05fe0ac8143114e0dec1e6815f116900660bf81cd02160a4c22482e90a0a0f5417788bd0c6a00642b9857b00223a9481c92b5082f0f8469b41cd839a042c0bf85050526050c0eb841708931cbc2934417882e0e74016889308921482293c6fd08b9073600f80110146042c28281d7048e050c0e981cd108a224c434826701160e746fe8e33053e38aa1eac1d3039e0f52290c1d3039a074477e8e6f053e3c32282c2930b0a2992281c75725a113fe085889289fb166433b44db94ca1afc20984d98b2e17f226bc05b1add131e296918e897f055436d91c509560ce204ec0c5004d026604c809d021d12f63b1846b2045129608588a6893b15ec2da85b300be009a24dc07724c9125638787010d810e9607e83a4892716dc7b24005800a17d221fc005087d035600280d488e30014369414f800a053a213c00522f5105600292ce882700142e843e3800a19421e8c0051f150b4e00282d28797001493343af800a186a1c9c0050fd50e2600285b086eb00148e04145800a0512173c005238508960028b7c843b001483741d9800a44b209fc00521a5045e0028116821f00140874119800a0462013c005004d047e0028588821703a408f810b11d1047e0748225109207640a181d7048e099c1b9801f0022028c1ce811f043a073c17a8e0f1db2033495a8d92821703a4112884903b2050c0eb824704ce0dcc43581af06da233c09f88ed0d9e02c41ce83a1023e087419f8389056a2384086873f0eba209c3c287af0de6042a15ac68709ea0b043614225844603a40ec822503ae091c15a8268844b050c19f837102be0db443588ed11ca0f44469411f81d2074c0e788cb023e089215ac143004609941bd421d843a0ad208fc0e9023d0ade33185310dcd0ad60eb81f101d2074c0e788cb044b434407488c502860cfc0eb824705d20e74185826904ce234c47480230e460dd4435839702be1eac4728759056a237210ec0e903ae07c408fc3c5119503a60a180e9056e0762074c2e703ae091c0e681cf0af603a40f8811f1cc20bd417882251afa39ac1d7822304d225ec10e83ef09ea47e4732411f85ce07340e7811f01b608946be411f844a0f8a074c1d3039e43440ec81cd03a2047c1c98e6f044a03a21c9c143067e075c110893512960dc40af836d10e625141e88938823f074c0e790d103b2050c0eb8393044208f449a894b06e2057c1b6811e8727073c0e883931d8e085c1128ecc872707441068209044a3c2a173c1d903ae091c0a181cd003e0744008826706da0e74081841301460b9c0f8884f126a21cc110808b1bf6082470c42e7803e00440ec81d7048e099c08180a302860e741b681cd039e074411283e31cbe37e4110841483b3075c123814303b20e74134826700460dfa0ecc1d7048e07641358635002200640e781cd00d635f20ecc1430726008c971411f927221cc1e6894481d307340e781d11cbe084473e40b584de31c41088c508047008c06d82e704ca008c05a811f01d207540ec863507c507660de8143024e0c441bb8929071a052464540e985ce008c05a811f0c6a09940e990c503ae07340e8842703b2036474a8e7d092608840cc81290796) (q (ReplayFast.packedGroup 6 0xd9c52745b793760d9c4f745b5a3120d6c1ae8a188b6306ec3ca4135826a049c1e041379d3610246c14129825204dc06840a78782029a2d2cc450d8a167c20a458b81de009a2c4c0dd01ae0342265c4e5103220e42654587809a48ca2c2d1e315f62bfc17982428b07276c4ec82f313c91606041807f053915fe14a828c8af3143c125451988e214622b8c38d03c6060224bcb07143a2bfc24b8a6e8a2b108c28a45699c260824716456782a2053401345618d861a0c146455f8912273a2acc08308550fce1f992488aaf1a5c32684f10a6240722aaca9d236a2a4a2a9c48901d915461a1927a8a9f040407e854d85ce038229ec38f0226034229dc721036e018c36f453781fe04141b4452f838202ec068419185020db40c8452d8cb614fc641452986d2097202ac05900aa0342293c2ff0a0b059c06844d781020342264c689246d12d636783530fcd12c62cf8a650006190432183cd0bf9072638785bb03920f7a257caab1526090c1798a96805300a426b44938052124a1e6c02907990af601482bc894700a496a40bf805202fa23cc0290bc1077601481dc88b700a454f443f805210fa229c0292089111e014877e888b00a4545443780522f2a1fac0290d150fae0148c90878300a493743bb805219221dcc02925a50ea601492ba840f00a410343a7805244121a5c02924990bfe0149058853b00a4229429b805232aa14cc0291ad90a56014916e843b00a48cb41e78052087207ac02901e9076601481d8835700a441d41a9805220a20d2c0291761065e014906881d700a4075418180521c52068c02903550336235910080db00a426b83de808f46742824029832e154402380d1005230dc066806d07ca0fe468f40d183020334036804701a215444fe8c3707ca30c2066c0cd032f04c402340cd9a7e033414e81e707fe01b2066c3e700db011c068806d1002011c0668d0b094633f4068806d0352065c2a88d05034a340422d82950532115c1f789f503ce0eec09c859718b633242ea85b5191208242438ad685330344658806c852b011c2518cfd1a0a18d41f781e6834b03446ab806c819b138c06681a51a09077e2748bde834b15440238c3707da33f20c0c0d1182a01b2066c29503cd011e023854f019a0f0427b85910d6a325c60240cd85360ba40d2819702760a6c17487030e22033414c83b922a62e0436040cd808e154c0ef83a71811011e1e080cd05360fd410a802b05d2011c381854f0e2213dc34b86c103be340c5c081810b2607843b5880505fe199c21b83eb1a750bfe257863b07d63472066c2ff06960344036854d019a1ad41d443f58e8e2fd41fa81e703be2e0423c8c5c87530ea433943f58e8e2fd42e180d100da00a460e913107e910de1d38cfc85370f04099829a87eb100c62d43c185fe0d2e1e081e7069634fa1e0c1df0a4e347a17fc2ff0782079c2028c0a8783077c2588c0885ff102c1fa840703ce0a760ef8d1a85372ff414d81df1702332c1f58cc88537034403681e70052309c898840319910a662a78551190a15ac5e0429587fe111a023c295008e0336068806d182a27f2023c04705320a72023c29d01a201b402380cd1aca04bc60c840121fa345a066c1330539011e14e8047183e0a7409782ff096a011c14d80d100da06a42a7819718020f0467281df2262339c6158ceb01c2132406689f68783011c2008c0085370a6c65a80ef052603440368029204230aa023c2ff0e8e0a9c0238c5b086e0a742008d24808f0a9c14e804701a201b48988c1d025e14bc01484b508890bfe3a38d0318ce35641538cec853b011c14e8ce1052a3314153874718a50b5e00e8236853b011c14d8cb305262f9214dc04705260b5c14e829b0a520f0417f45298e8e31da1e0c6b701a201b40f38747005204cc60e8c6b07820ffc62d42d784e60a5416b444597ea3074068806d0352065c2a891ff088a077c63180e118c2317406689f2886f011c29742d785ae10dc3a38c5685af011c66282d7026633c4068806d03ce00a461583c107fe339216bc047198a0a6614986b68303306468b83eb1a4d011e3a3829301a201b429d8047030203bc2948c770546315c0bc82990262041c02282d68533011c068806d0a5231dc1518c5702f2060407782e905260a62294c0470a6d0a660d281970a590a560688c1b00d9060614c85291981011e29d804703020ba438881a5052a0b8c32382930e061c4433984fd0d8d14ee068806d05d21c440d281ef05ca0a5429b8c770546306c62b453781a201b415282a1183633e2296c107006e04ea14ac2e901a201b48158c1b19a6313c14a8c568a530a94627429985320a5c63b45278962303c1f88d3e886f10dc67c829b198113ee2da85d489630fd41f68c0a85af0b5c5fa847987d6316a1d3c3a71a0a0fac605434b88120fbc1a58c0e888f32a42a785511a1633f42058c95180910de14f82a719690e9e1f283f118090e662e285c9142d0d2e2518d1e838b07142ca915124310bfe2d38c52839b0bf45d340d181a2073428f854d050b14cc2988a68839b44dc068854d0a7229820c1c60908f21c9488d80ad0b15060635a90d481a3040c06887471a0605d40c080290306149c1a585a10a9a15445e881a9032e0efc61a80e108f627e20c1cd03005230e460e81e70a9a147c25884b9096e30f46238c2f008e) (ReplayFast.packedGroup 6 0x8c3a988a7116213a493d4279867e0dfc1bb845d0046057c36588bf114e22d40dc8278824f09fc2fc85f7013e1cac31a81270866186c21e81a70142310408182b8887b027c31a827f0bee049c09885a4857310f41bb41278bf217dc20a81c10e56098c188830b06fe0ddc050838d02921a2c0938bf31ef618c415c8299032e1afc2e0846f89ea0f72093c311082a070409c812709b61afc36c90a6888314949158be6878b1dcc1e283e51c9608f478e443da14e2992219c2630bf217dc0e891e50d4610541e643798962186a15cc2b9096109fe04f81c108664814395863504c6461406d8379087a337413f83ed1a6d10f60f590ab0d410de604f837908660c448ec837f02da02642c4427f8b3e1ab4375827f0d410fb63608ea50e260fb41f04433a2820704902863500da18d404f8c17240a0de4034871502620fce03481c10e5603641f986c50b4a1b1c97385eb0e260b4c06843f38622049c8ec80d087af453456343c59e4608f472b432d888210cc21e8e3e83e7390411e8f18813f09941eb85f90bee027c1f980a106fe03a41e2863c81d30dfc1bd80e3850219aa04fc3d70bf217dc0f9833f07e6022422780a10136027c22b82cf06f60e3489480e908de066c196827f029a098c318863701c6195c01383a900be16f4100446f81420dec1c6858881d3043c071c0e901c50fce8b6863503e60f5c1f987070382038405b8637211e18c4237857b0e7a0dec833874a88df0704036d08f188242240368d3687e7070407080b90c6e423c844864908de0fca1ebc26506f207cc1f9849b03e60de41eb83f302260e3c2c443f38382038405b80b9074a0f2c1bf43d78cde0f5c96c82ce87af19bc1eb870d0a4605b41f94523a40a070403681f30c6a337469b43d78cde0f5c66e81f30c6a1dec0b6827f24c2148a3bdc66f0ef64794350477b8cde305c9028589022a1a541e6466fa40a07040f990891882423c03691410cdd1cf60e0854e8cdf07cc31a8d368cb33c8411e8eb687db002c1f680288a47072469b44a589c640dc57143d187a23dea08dc38f0016046c1f682df05321962223c37f06f60b8c39e4421877219ba1f9c32d06f50fb68fe8c40870b126c62041f384ca037c06c8069070a044c29e8715039e074c1e281f321a10e1606c8265067e0e141f684a501d2227c45f88bd0e3a0bcc1cb87ab0fea13cc90e90c91156148c81788b487db01a459882650ef61dfc1c2826500d21c5403380d901be18d40688129021e0f241ee809487931084167409587e60f2404a8fa107de3f1a1e4d29d07da0f221c2c3790c6e18c413284470bd24814301856f0efe47e434a88371986419c1c2837a8eff0994034871501b2037c3ca877b871a47643aec10306f5111e131806700d2036406d80df0c6e18c4132844705a61c543ae80d1004e03fc8ec477787f20ffc6a24447a3ca17ac3518181240a180c2b784468ee73c6c11e8e468bc73c242f18e908ec30fe482a475f84123bea3aec087084e05441bd475b867a0df23acc7150a791d5638a81288ea7008c23988aa8e97151c1b54249955609223a2c03d05fd037606e80d70b121e5477947438cb62b123a0ca1714160bcc50746a182ea1a841bf473fa5121cfc20483fd1eb11cfe6d883fb1b751cf6140833c8e733104070806d0aea43aa399c23501021e5238bcb5b0d811a8615686a08e2b019c0a287118ace0dea385d2b3228d1c0e2b690388df708d404081288df300f41f1434f81d6009a1a1c34f0686291c1a88a528deb17cc0c046f398864a4a287d27b1599138675f821b1b1512be10081ff0ad631e20ccc19909c2143c2564249895e090c17e82488dbf2ad456682f315d9111e36f8233088e15f408a869486870d0c1ae8a4c869f0d6c1b3834f17591bb6173821c86c30d541b0836314a51bae2f386028dd30f045f046e78c7a448a372c17908b11b8e040823681c722f443488bf116a1c840d980e28cb319641bf43cb820a0f2a36fc3290f2a1a5224dc03d09351966140837a832f0e340c081970cb1189e31384468db3460431591e5016e0342369cf530d363eea35fc4150d7d10c62188e508da3167c35ec4790bf91a8e2f986a28d6f03cc2bf46b58db64842355c4790db90b5616a922d24623ac2351c32b04651a8619e837a8d23108481f44c98e5a1322346c02907c11a2e02a81fe8cf326141ef46758c7a0602171c707064e0b8a338c3e11d4519b630c824703ae0e443958415030119ae18191228ccf0694102465f8bce196636a811e8caf2a34347811e8cab14c45c94651877603d4860464989260f7a31ec6910d1a047a31dc24703ae0e441168329021e0342148c2370afa0a422f8c5f1030118be2f5811e8c5b0a5433c462b8652020456d462786520342064c07d019117d62fa86271f3a1a747ca46278d361a7c7cb43e9838e2ffc2018cf2875b0eb47108f9107d23e1230ec1191de5183e3078dc70c3a370a307c60f1f120fc47c8460f8c1e18761f784091b81186e20a86c08c23049409680d08c1f0fdc7c2460da07e408c69b45f59e9e3d3434c8f4a858f01e41638230814701dc05145d18b46359a2dbc5d10b6d17860f7826f052a0b7423c811e822f0814213811701a1177e38386fd0d81175e91085d71b0a102475545d787f60ff46c645c38b860d741ad8a668ba30d742ef45c39776))) (q (q (ReplayFast.packedGroup 6 0x46c7458e6304223a8208dc127042e0824773403b8c6a04bc0008263007604bc0008d9501372c746df406d892e090a032c0f5095900ee3b1860e800300ec002806d150613cc132800114de13fc04d8a710226019408d409b800a099453a82f90e460e5c3d3881d03da198453d406d800a00ec1328a7500da45dc3d28815013618d402c40b589de29ea04dc4e30135016627f86c5188a194c320868506e62a1453b8535190500ee31a800100da001427f8265007643e405a8d7d00b2044c08dc37f06ee0e9405c845a8077046c000806d00ca098c8e78265000a16143e180b500d2019c06c81c109fe0ddc01d80410f2a2d34952405984ca098c0ff805906fe0ddc0a48298823718d4395800100da098c87c80b50382046c6be81370d124314360864713d601540e3411b800a13fc08d806901b2036c00284ff04ca305c38a920502520fca09bd0f9000a13fc1318136838f07a410141379afa02d4100920502371cac2fb85f906f1027e9478b2d05e22c4a020c38d013d000631a806d000a09941318001023604dc27f804107a234dc3b182ad05bd046e002800100da09941319141008234dc3b1920f02360f8408185bb01d1010627f8040829b1d8c3cf4137820a2cc206ece911ede08646dc4065800a13fc132804181be03640348758800301b400284ff04ca098c0008065163a382c0e0810306f6041407f838d20720b9c308856b01c204f410080411afa0b3c53d8a07179e29e2032c14d00da0014132826300ca037415f8d7d0ec634da06eca75150629c4179873e81374a2c53d853115090196000814d00da099400282c9038e33dc05a8e9d19b60fec667403b884e1c42000c14d00da001427f8065026e026c58e800509fe099413180df01b2473c01d83b30e2a03745a68001069e0f2464a82b925463a7215ccf611ece0fbc7b7413780ca2c740a6806d04ca098c00283bd095e35f453a8a8314ee29c423f849880cb0534036800509fe019404d80d901be001427f8265076601a438a80dd169a00041a783c9026d03763ca82c119ee0ae2032c06d00ca185c06e81c1076640dc93a809481bb185c30a919301290196036800509fe01941d990bd03d6068c7bd83cb012a4b7c06e406585aa053403242d581b20534036800509fe099467b82b900d21c5414e42b9816a2fdc541414d8c6a053204dc3b3217a3dec04d83ca829b01b400284ff0e5605342fb85f90582186a0a6c2c100da1cac90282b905aa07041f6814c85ab1cac36087130593001427f826501b201a43aa42b98e56001427f86c50d8e169434286870bee17a43e982cf07b6025213cc6130c2a0b2424a420da38a12ac35a41c983de08040d2c26f034906f62798b4680db01b4625414da28234da043c0ed16162cb453a876915e901b600284ff025e0704674854e8047124c34640058e8e0012008cfb7086a3912002c01104c618d4011800508aa461406d8384800b008c2fc863504c600441328005010e31040368d3708a21f841068d3708a2136a036c0871882001401185f90c6a098c00882650ec6053422887e10b6a0834036414d84c61d8c0439089000a18d40088265070a07ec39c81bd04f216d2043c0230bf20efc01180df01b217dc31a8263010e07ec8f286fb0e6604de64a8094810f001431a8dff010e0b5412083c504760fec70f408781b2037c00280230bee18dc318863504c6004413280530ec604dc2da821d0896118c0e4808703021ddc0988000826f38a470e83fb1cfa08fc7044005804617e431a8263002200140a68137041b412c8c04137a53604dc285840904ed053601180050bf20efa002c0110c6a00146df41279da608347a64005802218d400283ac813f159c094400584c61d8c02980df004618d40088265029a116404282b925360c6c04f821d000a126c10682111d360fe422040058022008c22c80d9024e050c2118004843b050c0be8037084d053600880230bee037c06c863108c6014c09386370c92464c0a1821d00d2053210ec7951929021e8c985770286150c36e8149043a021c01b861c8a1735d411e8da088830a1494c844118e9136e1a185c318da0a1426d8e07047e39ea26dc24104763892142c51f0509126e24d91af1425126e28f853115cd0ae671a8e99047a3c3a0a6c5770572142c013814d214110f61b08a3906ba28fa093d1e5024d10ce9368d3680db36546b8923d047e310a011d14104c6008c31a801100da46141c2cdbf070a175a036c1c1240a008c31a806c870b08ec6d142798bae09043794145870a184204fcf151c7608f474f4023a40a027c167919304c6451c008826501b6008c0a283bd01b218d413c85eb0df6025204fc01104ca036c011814500d2019c06c81430bd2027c14e42b982a6054436e427f9c7209fc711823b1c0909fe11f82411cf109e616a83ad1c3a16d20afc59f084105161c691e50686049e62a8c29047a329204fc14f0ab1008e01180d901be18dc31886350022050c60b81032146051429e812f02620a7496091911d120e3435b821c8047036406d80df0c6e18d4008801f828605140be812f0262048479a86c68023099404f8635067e09fc09381cf04f20c440088d7d117e229c0dc810306f621a40af853918ca22d2008c27906221cac15a801f0af6004419f91f9106e008c1bd815f257a151c06d8dbc8047) (ReplayFast.packedGroup 6 0x36046dd8b1d07fe36c21d6c31b09b103de07b833a87571cbc59943a79d223d2c1538f70872f0ebc2334391891a2752134c39104cf09a41334357895a14242868458860715f4181420b872e0f820b9c6310c6e1082008c011041605cc1ab43a58aea431c1d5439980021802134c00104d10e5e850849283bf304c23541738886380a0b6c17302da0342079c0f303bd0cb638987050d810b3e167832c81eb15e407a438f86be49ea1bcc62307710dce2f685f086c3298c24689bc86b32b7424689d086af390421d8fa886a70d2c333434d86ce0d6c5c24345871e1a2423c42cf8b960b3c5df432d859e2b2218ec38f0ce9011e217854b2252011a18dc5750ada1752159c2b316690c5625b9012860715bc2fe42e785aa281a16fc39914d6172c50a42d5950a021c53942cf8b92171456542c98a7e1312010c4e700410ad618882b4856f1c6c15b40258326009204dc36101350afe244853a8447088c00c42b988ea13b2154c1b31065054e0a9851485331c84224427b84f60dca143c47d2235016e02d842884f7000400c41a583de0692132c00104cd098e2358762849f04fc2e04047808e082a0e6c1cd17420bd45dc4229801e0e9a109cae108ca284a105c0111fe6395421c8fb680230cb400842018aea005410141f1a186146a0f6cadf155e2b120efc0f701a1056e0a182e682a300740a8815a83bb1cac36041db94a20bd4520418595322b545568ab9030a2b4a0e3c1c7156e0d7c1a28abe838f28645068a0e82c7461c0b141bd9f2a37141fb8f86833f46640cf411989de13cc0ef405f8232134402f40f581ea07720cfc7b70a6214cc52c4011802210d4218414d9bce3edc201900a826f0d64542411b8cae060206fcb0704162bfa05ad1a31045026e04d811a810f0d4c1a640418452070402a852f040500ee17d81611659007e02a8202800b052c05a4001800a099400f8a7500022a141ac835f14de040c503401f800a098c13280010076007c0208aff038213fc59791a306ca0e345118149010e0704089853d0532067a043cb2d15fe2cbc32e82fb15ea2c2c18a868b03e219cc76f4041800a00ec1328b2f04ca001401d801f01be000413181370082021c1818103144613dc1a9923f162d021e59685cb0e42027c0a68087104211cc23f87f516462c8418e8bf31445010627f80d900ce01a4081804123e2288a09bc265000a00ec00f8b2d0e42037c1318103144606cc41987f1103a172c09b8b27029a0c0c0ed414d965a027c8e58b0a826f2cb42e591c70cb62c9200fc00504ca00ec06f813715fe1cac000833f09fe098c8d18b25003e18cc0f1857106961a1c0a68b26803f0994002803b09fe000419f80df026e2bfc597836514462c948d18149071a0704131801f09ea2c9c0a681650a7a01540cfc0b70449053657f8af5161605542068b290f261f8c0fa401f80020cfc002803b04ca037c09b8aff165e0d94511872b003e468c0a4838d04c62bd40e083d516161a2c0f882ed017a1f4476d4137800a0994597800504ca13fc0008103144606cc188872b04c62bd438d8353162e0e340a686330b9e078c2b884530d0e0ecc09b414d800a0994000833f0206288c1a98b170e3606cc592826315ea053427a8b27066e32345918b2903f631b20a6c00504ca040c51181b306221cac1318af507661b1c3438685026f2c9c1f08337026d037e13280050076037a08dca2306ca2cba06fc4ef164901b627781bc807700ec0008265000a037c08d819f013605340dc806d05fa093c5c187a7103a172c13d86a50d4e1b8433d8a33162a19ac1a281c6833f00ec000826504c60014081819f02c30bdc17e8242823700ec0008005023613cc0a6ca3106be2d6208dc001000a07b201dc6350e56000400284ff04ca098c100811b013600ec27a814d05e20584583820b86be28720b0c16114662c541a290c5038f0a0458f416186be0d1c5108161143d05360dc814c807700ec17482f10d8e1a24911403b83721ca40cf8b8320e20c443d586c70fea1a1c01d411b800a000439584e309d2046c34386c70622071a100c1c103da040c0cf82f705e22c1c57d8347218a044c57e828702021bb20cfc33f04022d245838b831672468c28e8b7b033d08061ac82a9160107b608181c6803f070406d80d9003d071e0e3835909de2d220e3c4ef16010536394907117061eac3fa803a826f20dc591411b94560d7c5a740df8e461c745ac40bd9cfe084c77c820b1d7d02d60ce824b02921aaa04dc35906ae28ca01dc51d067e469c25f8b19219a48bc51940018076001405a8001000a099401d8a7522ee1ca493d87ab08fe11cc3fa8a7714f202f45f9902f140e321c53f40599b8a3e542048f8c800318d4002803b025e03641328a75000213fc02c8a8309e61c8c04d82f905e629bc5388103071e044c5038393036229fc5d187ab0fea18fa04dc1311e95016609780d901b6037c0028265007629d4000872b003e281c8bb87a5102a016427190e714f500ee31a809b0c6a01a409b803b000200141328263038e027c089814d075a2c74385811a838f00ec00082631e923d341fd8f47163a046c8a3856b077d04de31a81370137000401d809b024d04de395803b0002098c67b811b0ec6451c34287170759049e09381371d4208546e34137842e086c6c141279e9a3a2c10c8dae8237)) (q (ReplayFast.packedGroup 6 0x14dc12e420f841e0bec12182f515f507ee09281eb8782203a009c013049a0aaa0afc38b096104de0af8a6f026e29d20dec1bd090a275a0dec4850329031681f8397018a0f820dcd2fb0a8906a61ea8a110116273208ec11d035106b61f28de08213461408492cc8353031493b41a794961bd458240139eb2004c6d841a395aa28440438ab8832b27144e589b5044215220b0d0751af9016e1cf82610c6207ec875816100b6189a0afc15f159a0d545534091938629e450391551509023e047809124f626ea0b9cbd318da10920afc36306ba2a5a084c22f063a18f419882e0820b49ec53a409f813e3a7206ec5c916a9024e59b8a7705ea2c3202cd02305c90106134815e804307ac06e8c8100b2008436286530126050c0208a750e5206e45428109140e04141af8539079e493c18f8a7f20564bec5394105940e29d40dc8729028642ac54281a30a720c7c2d28a730bd60cea049d0ab0d8a0b0422e81048083024c0008c8100421b142cf84a100b206540f58c931ace0104206409399020084362801901260b0408240938032320401080930213040c082c6c514ca000c2d283028127006464080210d8a169c02c809304e216942fb85eb015209fa049cc810042016406e801904e2169462285f70bd21a1c05491410a960044157402180b2320406e809314ea2a0c0108001217a2a04089811514e229f417984eb0b8a3dba010c0dd0126270c08280dd01262a0c02c8a75032a049c0f585b1020629f453d802114dd041604980dd1506016453a8a0714f60a643fc87ad21762a12049c0591902065406e809300020ecc85e830319261cc408981150d2a2b8c35e83e10b423a8a049c059032a049c06e81eb003205cc66f8093205206ec2d88101020605d412483e315c60ddc133822d0bc5024e0b98059190203740f5837f0212069c1bd810501fe0ab4138826701262b8c0d4811321a2064422341a999020164318826706fe041409381a904ba40c4598809483530164640826706fe04141bd833f024e037431d8e73035a1d0436f853917561d0c7414093832a07ac04987070db61b5485240938c6e18c400c83cd067a2a34347822d04f6009c04989f11036401a0b9c0591902065409380dd03d605cc81485b10202040c1248ae3217e19cc1d38243154e15544e341738b6a04242fa859f02e60ac20b1c3c91e5504262da8a1713aa2b2c576808b0a72058c8bb40599902065406e80ab00b206a45418a7b0212281c0818179150a19cc2ab4109867e0a643f788150a5a2a1202ccc81032a0164081810909621b12084c1bd0002006408441bd80b203748428ae30202070c09d81111902324c59886708213016406e908515c602ac1b781750202070c09d8c8104c2456c16992db08450166055906d190207ac02c800102121b14855902b058212a43ad41098002042202cc0ab1902065402c81a98d8a0b04258405980b2042664981c3027604448428c8101ba12941f08dda80b3070c0938195210a320406e805905fe2b8c022842280b341b40e1813b022209840ff80ab19be421464080dd15c601640548455084502ae0938195038603ac8368c8101ba07ac03782d107461bf418180ab0202040c15890bf051a3a2419c824314de2a9c54a83510be902ae16881c306060e8c37e806f028604ec0888109024e0654075908520da03740f581bd1506281c5388a7d150a06cc33f84eb0a7202ac17387f106760a6c3ef81a904d6133c84891ee837b070c09d811120da0b44649830300de049c0ca80eb210a320406e84a507c20ef487c849f051a3a245538a0906ce06f21dec0dd190212940828b311d450d0653a8a7114de0d045394343858219ca0d4c127035201e40e086f885a3070c39783a2813305d40a18098855f2b442728ace85370744116833907960a320d1ca751502270c503912f150906560ca81a3027506a60e8803d00f2292c08781a8841f2a0c53882ef14dd05861d086a30301049e0c9907281bb058413481eb041e099c64086c52156169c6be82530536069c19d80dd05a209c206ec1270686037214dd0290376040c09d81e924250376622868701ba13bc2748b40841f058413481eb038641b43968c810d8a42ac2d3829b1af905863a3916d23ea03740b08267041e094c0f582af022640a4223838500d90b466498040855f47d40b0820f20620252107d1f5041e35f416890f9055e43441de84ef039905868fa81c320da04ec08883db02c2324c9094161a10a47d408c820e8077058401d8afe85f70bec1768b1287b71cbc13083a303fe337c6be42e5a41e0f6c77985bb05c90f56048808f1369083e93e820f07aa3672119c6210465108e93984231be20fec6e7442388120ff47e3420f8422083c6f843d58436083c77c40dd81ba02f6270821707a9016631a80bd04c201641b6915b08463ad4729823d1e3d108e211920d047a369c2048f24884735e472e4059800209fc02c81fb0abe3ad41208e528467031c12e42019ae6086c1078e148323094c2118267032208cc10082308847094c463442186da097c8bf440d84ce09c405d825c87e7055c01440ada59202b45fc43ef8e32131a1f6c2610ec508667b48db504323a3a153c2a71e910f5610a8df087a3095c2f743c99ed60a7c74743c582d20152134c38b04d10ef61de840b08023a5458e8f58877b) (ReplayFast.packedGroup 6 0x9a0ccc7630b7207240f7819882bb2ed452e81b102ba1d5c3d2917686530ca48448001065f1764196c5970d5e1aec35e432b84460f2a194d16d0382038484780011a6e324c93642fd8002176217cc32906f50bde2cf82df84d21acc35686bc85371444215419785be46a40cb421b867e0a6c624821a852329ec53c8a07150203746a940df85ee0bb45854081810203cc19782908137026c06f41a182e231ec0d040df85f2037a06ec2fd0d520372192cc5f04ba08cc938431f8e0e1bf4368431d8d3e497a18ac39d04cd0bf63548a8285b3419c16c92fa85f71c6c2ae42f9869a10f2122c2450afd0126054803d00910bbe13486bc82bf167c18886770006190c181866d04ca0c440af41f383e63a9a10dc50f24f60f5a0cac2af0546090a0c6c18d032908661088eb8842b086410a8de9042e362210ac21b042a3ae2173c6350b4905ce821817285c300042ff42d786de42ca0e9c1d30b150b560e8862e85a7006400088b8822f073c08b41f188e207c202fc00b00bd0516098814483331c1c0cc42b383a61782142c03d0a4d05f61428c74828f42cc0be814715b50a2e4ef850685132c1c29c8a1c81ef0a3407b828a835303bc8ea81a905110a9e5118a2f08c226da0bfc17f0301077e0ef823284ef0acc242848313c508fe11f8277048208ec70f423f9c0239d411f8e9a85470a9c3df82a3054a3a6a157d007055e4022153c7bf054e3a3a157c69d0d3e4032155c6d31f71062e0c58dec85533dd47b686991ee509e684690cb04b9072e02881ca84530c94114828884df1e2c2bb8c068493121c24489e8848b0e34144423d8a8e116211cc027013a1a420e6c1cd03d707ac1fd83fd1bed08be0d9855c841f2bb429c8a1683df07bc1378577243e0fd2100c1ef03fe09bc1e2882a82e3108c0b8820107fe102c6e5420182e23ee42008de883d737542048fce83b7165c27d40c18912121c4e9409d818202720e6d00d1f76100c6f541c78b2e4a9a0b8c40707f210146e9416b82e205ac06841bd9f72400425d900c8353193c5e941a38776430a0cbd1a515d5063680c819680b7016c0c641979f8212e47e74195a03e3f2c25d9014831736446e684b91ba9016e0c581950986016a0cac18b062a3f22067c11509ba1bfc067418d961206347e684b3202d04de2e3862882372fb456140cf8e0e1c3c08d408d811a033a052cf191e6e3ea40528fb2806300c47004105a32a40c411940a7846640c4579405b89723ef201dc03b05a501260b780a6808f15ac2ba857700921b9a011c63100b618d401084f5032a011c3958137065a177c0cb8377020a05a40e180231a6d065e02d86350e5605940238195004204dc36086830d0a09ec19684a309c6000403790f91afa3a240cb89c709022a6209bca650b4e0ee46be838b026e0ddc1f441979afa3a241a08a950aa22a5a0cac38d020a06ec0a4805b0c6a008427a80470e5634dc25885df0045041602d8635004213d4023872b09621b043428d3710560f82023c047032a1d740ca804700b618d401084e3020a1cac000838b0386098496582e7024a0b0437486c10d061a1413d81a3035206f46bb419580b601bc0238635020a040c0e38dbe808f06541b8805b032618d401084f5020a000400c82790e56065c36086830d0a09ec054854b2186471402341978002006413c8193071a008415e832b045e09920cac63500b61cac0ca86c10d061a1413d802109ea040c2a584bf000204b4092838d03d6064c082801904f2011e271824504ce011c117822d25d90656000805b0c6a0084096812502060e340f58193003209e4395859f0d5a11e483381970c06151c31a805b0002006413c823908b2099405f842d07b20f2a0c9c36d00dd05fe2f9833105ae1112082c6350e8e35f202dc05b037618d408180fd020243e46be873f020a05a40bf8249012614f20bfc05b0c6a040c87c8d7d020a05d439f80fd00020e2c3978261005a18c48ad83eb1b46175c868820f05c2122411e8d76820b0eac09b8dbe81270da4133409183b61d02047c1cd03d9016e31a805b0c62024400080930042099c27181931afa0aa40bf847f020a023c6bb41938b4643e430185eb045d05fe15485b508fe064a049c05b0c6a024400082610e8e35f439f8093035235dc23f84891399024e0bf809280b7016c0ca837f06f60e34318802104ce08bc31582550c21065602d86350e7e000400c85f90bee0aac6df82af0402027c0ca808b03b7076c17e82f114890806000805b0c6a1cfc00c85f90bee0aac6df8091040206562da809e80b718d469b873f000200642fc85f7055602441c582d104c2008402d84e31b4606543a38d7d0bae08f4503820f06da0b520cac73f040206546bb420b8416005400b83f2832b12244e1819506da0b864ea89c905de271a0cac19513ad0aa65608ad5139a2844244838e848b2b0456a8a11159e0d7c8734193940e2a142a0816082ff270c5038a8505c229b2049c09314ee43441e98d7c82c3281c5428a7506be41ea084c1b702fd024600080a9089e17e431b86310c6a058404480190042138c17c819303864ba4132809104ba16d410f8109048a1df43fa873f0dbe0aa43a042f984d2008400081fa85cb061c23242e1816245ca169ca7515060be453742af8b6e160a155c63d103d0a6e1bd82ad0d69093603e84d6845f)))) (q (q (q (ReplayFast.packedGroup 6 0x5241c681bb00be00640b290290a7a01541b4809d019245248558bd280ff1cac03f83392056158203fc1e3215501260a4838d00be006427a807f01fa0404308809d009205e40dc817309560512024c07f00be03f40a4838d0c2204041b49141020604cc09281310376012479782d7027a1a2417183cd04d904f6136872b004604f410341458dae151203fc149071a03f4080861106d2051427a810102920e3430880fd06d2017c00c809d00fe040c09981bb17a6002437e81a902ca04f400f4145824a06ec126918080ff05d40bc8dbd00fe0214106842d06d615b4166413d83d243da09bc2d104d5047639084f300c61d3a08dc095232605c2087c01d001a08b4294410b9e82042c7a2810f081236b2087c10b1e8a3d041fd8e0b1e75042e0858635038d042e79e810b1e763cf48ef8dad07e23d02085c3e51e810386096805f03f5036602f826a81af0c24133406b80be01aa067c17b08ae0e6205fc0231acd02ee294826a817307147e240b5824210fa01cc039255102c60a090d680cb0194514409b8c4a023e02f827080cb02d4277805f136e06dc51982fb0fe61814032805f016226da032c08f145e01941308a2280cb019450f805f136e06dc51982fb0ff21eb41cd8a0680cb017c4db81b714660bec3fc87ad017202ec51886890136019205dc0b91446017c4db81b714660bec3fc87ad0e76281a05cc05f136e06dc51982fb0fe618140478a2f04c202c65038a1b016244ea047c08f1462017c4db81b7244a1fcc4068137140d023e02f89b7036e48943fc87ad0c4a02ec50f808f144631fc153408f80be26dc0db92250fda1fe43d680bb143e1fbc40a87f10fbe28cc047868714560c0424780b914421b3c05f40b980be02e4512806f067e1f1c4db8193143a033c3668a2d0dae103c20e8287144d023e519806f067e1cb41c5805f136e06dc91287ed0ff21eb405d8a1f0fde20543f887df011e060436580bf03262874067c2b7145102fe02f8a3301722894396806f070e1f943928a2106fa0ad4515868122861fec1e1860b0c12286c5138af3081e107451691a7138102ee392808f02260c2c8628689017601bc396834b05c60ab41be40bb80be26dc51192830137288c02f89b71466026c0fb80e3144102de36086830d0a09ea047c0bb146213cc0478a2f0c2e289c00089b7017628c439080cf1789023e04780bb1462181c38790ad10221fd43e6805f136e02fc15c8bf914560f0c5cf84e32355023e05b8a270c2e023a05dc0b5017502de23b8475016d033e0318a06817702ec0408a288177017c4db8607019e28bc05d8d48819f28cc02f89b70c2e289c0598619143606dc303871b1fde0cdc1e183b5145502fe5138617145e181c0db87908177172450340b5811e122405a40b9817626dc29a871b017206dc2ad87f3101a281c09b806f146102ee29a80b900be26dc0db833f17261bdc63440b98906121405bca2f016b00044db40af81a602bc23640a1855a1e2204fc1d1021e026611b823506d2116a007c00f002e01aa047c487145d020e6df8385016901a60fc87b880cb49ec511405f84d2019402f4067a1fe13f4358837880bf020c06d808300d2019c02f81c1024203f4047821d02d2036414e408380be040c02f81c10132040407e8083211e48a42a6409980be02640508da48133017c0e080e1016e02e411281010ae611a2047c17902b605aa041c099050a1b240ad405f84d2017c032c0010759017e04f80691662070404f8067010602ec034805f048e075c1a78121017e11ac03280948107035c067805f04ce020c36282c100dd020e06b809f01b20a7406d80ff024201a4000808f06ea0e4c04185471b7a180206bc09f00d2070406c82fe819f04bc04f4065a32615ac64a9193245215d42bb8065019d027e8b6805f02e10246041829b0495023e0eb810b05a621a430588bd03661e4202fc13100bd01960e0839300c9020629985311465017e194805f1496035c0e0812503ce1d1404081911bc90206194805f0102097c8c2408183820ca402f8a4b01ae18440758079007a06c40998145241e020427a82fd03ce0474268813d0e8a0224271800105f2055c39f8dbf0236169c0ae8091013e023c1ad82cf037905765ed8bb514ba0bcc1ad8b0f08ea2c4208dc73f1afa024404f81ed156231242998c21090e046a0abcb1d0b220b120a2c32901ae070402f8a4b01d601e401e81b10e8a184409984f702ca02040a2842100dd051603c83d1028a0be483a82c4828b292c35686b3057a0ccc0d3405f8652035c0e0800100be165c01e812504d203ac1e0849d0ba9017e194907502660ca466e80d7000200f494a805f02ae0bdc24a806f0289055e02f8329007a4a540998cdd01ae0704000815d07461c0481f81570c1a35f20aec26708d6055c0f78d7c82af0e14148405f84d20ca406b81c1024a0f0401e9295039e04cc66e82c1055a017c27a84950bbe431481f815704be0cac39683a9039237920abc001028b1834206405f839e0ab4160833f04d20ca406b8611027a051422b81c1024a0f0401e929501d604cc66e808909c6000427b905102ba097c195822307420db40cc81571afa017c1098513031606343658409032d0576156905104ce04140ae81ef84b618320aec33f000235f40ae821a839f09a419480d703821d120d8c1cf00ba) (ReplayFast.packedGroup 6 0x1540d4801d00ee03ca041c079224901fe01181a5040501de12a823080ab095c8d9404f824604840928020809306ec0f6809e807712240bd4029807600a407180df14ea0bac538402994de2bfc01d82f101c62bea007cf751d260a7c79640098c6a0024002859f000200640078c4505ce1a0c34286870bd23374062811a801f1cac00286ad035600a42cf8603001e09840248035009e038c8e7404f80020064954807e801f002400080190e56001435681ab005204fc2cf860304f60994024803519764134007804f018602648124049800a167c39586ad0356180c014800904f633740ae8022805300143568643038100260af800599ba18d439580010032002422785f7016e17e420a86bf03820124002865f259a0524000872b016e04e4133805508d610ca002c0490002006400485f70bf21054318872b0c6a1afc22785c100ee099c2358005204a11ba002c5c10aee00140dd84f5005101de39586350012052405b404980021cac31a8009016e17dc00c85f90d7e04e422784bd1a6d0026902863500ee000420d804901ae098412c8cfb026a02a40829075040a0b6c182816d0012020a024c63500ee000428b863100920c3c133803d234214a2024c63500ee04d400081570152012483a92cd0105055e31a807702930e7403740778002106c318872b00ed041631886350e5600040a4841b020a01de2ef86c503ba01dc01141058002052428b841b0c621cac0cc8635026a04141378245051e0d2c184832705b2099c0ef920507be34da082c6310e560004182830f240a04143438416820b05fc0828d36829318d43958631016e038c0ab411d8b32069c08f407b8bd201ec22782e081eb0c6c88a40eda16206e415840cb809e01340a440b382ea0382057c69b22d6117a046c11102d500a601483dc80c702bc02f89e701660ba4189831116ce2d740da8063072a0d5457b406380be279c05780b3151e018c1898b6705d21eac3fa875104a22dac076811d16e21cac06584890aa61ca42748b6d01ea28dc046827d16d240bc5b7411d8f522034245928681db017c4f380af01660c4c5b38a8f0f561d441288b6b0f522034303861716e2122c2e483c6816702bc02f89e7151e0474271848901662d9c07682f101c62d82059c05f13ce02bc08e848909ea2db4271806f0e5a070c57b80e304d62d843e58b6b0c2e07545b2818f258a28dc0598b7483ab0cfc057872d00be279c0168a3716ea022c1728108831f2d845478b5d05da2bdc0ea805f13ce018c5b281b104ea063c6d5411d815e099c396805f004209ac31a86c50d8e2d6c2f2809481cb00d437c40b381160392057c05f13ce02bc5b580b308ee2dcc02f89e7036e047454740af96e613cc5b9805f13ce1c8424491b70fe620340578b71250e2a3a057c61700be279c5b98721236e1fcc30281b709122a3c03182bf078602ba0fdd29f03f6082410b8ef483f708647334077a0ba01d403b8128827f09a409f41f984d20cb20fbc269065d07be134858083db09a4126401f84d2007a0bfc26902fd068e13481a282d709a40b541e984d2082a079c26901e5079e134831e82db09a40b641e384d20dca0eec26906a5076613486d0825309a409441cf84d216c208bc269022d072613484b0805309a401441c784d207620e0c269079906e613482bc836309a425141ab84d211e20d4c26907d5069e13483b8833b09a414e419984d20a520cbc269035503ae13480ea830309a40c040d184d203420c8c2690ca103d613482c30d0e03d42d8418f84d208a43e18e8082fb05f42928d4681cb14e40d99097210e0392074ca7d150229e415c8a8281c703a486280e317c903a6074806f031d03a6071868901d209a4396834501c63fa425884c881d303a4024837681c71a240718ddf00dd038e13486890616023c39590c501c60a0c02f801919ea1b0423c8412831f1a24185805f04e218d40ee418d978600044f8418b80c200820bdc48713c504d6134813482ef0e2424a41738c8a420209fc59f05ce04fc15e40d781ae07fa082d03104ce0154082926c826b04d482e4165a55202520aec5bf1a6d03d60ce80f482b709a41424157876218b2070c26901c102c629580b082a317ac875414982de09a428240c5875e03120a3c1bf028d03d60c780f4808f15ec023414580be270a040c065010214e45a4410b8cb23952041c377010503260648eb90b1a3a9a064c58f0b2a3ee205dc03501b601ea05ac2970215028e82882b3241d015e62f823300ae0c9203fc5f9049e09ea01fc26900fe038401f40938806378a01fc07f101e01d401f803d01460aec13480c880ff040c01f407d82ee2a92033c05516660eac38080ba80ab09c4133861904b9012607e810100920c4c091809308b5012608080fd009205241c681bb00be006403f801502ae02d402a81650d12452407386c680ab0e340a48157053a01540dd804901fa040403f80751e5e0b5c02f8019013a005405a807d020605140a886f103c6019a0a8c15120be191c32580e70d85055e0248020828b1b1485590a702a101f60dd838d0292012407e810100fe01f4064c29d004101fe02f801903b20f8a02ac10301fa01240a4805f003205e4037805500fe032409e8101020603f41c681bb00be00641b4822d086e0f8a09ec05f04d903260a481a90669015608080fd0092)) (q (ReplayFast.packedGroup 6 0x2a04023c53900d1010e04a81311a6d00ce3968ea4805b085c003401f81de000c083401b80662d1402f89e3036e00b45a584e516ae48bc3fc87ad0fe21f6400d828b04ee011c85d8b511656107489f8b1b25f21b5c00f8042808f2d14299805f00360a2c4f1847b090a00b45a584e5036e05040238b5501c62c4408681f50dde1f6c3f690cc808f05040168b4b092214cc27282990cfa209426587f10fda0f0c3ef87810fca4654266850101622be40c487790185006e00d80338006019200dc60116ae017c4f181af005a2d2c84b87f10fe61fe43ef86050f5a42ec595801b16aa00cc0c4810d01a62c4403084f720d9006e84b87f90f5a42ec595802d16962d14272806f0036010a019c02d16962d146468b5109ca19f432d84cd096a123c58d86d7083a4abc59f402d96ae00b42988b44805b2d145ab800300660ba400180650e36017c4f181b7007613bc2ae87ed0ff21e5c3d690bb165601245818043008e01bc588802d16a901260db83650cc63a0a019c06516ae00cc5958b4500920c4c1868b550c3e2c0a024c71b00be278c0db803b09de157407987ed09ea1e5c5aa861f189a2c0c0238b10806714e40194047a0a209cc14090cf1635010e581808706da2c6a019cb8309de2d12016c2f5150100a60b180331d09004e23580d880230044009401f891e0b22009c51d02c20194542801314de29ec00dc6630641004e53d8065150a425c02f89c300260db489f8a7280270c34168806f1502001c32d84f101ba1c7a008c4890289000e08b80030052004c07e8101009e06ec0b480d106d2017c0ba8179020643e413582671fd207241b7802d003645b4008401b82d205d40bc810303760804023801e802303f408181bb00be006486880230262071c0f786c508b2004431c801b0309000e014801301fa040402781bb02d203441b4805f003205d40bc810321f215d42b6857d000617a400f8519095a045c13582670bee00b48a08023002204c4290805b009900a602780fd020217ac0244013822e019c02780fd0202040c0dd805f00322cc4021802904ce09c41b4843f0c6a023400a805d00a2004a033c091022e010e037804f01fa04040dd805f0032002c02183ab074613dc1b4843f06061bfc03381cf002a037c02e91528123099c08b81011662013c08190f901fa06ec02f801906d210fc068815b02d600540a58067047e01748ca836b0319023630c8528811345b402d40838c6a03d203cc1e3012101b602f801880d7091416e80da805b0e84962802d03520a3c318856f2161006e05b801b042e02a201ad1f918be008a00dc75f1d89001e5418007041e2bb450b803515d200044ea801b00d3042484b81870a061fba01acaed000e285c541805300be0e42003c06915d2001c565803515d901a604d8007800e006e02f806a800f006c574800707560cfc397802d157a00044ea81b715da1b3c32a8ade80372bb4541801b1522097c4ea8adf0a621ecc081824280372a0c6a78abd00d2182c00d8b7f0112147416b403580f201b2003c00705d22b2c00089d51036154a003c007073a098400089d5061a0c1c56f815515ca147c0414007837e09841ce872f061a0c1c55e8243156609d454183491522088400089d5006a11ec56c8617000e06c477f40359e62007401a408395060e741308aed036e2b7c1868307048619340aa836315ca1b3440d8b9a80db2b7c298806c80f32bb41ae8a8280db41ec000806b89122752034c05f13a9014e1b381b30a7235ec37b91a8806b091c11083151e21009e01a80830b5a032c0134033816a058a018c031006600bc720403180623a9a026cb87001f03e4007404380be04da01fc05f13e9009e0a1904700f2059c0b781d3004e0b1c12a80ea801b107c1cb400b83860e8c38086ff05a201bc02f8143001600340268043007e014a026c0ab0386002c074804302ce065a021c0ab1976002a006c00d01c9002e005806f0086421408c81c3008604ec08890850342049c07583a30e02050c87a806880870b44037805f0bb2059403782d10bb21644021804d05a201bc02f803b00da065408180e880870b44037805f008602342ec806a811b070c09d908502222c740d0404d80be01340218021207601ae2d48164809b0134005c00b006e011484281a0809b0b440e183a30e021bfc037814300d6005402983e301d209fc026808d028d014e02f801507c61764028805315c64ab44fa81fa80d701ac38182d1237101ae168806f0bb201ac0b840e980de0b4401080f303860e8c37f805f00a64134892838304d6176404a919503962c744fa92a320fe3e34729824101d101a60d08ddb00d208e47794053822a014c26f41138226466a08bc123026618d40978116824704cc0978c93251a045e8b68170820b18d494640f985d202d460140f381f203cc7ab40f9a09e062c1df8db881e73d9c3b0818b1b7203cc8ef8f5681e73d9c8278635254e0f947b0405580aa49e206fc0f92495036e0c083270351035e15691d4816b0a9405a40d58c6a07da062c2930391015602a83fd035901762df805d022d030e37b822a816f3a5c7bb4075806e036c5f0920100ea0672054c2111cd9027e0db87268133282453789c715462a9c1f78aa0808f040c16b804680ef12e4208405380be006481b90a900a6413406a40559f763e9c1f88dd4803b) (ReplayFast.packedGroup 6 0x114408d40518b8a49fa015c73f0bae07340a682a500560712003c007042a07ec03d805101090236154831d203e1a7480d406d80020232025c4890095019e57980d880bf017c033400d80da003204ac05f013100ee02f803a812301b40bb408580da0f2a041c05f049101fe036809c80fb01b40f8407b80be4132012c06d004901e6036814e80ef01b4973407380be271a038c05f13c901a602f89bc80bb017c4ff405780be27b202ac05f13d1013602f89b88097017c4df404580be280a020c05f140900f602f800104e100e600080d8803b0c8c82b83230039007e00080d9007a394c00f803907ce392201cc03d022e008401e8e53003e00e41ff8e568073045c716803d1ca6091c0eb80391c02007c2d98c370c0211ac310842f083e015c72c84c1054a07142b485d901c6427a01ec131003e0edc06a8d768073017c2cd801f076e35dc01c8042806b000430040318e6a3fac201874c8047346400f4001a2da00040264019852600a415180ef00d5000608b8019204600040114019803204c430b8019022e18dc01885bf18be41e481884bd09aa134c05185f900f204b40684031822e008e8b680228033045c010800180020e0a004c0090c6e18c40d380010032045c3e985f705ce476a004c5a1022e0efc0f390b100120ac2017c26308cd00b608c84f701e500ae00284b70986400c8408054804f17142e48006803f45b4002401580ba021a008c045003d00260dc8020800b00447dc81171ea6002434f8fb50262004408b80090556167c0028f190bd600543f480be802b00ac08b8f530022001478c802f004e1d943b88015048e094c025401580be045c8c0826704d60054397807e801300240088fb90e8e3a9c08b802d1ea5009e0088fb90e8e3a9c08b8f53042e001478c805f019207846998031004e372a017c0051e321d1c75382a1052e3df41918f36805700240088fb90e8e3a9c08b8f53042e00bc38486fd008200260088fb90e8e3a9c08b8f53042e001478c80c90d2e00d401585df03ce190c2cf862500120b5401885ab0b9a200c3b780c503c100d608b863125e61252015c011000a3c640a8805f0056039c8c080850302005481f8419008500ae0028f19022e07440158fbb0b3e06e4034402b800a3c641298247022e3d4c0a885eb00223ee43a38ea70ca61b1401592cd0dc600c422f87650ee204a4025402b822e004432986c51ea61d1c75382a51f72001478c82531dda16bc1238697042e032408780351f6e00ac018845f015e1d943b580430c4a1dc44028c93009601dc8fd8fb28057045c7a987471d4e001478c8253048e00447dc81510012324c300844f019a00ac22f876500861dc48c9804a80571d1c0088ea70056372c8c98042806b017c3a3803500fa00c201ac1171ea61d1c75380111f72001478c82531dda16bc123821702a2032422f80af0eca010c312877119261804025844b019a464a008c00526063c62002cc81006a00f40388fb90e8e3a9c08b8f53007a3eec01a86c500e6117c3b58805054a1a5c10b80c9000a3df410f8fb300ee3edc067817903e60042039c0051efa1d1c059803080e3045c36280710e560c0c840804280e3125475281a2807b00147be82c1039100d60028f7d0686045c7a987471d4e3ee410b802f8556001a002c7471d4e00f411d802f1c82001431a86011926115c7db90dd1f761b8431a81f91f6a39345a44005805e390401e8fbb022e1d1c753823b055600d42178601000200145ac86e100fa3eda01ac7471d4e045c7a982a11f72085c11d85d30ed620143b287bd0eea00f4155802f1c823eec01a844f08ae3ea47db8d1323ee19a479b84f9012100d63008005166d00be01a87471d4e00f47dd80f10eda1d243b287bd005e08ec300801b085e025c64d8fb708963ea45bf860900e500d63a38ea7007a3eec07887670e6e1dac40287650eea164c08b8f53054208ec31286350c6e3ee41558217008617342b185ab0aca16bc85780350cca3bb4752834707da2cb201ec1171ea61d1c75382a10476020c7dc80c9042e174c3b287670eea1cdc01e8e4100f642bc2b180710c4a18c431b85cd034e1a5c8ed40718e8e3a9c11d803d1c8201ec08b8f530542020c7dc82170ba61d943ba90af0bba01c47d480310eda1d242cf85fb070210bc04b8fb680f70c5c18c8cf51e6d00f60418fb90b3e0cfc0a18117012a372c01e91690bce190c011811f07ee16fc7cf403d8e8e3a9c11d81171ea60a84041809502e20cfc7dc8dcb0b3e087c1fb8f9f007a05cc03d80e1014a2f4c67a40958e8e3a9c08b8f530542020c7dc82170476174c3b2877501763ea468981fd1e6e0c5c67a409181f63eca046c1e70b3e03b2043c6c5055e00a412140698bd60b9c6b3406780060184033806f03861cb44de836104d61c940718a43070e0cfc53388350a3a067c0be806906fa292415a86cf14be1a042ed86070c12296c063841d0322029c0a991090a2501a6894912b081e060c52d406784d6019c0ac806f067e01845a489ff223a022c0cf817d226644f45ea406780ce018453d835900a5019e03084870a72014c4f085c90f1d01860018a6300be27ec5f48061008e2d12030c05f091227ea02ec0030141012e7dc8eed0096372a02bc11d0d62445a027c0570085013631a8042809301240018a1480932bac02f89d30182))) (q (q (ReplayFast.packedGroup 5 0x13da006d1330019004603680208013045c00484f7026200d4036800119260c0c228844b022e07e404892ab1a6d003e00580010026045c000800b03ee003c24a8035085e0c0c00a800d000e43e401c80c70f6a00441198d7d1ace168401580048023000408b800f001607dc0068039232a317c019808e801f000c000800b03ee005408b8017001e00442d1911f03ca0732008c029002204c40e6400f8016045c87c8029002204c400782a50bad005e121800100160054271801700360a2402840178002005c02a8b9d008e28ea00bc7210016138c2e2862910221fd48db822f009900568b680010106001c0e4800b022e07dc39f81eb054a43e42eb40138b3e0b7c339400d801a000401f400d802616842cb856f0ad6003408b804300b219e2009c00d00262f9487c800b0002045c2fe90b1006a324c18185e913d600f41d08017003200448ea8015241e038403e823c802f0004009800d21f20c0c01e83a105de27ac2fe85e9192600d4858800b022e03bc8ea801500d61a4c03e81311b36025200ac01102ea1b92009c0130b42165c00083031926003400a828d002e0f7c0214015802616842cb81170109004e1668001060600348b48d6701ee045c005805903ee010a007c0010bb2045c098873e801b072487c800f0002001c00584e3022e00a46cd800c801f0004811916d03b6010a006c0491536027c039400b822e0026010800780060024009800b000e0df401a800d225605f2006c0370016001c000813119260c0c082837f06fa003424f8cf7022e00fc00a40098026002c00380010262324c181810506fe0df4006849f07420e7c67b811700120234121800f003a044c4f5832701ae03441658075006e01fc01f810a802700046498105006a112c009807a8013002c00380010262324c181810506fe0df4006849f19ee00d408b803b00ca0024228844b00f6021c235811301ae451c3cf8042801b000408b86c5089a12a488a80d7044e066c1d280d88013000400d833f022e127c046807116b22dfc37b9032800f00940048001000e00fc8b68131006a003402d8121006e000c09580ff0896151c03f80d10b0e01e2012c001000e121c030400d8002001c01f916d0606002c0988035022e009403a80ff06ae0672004c001000e00fc6498303001600d42cf911500ee00342358096800f000464981050262045c003869705620aba003c00119260c0c0058035000e167c254911500ee42c4004802f0466003404bc13d074207642f282b08013001c09880090002324c082811a800f00046498105026233dc08b86c5000d021602c80428017000404781170262002a03dc131006a) (ReplayFast.packedGroup 3 0x401d800b0006020427180010036009c93f4009801e002400085d10b4642c464985fd0bd2003406c846b04f10036000800d007e0024649859d19ee008a006c0090002168c2fe85e900cd002600083030012129c08b80070022001c01e80090002003427b872d2596064c0e1854702fa07e40f4916d006100368b680130232001c8fa8117005a02f41498009006a10bc001854702fa0032009c03d00120004965805f0a8e0222006c05b0029002600080d9006a0034000808f00260db464980d9001200d408b8007251a008403684f70bbe45b45af8adb009d004e000808f022e001c0098020802b02e475e401380de)) (q (ReplayFast.packedGroup 2 0x2b40318a5b2266151c0be814c801b0004003800b001a01b40048d3709a2003c00280610022014c02e4005800a07340de84bb01250046007800b001a000c04580e1003d003e0058009000e003403681cd09c6000c0008117001e121c2448061008243a432d805700660112007c48700950036005800909ea) (ReplayFast.packedGroup 1 0x32048b6800b00da001c2718003001200d40008d3707861344007800500c21c9400680690d72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26019 : (runProg 6 (evenMask 217) (s26019,get4 s26019 0) p26019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h48 h74 h76 h84 h86 h88 h104 h106 h118 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s26019 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R Z7820 u104 104),(R u1 Z4 1)⟩,⟨(R Z965 u84 84),(R Z4897 u126 126),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u36 Z1833 36),Z5988,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),(R Z6910 u104 104),(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4164 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1262,(R (R Z5205 u84 84) u86 86),Z1262,Z1262⟩,⟨(R u36 Z2043 36),Z6248,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u63 Z3037 63),Z7215,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z4336,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1421,(R (R Z5333 u86 86) u106 106),Z1421,Z1421⟩,⟨(R Z2317 u47 47),Z6540,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3250 127),Z7413,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4552 u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1553,(R Z5535 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2536 113),Z6752,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3536,Z7693,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,(R Z5076 u86 86),Z1025,Z1025⟩,⟨Z1901,Z6040,Z1901,Z1901⟩,⟨(R u127 Z2852 127),Z6940,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z288,(R Z4204 u84 84),Z288,Z288⟩,⟨Z1299,(R Z5230 u84 84),Z1299,Z1299⟩,⟨Z2107,Z6292,Z2107,Z2107⟩,⟨Z3092,Z7245,Z3092,Z3092⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4374,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1471,(R Z5364 u86 86),Z1471,Z1471⟩,⟨(R u48 Z2350 48),Z6588,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7470 u104 104),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4672 u106 106) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u88 Z1647 88),(R Z5601 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6782,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3613,Z7736,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3978,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1093,Z5116,Z1093,Z1093⟩,⟨Z1939,Z6090,Z1939,Z1939⟩,⟨(R u113 Z2940 113),(R Z6994 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4252 u84 84) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u74 Z1333 74),(R Z5259 u84 84),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2150,Z6448,Z2150,Z2150⟩,⟨Z3119,Z7286,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z622 15),(R Z4444 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1501,(R (R Z5397 u86 86) u106 106),Z1501,Z1501⟩,⟨Z2368,(R Z6637 u104 104),Z2368,Z2368⟩,⟨Z3328,(R Z7617 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4767 u126 126),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1763 u106 106),(R Z5789 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2645,Z6830,Z2645,Z2645⟩,⟨Z3666,Z7756,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,⟨(R u88 Z1217 88),(R Z5173 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z1999 u47 47),Z6204,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2981,Z7176,Z2981,Z2981⟩⟩,⟨⟨(R Z401 u104 104),(R Z4290 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1389,(R (R (R Z5297 u84 84) u106 106) u126 126),Z1389,Z1389⟩,⟨Z2241,Z6492,Z2241,Z2241⟩,⟨Z3196,Z7343,Z3196,Z3196⟩⟩,⟨⟨Z695,Z4504,Z695,Z695⟩,⟨Z1517,(R Z5436 u106 106),Z1517,Z1517⟩,⟨(R u49 Z2511 49),Z6680,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3464,Z7655,Z3464,Z3464⟩⟩,⟨⟨Z888,(R (R Z4792 u86 86) u106 106),Z888,Z888⟩,⟨(R Z1815 u100 100),(R (R Z5842 u106 106) u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2718 49),Z6855,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3721,Z7782,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R Z7826 u104 104),(R u1 Z18 1)⟩,⟨Z972,(R Z5059 u84 84),Z972,Z972⟩,⟨(R u36 Z1837 36),Z5996,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u63 Z2814 63),Z6914,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z4178,Z247,Z247⟩,⟨Z1282,(R Z5209 u84 84),Z1282,Z1282⟩,⟨(R u48 (R u36 Z2048 36) 48),Z6256,(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨(R u127 Z3051 127),Z7226,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,(R Z4344 u106 106),Z512,Z512⟩,⟨Z1427,(R Z5340 u86 86),Z1427,Z1427⟩,⟨Z2328,Z6548,Z2328,Z2328⟩,⟨(R u127 Z3254 127),Z7429,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4604,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5557,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6757 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3557,Z7702,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z1044,(R (R Z5081 u86 86) u106 106),Z1044,Z1044⟩,⟨Z1920,Z6058,Z1920,Z1920⟩,⟨(R (R Z2882 u24 24) u54 54),Z6945,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4212 u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1316,(R Z5235 u84 84),Z1316,Z1316⟩,⟨(R Z2131 u106 106),Z6312,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3097,Z7252,Z3097,Z3097⟩⟩,⟨⟨(R u76 Z600 76),Z4390,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1481,(R Z5368 u86 86),Z1481,Z1481⟩,⟨Z2354,(R Z6604 u104 104),Z2354,Z2354⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7567,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4700,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5637 u106 106) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2577 113),Z6790,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3617,(R Z7741 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,(R Z3986 u86 86),Z88,Z88⟩,⟨Z1141,(R Z5131 u106 106),Z1141,Z1141⟩,⟨Z1957,Z6170,Z1957,Z1957⟩,⟨(R u113 Z2952 113),(R Z7002 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,(R Z4260 u86 86),Z349,Z349⟩,⟨Z1343,(R Z5265 u84 84),Z1343,Z1343⟩,⟨Z2191,Z6456,Z2191,Z2191⟩,⟨Z3123,Z7296,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z647 79),Z4462,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1505,(R (R (R Z5402 u86 86) u106 106) u126 126),Z1505,Z1505⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z6650 u104 104),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3378,(R Z7636 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4771 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1772 36),(R Z5800 u106 106),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u36 Z2666 36),Z6839,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3683,Z7762,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4122 u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5186 u126 126),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2025 u104 104),Z6214,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2990,Z7183,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z426 1),(R Z4306 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,(R Z5310 u84 84),Z1394,Z1394⟩,⟨(R u48 (R u36 Z2247 36) 48),Z6504,(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,⟨(R Z3201 u54 54),Z7352,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u74 Z703 74),Z4520,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1521,(R Z5474 u106 106),Z1521,Z1521⟩,⟨(R u49 Z2524 49),Z6698,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R Z7670 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z4823,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u36 Z1821 36),(R (R Z5851 u106 106) u126 126),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6866 u104 104),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3739,Z7790,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,Z7834,(R u65 Z22 65)⟩,⟨Z979,(R Z5064 u84 84),Z979,Z979⟩,⟨Z1873,Z6016,Z1873,Z1873⟩,⟨(R u63 Z2826 63),Z6921,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z267,(R Z4188 u126 126),Z267,Z267⟩,⟨Z1287,(R Z5220 u84 84),Z1287,Z1287⟩,⟨Z2084,(R Z6268 u104 104),Z2084,Z2084⟩,⟨(R u127 Z3062 127),Z7233,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4352,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1436 76),(R Z5349 u86 86),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2341,Z6558,Z2341,Z2341⟩,⟨(R u127 Z3258 127),(R Z7437 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4632,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5567 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),Z6764,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3575,(R Z7715 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1070 u86 86),(R Z5086 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1925,Z6068,Z1925,Z1925⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6979,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4230 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1323,(R Z5244 u84 84),Z1323,Z1323⟩,⟨Z2137,Z6402,Z2137,Z2137⟩,⟨Z3108,Z7262,Z3108,Z3108⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),(R Z4418 u126 126),(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨Z1491,(R Z5384 u86 86),Z1491,Z1491⟩,⟨(R u48 Z2360 48),Z6616,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z7581 u104 104),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4728 u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5691 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),Z6819,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3632,Z7747,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4000,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1154 u24 24),Z5146,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u118 Z1967 118),Z6186,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2958 113),Z7012,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4268 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1356,(R Z5279 u84 84),Z1356,Z1356⟩,⟨Z2217,Z6470,Z2217,Z2217⟩,⟨(R u63 Z3140 63),Z7331,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4472,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1509,(R Z5409 u86 86),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6660,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3397,Z7643,Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4777 u84 84) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1782,(R Z5818 u106 106),Z1782,Z1782⟩,⟨Z2684,Z6844,Z2684,Z2684⟩,⟨Z3701,Z7770,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4132,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5195 u84 84) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u48 Z2032 48),Z6222,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3013 u126 126),Z7191,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4314,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1399,(R Z5314 u86 86),Z1399,Z1399⟩,⟨(R u48 Z2254 48),Z6516,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3233 63),Z7359,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u74 Z710 74),Z4532,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1532,(R Z5491 u106 106),Z1532,Z1532⟩,⟨(R u113 Z2528 113),Z6714,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3498,Z7681,Z3498,Z3498⟩⟩,⟨⟨Z922,Z4868,Z922,Z922⟩,⟨(R u36 Z1825 36),(R Z5868 u126 126),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2743 113),Z6875,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3760,(R Z7797 u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,Z7841,(R u65 Z26 65)⟩,⟨Z986,(R (R Z5072 u84 84) u126 126),Z986,Z986⟩,⟨Z1896,Z6028,Z1896,Z1896⟩,⟨(R u127 Z2841 127),Z6934,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z275,(R Z4196 u84 84),Z275,Z275⟩,⟨Z1292,(R Z5226 u84 84),Z1292,Z1292⟩,⟨Z2090,Z6280,Z2090,Z2090⟩,⟨Z3085,Z7238,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z551 79),Z4364,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,(R (R Z5356 u86 86) u106 106),Z1452,Z1452⟩,⟨Z2345,Z6572,Z2345,Z2345⟩,⟨(R u63 Z3266 63),(R Z7446 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4652 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1630 u24 24),(R Z5580 u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2569 113),Z6770,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3591,Z7727,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1075,Z5104,Z1075,Z1075⟩,⟨Z1931,Z6080,Z1931,Z1931⟩,⟨Z2912,Z6987,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z331 79),(R Z4242 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1327,(R Z5249 u84 84),Z1327,Z1327⟩,⟨Z2142,Z6412,Z2142,Z2142⟩,⟨Z3113,(R Z7275 u104 104),Z3113,Z3113⟩⟩,⟨⟨(R u76 Z611 76),Z4426,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1496,(R (R Z5389 u86 86) u126 126),Z1496,Z1496⟩,⟨(R u48 Z2364 48),(R Z6630 u104 104),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3324,Z7592,Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4754,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1737,(R Z5736 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2633 113),Z6824,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3642,(R Z7751 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1161 88),(R Z5164 u126 126),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1972 u104 104),Z6194,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2976,(R Z7021 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u88 Z385 88),(R Z4280 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1371,(R Z5290 u84 84),Z1371,Z1371⟩,⟨Z2236,Z6480,Z2236,Z2236⟩,⟨(R u127 Z3165 127),(R Z7336 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,(R Z4488 u106 106),Z671,Z671⟩,⟨Z1513,(R (R Z5417 u86 86) u126 126),Z1513,Z1513⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6672,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3456,Z7649,Z3456,Z3456⟩⟩,⟨⟨Z877,(R Z4786 u86 86),Z877,Z877⟩,⟨Z1810,(R Z5831 u126 126),Z1810,Z1810⟩,⟨(R (R Z2698 u84 84) u100 100),Z6850,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3710,(R Z7777 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4146,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1248,(R (R Z5200 u84 84) u86 86),Z1248,Z1248⟩,⟨(R u48 Z2038 48),Z6234,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3017 u106 106) u126 126),Z7197,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z450 65),Z4322,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1407,(R Z5324 u86 86),Z1407,Z1407⟩,⟨Z2295,Z6532,Z2295,Z2295⟩,⟨(R u63 Z3241 63),Z7389,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u74 Z716 74),Z4544,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1549 u126 126),Z5510,(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u113 Z2532 113),Z6726,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3524,Z7688,Z3524,Z3524⟩⟩,⟨⟨Z935,(R Z4884 u106 106),Z935,Z935⟩,⟨(R u36 Z1829 36),Z5968,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u118 Z2791 118),Z6901,(R u118 Z2791 118),(R u118 Z2791 118)⟩,⟨Z3764,Z7808,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R Z7822 u104 104),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),Z4901,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u36 Z1834 36),Z5990,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6911,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u65 Z238 65),Z4168,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1265,(R (R Z5206 u84 84) u86 86),Z1265,Z1265⟩,⟨(R u48 Z2044 48),Z6250,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u127 Z3045 127),Z7216,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z4338,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨(R u76 Z1423 76),(R Z5337 u86 86),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2318 u47 47),(R Z6542 u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3251 127),Z7417,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4592,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5540,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6753,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3538,Z7694,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1031,(R Z5077 u86 86),Z1031,Z1031⟩,⟨Z1906,Z6052,Z1906,Z1906⟩,⟨Z2855,Z6941,Z2855,Z2855⟩⟩,⟨⟨(R Z294 u86 86),(R Z4206 u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1301,(R Z5232 u84 84),Z1301,Z1301⟩,⟨Z2108,Z6302,Z2108,Z2108⟩,⟨Z3094,Z7247,Z3094,Z3094⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4376,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1478,(R Z5365 u86 86),Z1478,Z1478⟩,⟨(R u48 Z2351 48),Z6590,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3271 63),(R Z7471 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4676,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1655,Z5606,Z1655,Z1655⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6783,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3614,Z7737,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3980,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5120 u106 106),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z1942,Z6092,Z1942,Z1942⟩,⟨(R u113 Z2943 113),Z6996,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4254 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u74 Z1334 74),(R Z5260 u84 84),(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨Z2153,Z6450,Z2153,Z2153⟩,⟨Z3120,Z7289,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z634 15),Z4448,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1502,(R (R Z5398 u86 86) u106 106),Z1502,Z1502⟩,⟨Z2383,(R Z6640 u104 104),Z2383,Z2383⟩,⟨Z3335,Z7629,Z3335,Z3335⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4768 u84 84) u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1765,Z5793,Z1765,Z1765⟩,⟨Z2647,(R Z6832 u104 104),Z2647,Z2647⟩,⟨Z3668,Z7758,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4044,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u88 Z1218 88),(R Z5175 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2001 u47 47),(R Z6208 u104 104),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2984,Z7177,Z2984,Z2984⟩⟩,⟨⟨Z406,(R Z4292 u86 86),Z406,Z406⟩,⟨Z1390,(R Z5301 u84 84),Z1390,Z1390⟩,⟨Z2242,Z6494,Z2242,Z2242⟩,⟨(R Z3198 u54 54),(R Z7346 u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R Z696 u10 10),Z4508,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1518,Z5438,Z1518,Z1518⟩,⟨(R u49 Z2514 49),Z6686,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,Z7657,Z3465,Z3465⟩⟩,⟨⟨Z889,(R Z4796 u86 86),Z889,Z889⟩,⟨Z1817,(R Z5844 u106 106),Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R Z6863 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3722,Z7783,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R Z7827 u104 104),(R u65 Z19 65)⟩,⟨Z973,(R Z5060 u84 84),Z973,Z973⟩,⟨(R u36 Z1838 36),(R Z6004 u104 104),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u63 Z2815 63),Z6916,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z261,Z4180,Z261,Z261⟩,⟨Z1283,(R Z5210 u84 84),Z1283,Z1283⟩,⟨(R u36 Z2049 36),Z6260,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3056 127),Z7227,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4346,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u76 Z1430 76),(R Z5341 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2331,Z6552,Z2331,Z2331⟩,⟨(R u127 Z3255 127),Z7431,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4616,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5558 u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),Z6759,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3559,Z7708,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1048,(R Z5082 u86 86),Z1048,Z1048⟩,⟨Z1922,Z6060,Z1922,Z1922⟩,⟨(R (R Z2883 u24 24) u54 54),Z6959,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4222 u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u74 Z1317 74),(R Z5236 u84 84),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R Z2133 u106 106),Z6316,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3099,Z7254,Z3099,Z3099⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R Z4396 u106 106),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1482,(R Z5370 u86 86),Z1482,Z1482⟩,⟨Z2355,Z6608,Z2355,Z2355⟩,⟨(R u127 Z3295 127),(R Z7571 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4704,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5661,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,Z6806,Z2594,Z2594⟩,⟨Z3618,Z7742,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3990,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1142,Z5136,Z1142,Z1142⟩,⟨(R u118 Z1958 118),Z6172,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2953 113),Z7006,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,(R Z4262 u86 86),Z353,Z353⟩,⟨Z1344,(R Z5266 u84 84),Z1344,Z1344⟩,⟨(R Z2210 u47 47),Z6460,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3124,(R Z7300 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),(R Z4466 u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1506,(R Z5405 u86 86),Z1506,Z1506⟩,⟨(R (R (R Z2400 u106 106) u112 112) u126 126),Z6654,(R (R (R Z2400 u106 106) u112 112) u126 126),(R (R (R Z2400 u106 106) u112 112) u126 126)⟩,⟨Z3380,Z7638,Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4772 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1773 36),(R (R Z5801 u106 106) u126 126),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2667 36),(R Z6841 u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3684,Z7763,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4126 u86 86),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5190,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2027 u104 104),Z6216,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2995,Z7185,Z2995,Z2995⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4308 u86 86),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1395,(R (R Z5311 u84 84) u126 126),Z1395,Z1395⟩,⟨(R u48 Z2248 48),(R Z6508 u104 104),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3202 u54 54),Z7353,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u74 Z704 74),Z4522,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1525,(R Z5481 u106 106),Z1525,Z1525⟩,⟨(R u113 Z2525 113),Z6700,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3493,(R Z7672 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R Z914 u84 84),Z4824,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u36 Z1822 36),(R (R Z5852 u106 106) u126 126),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6868 u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3756,Z7791,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,Z7836,(R u65 Z23 65)⟩,⟨Z980,(R (R Z5066 u84 84) u106 106),Z980,Z980⟩,⟨Z1879,Z6018,Z1879,Z1879⟩,⟨(R u127 Z2834 127),(R Z6925 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z268,(R (R Z4190 u84 84) u86 86),Z268,Z268⟩,⟨Z1288,(R Z5222 u84 84),Z1288,Z1288⟩,⟨Z2086,Z6272,Z2086,Z2086⟩,⟨(R u127 Z3063 127),Z7234,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4358,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1439 76),(R Z5350 u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2342,Z6560,Z2342,Z2342⟩,⟨(R u127 Z3259 127),Z7439,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4640,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1606,(R Z5570 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2550 49),Z6767,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3578,(R Z7717 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1071 u86 86),(R (R Z5087 u86 86) u126 126),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1926,Z6072,Z1926,Z1926⟩,⟨(R u88 Z2892 88),Z6981,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4232 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u74 Z1324 74),(R Z5245 u84 84),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2138,Z6404,Z2138,Z2138⟩,⟨Z3109,Z7264,Z3109,Z3109⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),(R Z4420 u126 126),(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨Z1493,(R Z5385 u86 86),Z1493,Z1493⟩,⟨(R u48 Z2361 48),Z6620,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3317,Z7584,Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4732 u126 126),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5692 u106 106) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z6820,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3637,(R Z7748 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4002,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1156 88),(R Z5147 u126 126),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1968,Z6188,Z1968,Z1968⟩,⟨Z2965,(R Z7017 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z378 u24 24),(R Z4270 u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1364,(R Z5283 u84 84),Z1364,Z1364⟩,⟨Z2223,Z6472,Z2223,Z2223⟩,⟨(R u127 Z3162 127),Z7332,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4482,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,(R (R Z5411 u86 86) u126 126),Z1510,Z1510⟩,⟨(R u48 Z2465 48),Z6662,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3399,(R Z7645 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4781 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1783,(R Z5821 u106 106),Z1783,Z1783⟩,⟨(R Z2695 u84 84),Z6845,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3703,Z7771,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4138,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,(R (R Z5196 u84 84) u86 86),Z1235,Z1235⟩,⟨(R u48 (R u36 Z2035 36) 48),Z6224,(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨(R (R Z3014 u106 106) u126 126),Z7192,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4316,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R Z5315 u86 86),Z1401,Z1401⟩,⟨(R u48 (R u36 Z2259 36) 48),Z6522,(R u48 (R u36 Z2259 36) 48),(R u48 (R u36 Z2259 36) 48)⟩,⟨(R u63 Z3234 63),Z7367,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z711,Z4534,Z711,Z711⟩,⟨Z1538,(R Z5492 u106 106),Z1538,Z1538⟩,⟨(R u113 Z2529 113),Z6715,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3510,Z7682,Z3510,Z3510⟩⟩,⟨⟨Z925,(R Z4876 u106 106),Z925,Z925⟩,⟨(R u36 Z1826 36),Z5956,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2744 113),Z6878,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3761,(R Z7799 u104 104),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,Z7843,(R u65 Z27 65)⟩,⟨Z990,(R Z5073 u86 86),Z990,Z990⟩,⟨Z1897,Z6034,Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6935,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z277,(R Z4198 u84 84),Z277,Z277⟩,⟨Z1293,(R Z5227 u84 84),Z1293,Z1293⟩,⟨Z2093,Z6282,Z2093,Z2093⟩,⟨Z3086,(R Z7241 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),(R Z4366 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1454,(R Z5360 u86 86),Z1454,Z1454⟩,⟨Z2347,(R Z6576 u104 104),Z2347,Z2347⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7450,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4656 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1631 u24 24),Z5584,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2570 113),(R Z6772 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3594,Z7729,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1081,Z5112,Z1081,Z1081⟩,⟨Z1933,Z6082,Z1933,Z1933⟩,⟨(R u49 Z2920 49),Z6988,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4244 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u74 Z1328 74),(R (R Z5251 u84 84) u106 106),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2144,Z6416,Z2144,Z2144⟩,⟨Z3114,(R Z7277 u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z616 76),Z4428,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1497,(R (R Z5390 u86 86) u106 106),Z1497,Z1497⟩,⟨Z2365,(R Z6632 u104 104),Z2365,Z2365⟩,⟨Z3325,Z7596,Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4757,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5737 u106 106) u126 126),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2634 113),Z6826,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3656,(R Z7753 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1162 88),(R Z5165 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1978,Z6196,Z1978,Z1978⟩,⟨Z2977,Z7027,Z2977,Z2977⟩⟩,⟨⟨(R u88 Z391 88),(R Z4282 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1375,(R (R Z5293 u84 84) u106 106),Z1375,Z1375⟩,⟨Z2237,Z6482,Z2237,Z2237⟩,⟨(R u127 Z3166 127),Z7338,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z691,Z4492,Z691,Z691⟩,⟨Z1514,Z5418,Z1514,Z1514⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6674,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3458,Z7651,Z3458,Z3458⟩⟩,⟨⟨Z885,(R Z4788 u86 86),Z885,Z885⟩,⟨(R Z1812 u100 100),Z5835,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6851,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3716,(R Z7778 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4148,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1256,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1256,Z1256⟩,⟨(R u48 Z2039 48),Z6242,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3018,Z7198,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),Z4326,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1409,(R Z5327 u86 86),Z1409,Z1409⟩,⟨Z2300,Z6534,Z2300,Z2300⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7396,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z717,Z4546,Z717,Z717⟩,⟨(R (R Z1550 u86 86) u126 126),Z5519,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u113 Z2533 113),Z6728,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3528,Z7689,Z3528,Z3528⟩⟩,⟨⟨Z940,(R Z4886 u106 106),Z940,Z940⟩,⟨(R u36 Z1830 36),Z5982,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R u118 Z2800 118) u126 126),Z6902,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩,⟨Z3765,Z7814,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R Z7823 u104 104),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),(R Z4902 u126 126),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u36 Z1835 36),Z5992,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z6912,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4170,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1268,(R (R (R Z5207 u84 84) u86 86) u126 126),Z1268,Z1268⟩,⟨(R u48 Z2045 48),Z6252,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u127 Z3049 127),(R Z7220 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z4340,(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨Z1424,(R Z5338 u86 86),Z1424,Z1424⟩,⟨(R Z2319 u47 47),(R Z6544 u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3252 127),Z7422,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4593 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5541 u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6754,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3540,(R Z7698 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z5079 u86 86),Z1032,Z1032⟩,⟨Z1918,Z6054,Z1918,Z1918⟩,⟨Z2859,Z6942,Z2859,Z2859⟩⟩,⟨⟨Z295,(R Z4208 u84 84),Z295,Z295⟩,⟨Z1303,(R Z5233 u84 84),Z1303,Z1303⟩,⟨Z2109,Z6306,Z2109,Z2109⟩,⟨Z3095,Z7248,Z3095,Z3095⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4380,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨Z1479,(R (R Z5366 u86 86) u106 106),Z1479,Z1479⟩,⟨(R u48 Z2352 48),Z6592,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7480,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4684,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1659,(R Z5633 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2575 113),(R Z6786 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3615,Z7738,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3982 u84 84),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5125,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1955,Z6098,Z1955,Z1955⟩,⟨(R u113 Z2946 113),Z6997,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4258 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1336,(R (R Z5261 u84 84) u106 106),Z1336,Z1336⟩,⟨(R Z2159 u10 10),Z6452,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3121,Z7291,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z645 79),Z4450,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,(R (R Z5400 u86 86) u106 106),Z1503,Z1503⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R Z6642 u104 104),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3357,Z7631,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4769 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1770 36),(R Z5796 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2664 36),Z6834,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3670,Z7759,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4046 u126 126),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1228 88),(R Z5176 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2002 u47 47),Z6210,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2987,Z7179,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z423 1),(R Z4294 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1392,(R Z5305 u84 84),Z1392,Z1392⟩,⟨(R u48 Z2243 48),Z6496,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3199 u54 54),Z7349,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4510 u126 126),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1519,(R Z5447 u106 106),Z1519,Z1519⟩,⟨(R u49 Z2515 49),Z6688,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3488,Z7659,Z3488,Z3488⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z4797 u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u36 Z1819 36),(R Z5845 u106 106),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6864 u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3733,Z7787,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R Z7831 u104 104),(R u65 Z20 65)⟩,⟨Z974,(R Z5061 u84 84),Z974,Z974⟩,⟨(R u36 Z1843 36),Z6006,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u63 Z2820 63),Z6917,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z262,Z4184,Z262,Z262⟩,⟨Z1285,(R Z5211 u84 84),Z1285,Z1285⟩,⟨(R u48 Z2050 48),Z6262,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z3057 127),Z7229,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4348,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1432 76),(R Z5343 u86 86),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2339,Z6554,Z2339,Z2339⟩,⟨(R u127 Z3256 127),Z7433,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4620 u126 126),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5560,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),Z6761,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3561,(R Z7713 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,(R Z5083 u86 86),Z1063,Z1063⟩,⟨Z1923,Z6062,Z1923,Z1923⟩,⟨(R Z2884 u24 24),(R Z6975 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4224 u84 84),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u74 Z1320 74),(R Z5238 u84 84),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R Z2134 u106 106),Z6330,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3100,(R Z7258 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z4400,(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨Z1483,(R Z5371 u86 86),Z1483,Z1483⟩,⟨Z2358,Z6610,Z2358,Z2358⟩,⟨(R u127 Z3297 127),Z7574,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z758,(R Z4708 u126 126),Z758,Z758⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5662 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),Z6817,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3619,Z7743,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1150 u24 24),(R Z5137 u126 126),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1959,Z6174,Z1959,Z1959⟩,⟨(R u113 Z2955 113),(R Z7009 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z366,(R Z4264 u86 86),Z366,Z366⟩,⟨Z1345,(R (R Z5267 u84 84) u126 126),Z1345,Z1345⟩,⟨(R Z2212 u47 47),Z6464,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3127 63),Z7304,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4468 u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1507,(R Z5406 u86 86),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6656,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3392,Z7640,Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4775 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1774 36),(R Z5810 u126 126),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2669,Z6842,Z2669,Z2669⟩,⟨Z3686,Z7765,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z194,(R Z4128 u86 86),Z194,Z194⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5193 u84 84) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2028 u104 104),Z6218,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3006,Z7187,Z3006,Z3006⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4310 u86 86) u126 126),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1396,(R (R Z5312 u84 84) u126 126),Z1396,Z1396⟩,⟨(R u36 Z2250 36),Z6512,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3203 u54 54),(R Z7355 u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z705,Z4524,Z705,Z705⟩,⟨Z1527,(R Z5488 u106 106),Z1527,Z1527⟩,⟨(R u113 Z2526 113),Z6706,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3495,Z7678,Z3495,Z3495⟩⟩,⟨⟨(R Z915 u86 86),Z4856,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u36 Z1823 36),(R Z5856 u126 126),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2738 113),Z6870,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3758,Z7793,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,Z7837,(R u65 Z24 65)⟩,⟨Z984,(R Z5070 u84 84),Z984,Z984⟩,⟨Z1885,Z6020,Z1885,Z1885⟩,⟨(R u127 Z2837 127),Z6929,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z270,(R (R Z4192 u84 84) u86 86),Z270,Z270⟩,⟨Z1289,(R Z5223 u84 84),Z1289,Z1289⟩,⟨Z2087,Z6274,Z2087,Z2087⟩,⟨Z3068,Z7235,Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4360,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1442 u84 84),(R (R Z5351 u86 86) u126 126),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2343,Z6566,Z2343,Z2343⟩,⟨(R u127 Z3263 127),Z7440,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4644,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1627 u24 24),(R (R Z5571 u106 106) u126 126),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2551 49),Z6768,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3587,Z7724,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1072 u86 86),Z5089,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1928,(R Z6076 u104 104),Z1928,Z1928⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6982,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4234 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1325,(R (R Z5246 u84 84) u126 126),Z1325,Z1325⟩,⟨Z2139,Z6408,Z2139,Z2139⟩,⟨Z3111,(R Z7273 u104 104),Z3111,Z3111⟩⟩,⟨⟨(R u76 Z608 76),Z4422,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1494,(R Z5387 u86 86),Z1494,Z1494⟩,⟨(R u48 Z2362 48),Z6626,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3318,Z7587,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z766 15),(R Z4751 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5729,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6822 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3639,(R Z7749 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4004,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1158 88),(R Z5158 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u118 Z1969 118),Z6190,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2966,(R Z7018 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R Z379 u24 24),(R Z4272 u86 86),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1366,(R (R Z5284 u84 84) u126 126),Z1366,Z1366⟩,⟨Z2224,Z6474,Z2224,Z2224⟩,⟨(R u127 Z3163 127),Z7333,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4484,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1511,(R Z5415 u86 86),Z1511,Z1511⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6664,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3451,Z7646,Z3451,Z3451⟩⟩,⟨⟨Z875,(R Z4782 u84 84),Z875,Z875⟩,⟨Z1791,(R (R Z5822 u106 106) u126 126),Z1791,Z1791⟩,⟨(R (R Z2696 u84 84) u100 100),Z6847,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3704,Z7775,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4140,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1236,(R (R Z5197 u84 84) u86 86),Z1236,Z1236⟩,⟨(R u36 Z2036 36),Z6230,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z3015 u106 106),(R Z7195 u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4318,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R Z5316 u86 86),Z1403,Z1403⟩,⟨(R u76 Z2278 76),Z6524,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3237 63),(R Z7380 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u74 Z714 74),Z4536,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1547 u86 86),(R (R Z5493 u106 106) u126 126),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2530 113),Z6720,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3517,Z7684,Z3517,Z3517⟩⟩,⟨⟨Z926,Z4880,Z926,Z926⟩,⟨(R u36 Z1827 36),Z5964,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2745 113),Z6880,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3762,(R Z7802 u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,Z7845,(R u65 Z28 65)⟩,⟨(R Z995 u24 24),(R Z5074 u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1899,Z6036,Z1899,Z1899⟩,⟨(R u127 Z2847 127),Z6936,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z284,(R Z4200 u84 84),Z284,Z284⟩,⟨Z1295,(R (R Z5228 u84 84) u106 106),Z1295,Z1295⟩,⟨Z2095,Z6284,Z2095,Z2095⟩,⟨Z3087,Z7243,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z556 79),(R Z4368 u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1456,(R Z5361 u86 86),Z1456,Z1456⟩,⟨Z2348,Z6580,Z2348,Z2348⟩,⟨(R u63 Z3268 63),Z7458,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4664 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u88 Z1643 88),(R Z5585 u126 126),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2571 113),Z6774,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3595,Z7731,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3915,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1082,Z5113,Z1082,Z1082⟩,⟨Z1935,Z6084,Z1935,Z1935⟩,⟨(R u49 Z2921 49),Z6989,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4246 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u74 Z1330 74),(R Z5256 u84 84),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2147,Z6430,Z2147,Z2147⟩,⟨Z3117,Z7283,Z3117,Z3117⟩⟩,⟨⟨Z618,Z4436,Z618,Z618⟩,⟨Z1499,(R Z5391 u86 86),Z1499,Z1499⟩,⟨Z2366,(R Z6634 u104 104),Z2366,Z2366⟩,⟨Z3326,Z7604,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z786 79),(R Z4761 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5746 u126 126),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2635 113),Z6828,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3661,Z7754,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4024 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1181,Z5169,Z1181,Z1181⟩,⟨Z1980,Z6200,Z1980,Z1980⟩,⟨Z2978,Z7028,Z2978,Z2978⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4286 u86 86) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1382,(R (R Z5295 u84 84) u106 106),Z1382,Z1382⟩,⟨Z2238,Z6484,Z2238,Z2238⟩,⟨(R Z3175 u126 126),Z7340,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R Z692 u10 10),Z4494,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1515,(R Z5424 u106 106),Z1515,Z1515⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6676,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3460,(R Z7653 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z886,(R Z4790 u86 86),Z886,Z886⟩,⟨(R Z1813 u100 100),(R Z5838 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,Z6852,Z2700,Z2700⟩,⟨Z3718,(R Z7779 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4158,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1257,(R (R Z5202 u84 84) u86 86),Z1257,Z1257⟩,⟨Z2040,Z6244,Z2040,Z2040⟩,⟨(R u63 Z3024 63),Z7199,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4328,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1412,(R Z5328 u86 86),Z1412,Z1412⟩,⟨Z2312,Z6536,Z2312,Z2312⟩,⟨(R u127 Z3248 127),Z7411,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z721,Z4548,Z721,Z721⟩,⟨(R (R Z1551 u86 86) u126 126),Z5530,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u113 Z2534 113),Z6748,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3533,(R Z7690 u104 104),Z3533,Z3533⟩⟩,⟨⟨Z962,(R Z4887 u106 106),Z962,Z962⟩,⟨(R u36 Z1831 36),Z5984,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6905,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩,⟨Z3773,(R Z7818 u104 104),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R Z7824 u104 104),(R u1 Z12 1)⟩,⟨Z969,(R (R Z5057 u84 84) u86 86),Z969,Z969⟩,⟨(R u36 Z1836 36),Z5994,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2806,Z6913,Z2806,Z2806⟩⟩,⟨⟨Z244,Z4172,Z244,Z244⟩,⟨Z1273,(R Z5208 u84 84),Z1273,Z1273⟩,⟨(R u48 (R u36 Z2047 36) 48),Z6254,(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨(R u127 Z3050 127),Z7223,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),(R Z4342 u106 106),(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨(R u76 Z1426 76),(R (R Z5339 u86 86) u126 126),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2326,Z6546,Z2326,Z2326⟩,⟨(R u127 Z3253 127),(R Z7427 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4596 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5552 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2539 113),Z6755,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3553,Z7700,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1038,(R Z5080 u86 86),Z1038,Z1038⟩,⟨Z1919,Z6056,Z1919,Z1919⟩,⟨(R Z2880 u54 54),Z6943,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4210 u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1306,(R (R Z5234 u84 84) u126 126),Z1306,Z1306⟩,⟨(R Z2130 u106 106),Z6310,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3096,(R Z7250 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z599 76),Z4388,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1480,(R Z5367 u86 86),Z1480,Z1480⟩,⟨Z2353,Z6600,Z2353,Z2353⟩,⟨(R u63 Z3273 63),Z7485,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4692 u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5636 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2576 113),Z6788,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3616,Z7740,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3984 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,Z5127,Z1129,Z1129⟩,⟨(R u118 Z1956 118),Z6100,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2947 113),Z6998,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4259 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,(R Z5263 u84 84),Z1341,Z1341⟩,⟨(R Z2162 u10 10),Z6454,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3122,Z7295,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z646 79),Z4452,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,(R (R Z5401 u86 86) u106 106),Z1504,Z1504⟩,⟨(R (R (R Z2397 u106 106) u112 112) u126 126),(R Z6644 u104 104),(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R (R Z2397 u106 106) u112 112) u126 126)⟩,⟨Z3375,Z7633,Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4770 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1771 36),(R Z5797 u106 106),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2665,Z6836,Z2665,Z2665⟩,⟨Z3680,Z7760,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4048 u126 126),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5177 u106 106) u126 126),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2024 u104 104),Z6212,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2989,(R Z7181 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z424 1),(R Z4296 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1393,(R (R Z5306 u84 84) u126 126),Z1393,Z1393⟩,⟨Z2245,Z6500,Z2245,Z2245⟩,⟨Z3200,Z7350,Z3200,Z3200⟩⟩,⟨⟨(R u74 Z702 74),(R Z4512 u126 126),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1520,(R Z5457 u106 106),Z1520,Z1520⟩,⟨(R u49 Z2518 49),Z6692,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3489,(R Z7668 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z4806 u106 106),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u36 Z1820 36),(R (R Z5846 u106 106) u126 126),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6865 u104 104),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3735,Z7788,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z7833,(R u65 Z21 65)⟩,⟨Z978,(R Z5062 u84 84),Z978,Z978⟩,⟨Z1871,Z6012,Z1871,Z1871⟩,⟨(R u63 Z2823 63),Z6920,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z263,(R Z4186 u126 126),Z263,Z263⟩,⟨Z1286,(R (R Z5215 u84 84) u106 106),Z1286,Z1286⟩,⟨Z2083,(R Z6266 u104 104),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z7231 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4350,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1433,(R Z5344 u86 86),Z1433,Z1433⟩,⟨Z2340,Z6556,Z2340,Z2340⟩,⟨(R u127 Z3257 127),Z7434,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4624 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5564,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),Z6763,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3572,(R Z7714 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1064,(R Z5085 u86 86),Z1064,Z1064⟩,⟨Z1924,Z6064,Z1924,Z1924⟩,⟨(R (R Z2885 u24 24) u54 54),Z6977,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨Z300,(R (R Z4228 u84 84) u106 106),Z300,Z300⟩,⟨(R u74 Z1322 74),(R (R Z5240 u84 84) u106 106),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2135,Z6336,Z2135,Z2135⟩,⟨Z3105,Z7260,Z3105,Z3105⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4404,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1490,(R (R Z5372 u86 86) u126 126),Z1490,Z1490⟩,⟨(R u48 Z2359 48),Z6612,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3299 127),Z7577,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4724,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5688 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),Z6818,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3620,Z7744,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1153 u24 24),(R Z5141 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u118 Z1960 118),Z6184,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2956 113),Z7011,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4266 u86 86),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1355,(R (R Z5278 u84 84) u106 106),Z1355,Z1355⟩,⟨(R Z2214 u47 47),(R Z6466 u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3128 63),Z7321,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4470,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1508,(R (R Z5407 u86 86) u126 126),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6658,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3395,Z7642,Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4776 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1775 36),(R Z5816 u126 126),(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨Z2678,Z6843,Z2678,Z2678⟩,⟨Z3697,Z7767,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4130,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5194 u84 84) u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2029,Z6220,Z2029,Z2029⟩,⟨(R (R Z3012 u106 106) u126 126),Z7190,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z4312 u86 86) u126 126),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1398,(R Z5313 u86 86),Z1398,Z1398⟩,⟨(R u48 (R u36 Z2253 36) 48),Z6514,(R u48 (R u36 Z2253 36) 48),(R u48 (R u36 Z2253 36) 48)⟩,⟨(R u63 Z3232 63),Z7357,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4528 u106 106),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1529,(R Z5489 u106 106),Z1529,Z1529⟩,⟨(R u113 Z2527 113),Z6708,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3496,Z7679,Z3496,Z3496⟩⟩,⟨⟨Z917,(R Z4858 u126 126),Z917,Z917⟩,⟨(R u36 Z1824 36),(R Z5867 u126 126),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2739 113),Z6873,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3759,Z7795,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,Z7839,(R u65 Z25 65)⟩,⟨Z985,(R Z5071 u84 84),Z985,Z985⟩,⟨Z1894,Z6026,Z1894,Z1894⟩,⟨(R u127 Z2840 127),Z6933,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z272,(R Z4194 u84 84),Z272,Z272⟩,⟨Z1290,(R Z5224 u84 84),Z1290,Z1290⟩,⟨Z2089,Z6276,Z2089,Z2089⟩,⟨Z3071,Z7237,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),Z4362,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,(R Z5352 u86 86),Z1447,Z1447⟩,⟨Z2344,Z6568,Z2344,Z2344⟩,⟨(R u63 Z3265 63),Z7441,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4648 u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1628 u24 24),Z5579,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6769,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3589,Z7726,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3882,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1074 u86 86),(R Z5095 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1929,Z6078,Z1929,Z1929⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6985 u104 104),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4236 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u74 Z1326 74),(R Z5247 u84 84),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2141,Z6410,Z2141,Z2141⟩,⟨Z3112,(R Z7274 u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u76 Z609 76),Z4424,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1495,(R Z5388 u86 86),Z1495,Z1495⟩,⟨(R u48 Z2363 48),Z6628,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3320,(R Z7590 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4752 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1712,(R Z5733 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6823,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3641,(R Z7750 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1159 88),Z5160,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u118 Z1970 118),Z6192,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2968,(R Z7019 u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u88 Z382 88),(R Z4278 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1369,(R Z5289 u84 84),Z1369,Z1369⟩,⟨Z2235,Z6476,Z2235,Z2235⟩,⟨(R u127 Z3164 127),Z7334,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z669,(R Z4486 u106 106),Z669,Z669⟩,⟨Z1512,(R (R Z5416 u86 86) u126 126),Z1512,Z1512⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6670,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3452,Z7647,Z3452,Z3452⟩⟩,⟨⟨Z876,(R (R Z4783 u84 84) u126 126),Z876,Z876⟩,⟨Z1809,(R Z5827 u126 126),Z1809,Z1809⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6849 u104 104),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3706,(R Z7776 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4142,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1247,(R (R Z5199 u84 84) u86 86),Z1247,Z1247⟩,⟨(R u36 Z2037 36),Z6232,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z3016 u106 106) u126 126),Z7196,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4320,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1405,(R (R Z5320 u86 86) u106 106),Z1405,Z1405⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6530,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u63 Z3238 63),(R Z7382 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u74 Z715 74),Z4542,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1548 u86 86) u126 126),Z5509,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u113 Z2531 113),(R Z6724 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3521,Z7686,Z3521,Z3521⟩⟩,⟨⟨Z934,(R Z4883 u106 106),Z934,Z934⟩,⟨(R u36 Z1828 36),Z5966,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u118 Z2782 118),Z6882,(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z3763,Z7804,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,Z7850,(R u65 Z29 65)⟩,⟨Z1023,(R Z5075 u86 86),Z1023,Z1023⟩,⟨Z1900,Z6038,Z1900,Z1900⟩,⟨(R u127 Z2849 127),(R Z6939 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z286,(R Z4202 u84 84),Z286,Z286⟩,⟨Z1297,(R Z5229 u84 84),Z1297,Z1297⟩,⟨Z2096,Z6290,Z2096,Z2096⟩,⟨Z3091,Z7244,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z557 79),Z4372,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,(R (R Z5362 u86 86) u126 126),Z1470,Z1470⟩,⟨(R u48 Z2349 48),Z6584,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 Z3269 63),(R Z7469 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4668 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u88 Z1646 88),(R Z5586 u126 126),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6776,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3602,(R Z7734 u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3946 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1084,(R Z5114 u126 126),Z1084,Z1084⟩,⟨Z1937,Z6088,Z1937,Z1937⟩,⟨(R u49 Z2932 49),Z6993,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4250 u84 84) u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u74 Z1331 74),(R (R Z5257 u84 84) u126 126),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2148,Z6436,Z2148,Z2148⟩,⟨Z3118,Z7284,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z621 15),Z4440,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1500,(R Z5394 u86 86),Z1500,Z1500⟩,⟨Z2367,(R Z6636 u104 104),Z2367,Z2367⟩,⟨Z3327,(R Z7612 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z787 79),Z4765,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5750,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2636 113),Z6829,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3665,Z7755,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z139,Z4032,Z139,Z139⟩,⟨(R u88 Z1216 88),(R Z5172 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1989,Z6202,Z1989,Z1989⟩,⟨Z2979,Z7173,Z2979,Z2979⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4288 u86 86) u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1388,(R (R Z5296 u84 84) u106 106),Z1388,Z1388⟩,⟨Z2240,Z6490,Z2240,Z2240⟩,⟨Z3190,Z7342,Z3190,Z3190⟩⟩,⟨⟨(R Z694 u10 10),Z4496,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1516,Z5429,Z1516,Z1516⟩,⟨(R u49 Z2510 49),Z6678,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3462,Z7654,Z3462,Z3462⟩⟩,⟨⟨Z887,(R Z4791 u86 86),Z887,Z887⟩,⟨(R Z1814 u100 100),(R Z5841 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2713 49),Z6853,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3719,(R Z7781 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4160,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1260,(R (R Z5203 u84 84) u86 86),Z1260,Z1260⟩,⟨(R u48 (R u36 Z2041 36) 48),Z6246,(R u48 (R u36 Z2041 36) 48),(R u48 (R u36 Z2041 36) 48)⟩,⟨(R u63 Z3025 63),Z7201,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z4334,(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨(R Z1418 u12 12),(R Z5329 u86 86),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2316 u47 47),Z6538,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3249 127),Z7412,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4550 u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5531 u126 126),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u113 Z2535 113),Z6749,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3534,Z7692,Z3534,Z3534⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4888 u106 106) u126 126),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u36 Z1832 36),Z5986,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6907,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,⟨Z3774,(R Z7819 u104 104),Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26019 ok26019)
