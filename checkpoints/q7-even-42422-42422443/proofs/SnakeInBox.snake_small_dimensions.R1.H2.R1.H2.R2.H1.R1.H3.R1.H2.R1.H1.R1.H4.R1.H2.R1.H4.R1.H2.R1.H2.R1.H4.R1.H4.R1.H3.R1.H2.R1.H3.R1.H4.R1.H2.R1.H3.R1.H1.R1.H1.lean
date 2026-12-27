import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s27001 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 10805780625) (lf 136354475212896) (lf 10805780625) (lf 10805780625)) (node (lf 1843407) (lf 990907373118521426) (lf 1843407) (lf 1843407)) (node (lf 8121147479) (lf 990899676335603768) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268844169) (lf 7600878297068635340824) (lf 10268844169) (lf 10268844169)) (node (lf 4094107699) (lf 1004411577950584844) (lf 4094107699) (lf 4094107699)) (node (lf 121510733439179) (lf 9002857859474782650376) (lf 121510733439179) (lf 121510733439179)) (lf 9445872510601273245884)) (node (node (lf 1204243) (lf 136351119769646) (lf 1204243) (lf 1204243)) (node (lf 68723570860061) (lf 115455096930340) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 9002812830075578630164) (lf 7315693605) (lf 7315693605)) (lf 3326221)) (node (node (lf 12550627475) (lf 9150593966940080570422) (lf 12550627475) (lf 12550627475)) (node (lf 7047028807) (lf 111057050353720) (lf 7047028807) (lf 7047028807)) (node (lf 139104396091621) (lf 6936777503711955402790) (lf 139104396091621) (lf 139104396091621)) (lf 3244363))) (node (node (node (lf 1409359877) (lf 95667175669776) (lf 1409359877) (lf 1409359877)) (node (lf 1368201) (lf 1004384089891045384) (lf 1368201) (lf 1368201)) (node (lf 63227757748243) (lf 1099005867393450088) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121131113) (lf 1062970465587003448) (lf 8121131113) (lf 8121131113))) (node (node (lf 13624500363) (lf 9150512885654113337368) (lf 13624500363) (lf 13624500363)) (node (lf 4093943829) (lf 122605478903828) (lf 4093943829) (lf 4093943829)) (node (lf 12839492374438441861148) (lf 8559955859918876213260) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2056431)) (node (node (lf 1946329107) (lf 1572928) (lf 1946329107) (lf 1946329107)) (node (lf 532543) (lf 1004400584578973734) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 9002893894868871446548) (lf 15638257863) (lf 15638257863)) (lf 3522847)) (node (node (lf 103914386186381) (lf 9150512907644345892928) (lf 103914386186381) (lf 103914386186381)) (node (lf 1044945627757707400) (lf 1004413780195098684) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8855513644349823500462) (lf 846770192461004842) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178845))) (node (node (node (lf 1105927) (lf 9150449830861283524624) (lf 1105927) (lf 1105927)) (node (lf 128655344099466) (lf 1004413776705437704) (lf 128655344099466) (lf 128655344099466)) (node (lf 5839151175) (lf 8559955857719852957704) (lf 5839151175) (lf 5839151175)) (node (lf 16980599027) (lf 9003074060844199149628) (lf 16980599027) (lf 16980599027))) (node (node (lf 702640716170477700) (lf 119857237147676) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1107989974220062870) (lf 1004413777510744084) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778327) (lf 945832893065134092) (lf 778327) (lf 778327)) (lf 8658034753)) (node (node (lf 12282175639) (lf 1753174) (lf 12282175639) (lf 12282175639)) (node (lf 17248559265) (lf 1004410480452206634) (lf 17248559265) (lf 17248559265)) (node (lf 16712016103) (lf 882803388063301668) (lf 16712016103) (lf 16712016103)) (lf 3522863)) (node (node (lf 270351) (lf 119860189937736) (lf 270351) (lf 270351)) (node (lf 1663173) (lf 1044957722250641476) (lf 1663173) (lf 1663173)) (node (lf 17248952553) (lf 882803388063350834) (lf 17248952553) (lf 17248952553)) (lf 3342691))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (node (lf 1581201) (lf 76972189581324) (lf 1581201) (lf 1581201)) (node (lf 8120885321) (lf 8560090965708674318344) (lf 8120885321) (lf 8120885321)) (lf 139105067245789)) (node (node (lf 9346855575561) (lf 113260167282716) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916399648939) (lf 105015306240036) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 801722100888141844) (lf 942183) (lf 942183)) (lf 3219847)) (node (node (lf 88520954912905) (lf 105564793733166) (lf 88520954912905) (lf 88520954912905)) (node (lf 12027736550504854511622) (lf 1004418177570586674) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906726091) (lf 945859281344233508) (lf 15906726091) (lf 15906726091)) (lf 3522881)) (node (node (lf 1826967) (lf 138552290541646) (lf 1826967) (lf 1826967)) (node (lf 1062970471896088716) (lf 1044957722384859206) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880243) (lf 9002902918560800620594) (lf 16577880243) (lf 16577880243)) (lf 3506545)))) (node (node (node (node (lf 155655) (lf 3539327) (lf 155655) (lf 155655)) (node (lf 15101075617) (lf 8265123247394833252438) (lf 15101075617) (lf 15101075617)) (node (lf 16174932169) (lf 1062972121699680338) (lf 16174932169) (lf 16174932169)) (node (lf 16712130803) (lf 990900775847247928) (lf 16712130803) (lf 16712130803))) (node (node (lf 1138699) (lf 7379562404179991855128) (lf 1138699) (lf 1138699)) (node (lf 4094058533) (lf 945832893937762316) (lf 4094058533) (lf 4094058533)) (node (lf 8191345281055680184474) (lf 9002893888271801679880) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056863)) (node (node (lf 5570256915) (lf 117659958689846) (lf 5570256915) (lf 5570256915)) (node (lf 8389107741) (lf 122610311200804) (lf 8389107741) (lf 8389107741)) (node (lf 15906709733) (lf 990873288056438804) (lf 15906709733) (lf 15906709733)) (lf 3490065)) (node (node (lf 14698373275) (lf 9150449853951027707962) (lf 14698373275) (lf 14698373275)) (node (lf 4899512329) (lf 122610311200824) (lf 4899512329) (lf 4899512329)) (node (lf 1957999) (lf 882796790993584166) (lf 1957999) (lf 1957999)) (lf 3359055))) (node (node (node (lf 2483134469) (lf 117657408552976) (lf 2483134469) (lf 2483134469)) (node (lf 15570616456) (lf 1004393985495842824) (lf 15570616456) (lf 15570616456)) (node (lf 1522279351986053138) (lf 630578717038575624) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 136905775554793) (lf 1099008059235991608) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15944059559941) (lf 131951596797976) (lf 15944059559941) (lf 15944059559941)) (node (lf 11363716799950966112276) (lf 1004396185324437524) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 123709890977949) (lf 846753699786424332) (lf 123709890977949) (lf 123709890977949)) (lf 2023647)) (node (node (lf 86321931657349) (lf 136352327729216) (lf 86321931657349) (lf 86321931657349)) (node (lf 1581247) (lf 1004410480183771174) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 8707854076080038838292) (lf 16577781959) (lf 16577781959)) (lf 3260709)) (node (node (lf 103914654638221) (lf 136352327729216) (lf 103914654638221) (lf 103914654638221)) (node (lf 1486237360290619402) (lf 1099000917242314812) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 13577380161132323242088) (lf 1044928579018096682) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342685))) (node (node (node (lf 4764917767) (lf 113259361976336) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594819598) (lf 990866691188293640) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 47834326425623) (lf 846751500763168776) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315739) (lf 8707908145663846449220) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301723147) (lf 102265050841116) (lf 5301723147) (lf 5301723147)) (node (lf 8120639543) (lf 1004423673115541524) (lf 8120639543) (lf 8120639543)) (node (lf 1827031) (lf 1098955282677432332) (lf 1827031) (lf 1827031)) (lf 17249050873)) (node (node (lf 12282159239) (lf 2031736) (lf 12282159239) (lf 12282159239)) (node (lf 178125716103172) (lf 1004423674591936554) (lf 178125716103172) (lf 178125716103172)) (node (lf 16712016101) (lf 103358120001572) (lf 16712016101) (lf 16712016101)) (lf 3522871)) (node (node (lf 86441664369572614215221262) (lf 8043744296414825070664) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13624713357) (lf 1098986069003329604) (lf 13624713357) (lf 13624713357)) (node (lf 7852679251) (lf 1044932977064607794) (lf 7852679251) (lf 7852679251)) (lf 3309929))) (node (node (node (lf 9740205143286557491204) (lf 105563317338136) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466419) (lf 860280996711710732) (lf 1466419) (lf 1466419)) (node (lf 6510157849) (lf 891787497708126216) (lf 6510157849) (lf 6510157849)) (lf 141304224719069)) (node (node (lf 1224996691971784712) (lf 131951865233436) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 138001394393259) (lf 105015977410596) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 1044916484390027284) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 84122707067016) (lf 105565330604086) (lf 84122707067016) (lf 84122707067016)) (node (lf 118210990497927) (lf 1044957721042681906) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250187) (lf 1098981670956531748) (lf 16846250187) (lf 16846250187)) (lf 3227973)) (node (node (lf 4362346525) (lf 8855419053356566134862) (lf 4362346525) (lf 4362346525)) (node (lf 12322848423038629232654) (lf 1099000917913403462) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 2007157) (lf 9003074055346641010738) (lf 2007157) (lf 2007157)) (lf 3309941)))) (node (node (node (node (lf 1138821) (lf 7084234350616960499728) (lf 1138821) (lf 1138821)) (node (lf 1324114368627269638) (lf 122605479125012) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1974473) (lf 1062970465587028060) (lf 1974473) (lf 1974473)) (node (lf 16577880279) (lf 990902974870536248) (lf 16577880279) (lf 16577880279))) (node (node (lf 5033517067) (lf 8855301930079440338968) (lf 5033517067) (lf 5033517067)) (node (lf 7852154917) (lf 1044940126306500620) (lf 7852154917) (lf 7852154917)) (node (lf 1810525) (lf 8707908112678497615880) (lf 1810525) (lf 1810525)) (lf 909407)) (node (node (lf 12013707411) (lf 105565599039546) (lf 12013707411) (lf 12013707411)) (node (lf 139100906021021) (lf 129755190755364) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676933) (lf 7231970434992514236436) (lf 15906676933) (lf 15906676933)) (lf 3326229)) (node (node (lf 51129237020685) (lf 9298167921729048674362) (lf 51129237020685) (lf 51129237020685)) (node (lf 110514274869385) (lf 129749620613176) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449731119) (lf 8707709970787567370278) (lf 7449731119) (lf 7449731119)) (lf 3162451))) (node (node (node (lf 4630814725) (lf 136349106503696) (lf 4630814725) (lf 4630814725)) (node (lf 1342130966965346314) (lf 860290892048072712) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 133605092909203) (lf 7305541231908302716936) (lf 133605092909203) (lf 133605092909203)) (node (lf 140754200477940) (lf 8707746011679214305340) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1206980094371930116) (lf 9150548914451132366872) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 93696104730989123407757334) (lf 122605479067668) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980386013) (lf 7453250294686092181516) (lf 16980386013) (lf 16980386013)) (lf 1827007)) (node (node (lf 83572884127876) (lf 123158724870216) (lf 83572884127876) (lf 83572884127876)) (node (lf 1581121) (lf 1004418176765280294) (lf 1581121) (lf 1581121)) (node (lf 66528037642313) (lf 9003074038853966594068) (lf 66528037642313) (lf 66528037642313)) (lf 3309863)) (node (node (lf 121508719730837) (lf 9150666030031676768320) (lf 121508719730837) (lf 121508719730837)) (node (lf 14698537163) (lf 909834883244310596) (lf 14698537163) (lf 14698537163)) (node (lf 16175194349) (lf 7453376411968333201450) (lf 16175194349) (lf 16175194349)) (lf 3473761))) (node (node (node (lf 11208302727) (lf 119856431841296) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 1044957718224109576) (lf 11745419407) (lf 11745419407)) (node (lf 1108007568553951430) (lf 1098953083654012936) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 9003074066341757288518) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956871) (lf 105563585773596) (lf 9731956871) (lf 9731956871)) (node (lf 4362543129) (lf 1062930883168428052) (lf 4362543129) (lf 4362543129)) (node (lf 6510321697) (lf 8560172032700990390284) (lf 6510321697) (lf 6510321697)) (lf 17249018097)) (node (node (lf 1253401) (lf 138552827412566) (lf 1253401) (lf 1253401)) (node (lf 125357748953220) (lf 105015306289202) (lf 125357748953220) (lf 125357748953220)) (node (lf 9150666052579048063176) (lf 115454224302116) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440955)) (node (node (lf 1564833) (lf 9150566955237920948296) (lf 1564833) (lf 1564833)) (node (lf 1613965) (lf 1004413780866187334) (lf 1613965) (lf 1613965)) (node (lf 8255332435) (lf 7305757427780161077298) (lf 8255332435) (lf 8255332435)) (lf 3260781))) (node (node (node (lf 9731907719) (lf 117657945423896) (lf 9731907719) (lf 9731907719)) (node (lf 133603213631667) (lf 105012756152332) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549291054145536024) (lf 1062924286098341896) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 139104664527037)) (node (node (lf 1187983) (lf 9298275991627431346204) (lf 1187983) (lf 1187983)) (node (lf 9224227824150619963546) (lf 122608700391460) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 6936723450620822208532) (lf 1990891) (lf 1990891)) (lf 3211529)) (node (node (lf 1946378259) (lf 9150449851752004452406) (lf 1946378259) (lf 1946378259)) (node (lf 963883583378350214) (lf 105015977410616) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1941613) (lf 1098986069003108388) (lf 1941613) (lf 1941613)) (lf 3162439)) (node (node (lf 6509830169) (lf 131955757547606) (lf 6509830169) (lf 6509830169)) (node (lf 16040714443) (lf 1004423676739420234) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028069) (lf 945859281344233528) (lf 139104933028069) (lf 139104933028069)) (lf 3539321)))) (node (node (node (node (lf 1204363) (lf 9150269686876188377104) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 127558314950719) (lf 15503581351) (lf 15503581351)) (node (lf 16175079625) (lf 1062977068226936936) (lf 16175079625) (lf 16175079625)) (node (lf 16577650871) (lf 990907372917112888) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624254603) (lf 7896107267041817853976) (lf 13624254603) (lf 13624254603)) (node (lf 7852236857) (lf 1098955282677751820) (lf 7852236857) (lf 7852236857)) (node (lf 68725987057693) (lf 666609714423037964) (lf 68725987057693) (lf 68725987057693)) (lf 2105583)) (node (node (lf 12013756563) (lf 136351925076026) (lf 12013756563) (lf 12013756563)) (node (lf 1135012671898730652) (lf 134148203995172) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274535) (lf 8707709960891962720276) (lf 7047274535) (lf 7047274535)) (lf 3490077)) (node (node (lf 85837127663781805736280076) (lf 9298059838636526469184) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15638012101) (lf 882808887433527356) (lf 15638012101) (lf 15638012101)) (node (lf 16040943791) (lf 801734195918815274) (lf 16040943791) (lf 16040943791)) (lf 3211609))) (node (node (node (lf 10000375941) (lf 9150404794865009737744) (lf 10000375941) (lf 10000375941)) (node (lf 129205167022219) (lf 891787499385962504) (lf 129205167022219) (lf 129205167022219)) (node (lf 133055269986450) (lf 666607515399782408) (lf 133055269986450) (lf 133055269986450)) (node (lf 8389615707) (lf 8707854098070271393852) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321394720901) (lf 102265050841116) (lf 86321394720901) (lf 86321394720901)) (node (lf 135801968320663) (lf 1004410478975811604) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135030266232520860) (lf 846753699786588172) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658067553)) (node (node (lf 3691175955) (lf 117661569302606) (lf 3691175955) (lf 3691175955)) (node (lf 11806492703664705601568) (lf 1062972118746890278) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196222757368004680) (lf 846770192460890148) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3309867)) (node (node (lf 8117414157133615939732) (lf 8043708267617806041160) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14698504331) (lf 990899676537126980) (lf 14698504331) (lf 14698504331)) (node (lf 16175177961) (lf 9003001993354556440618) (lf 16175177961) (lf 16175177961)) (lf 3162467))) (node (node (node (lf 11208417415) (lf 9150593946049359642640) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 1098953083654496264) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 801715504221143048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68726792364093) (lf 9003074068540780544074) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892706439) (lf 109961632350236) (lf 13892706439) (lf 13892706439)) (node (lf 11511308769138242404376) (lf 105014500835364) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 843877) (lf 8707854071681992327180) (lf 843877) (lf 843877)) (lf 9482761497348356702400)) (node (node (lf 3825410069) (lf 131956428636256) (lf 3825410069) (lf 3825410069)) (node (lf 43435608825863) (lf 882803389875388466) (lf 43435608825863) (lf 43435608825863)) (node (lf 8255266891) (lf 134148203675684) (lf 8255266891) (lf 8255266891)) (lf 3408193)) (node (node (lf 1564827) (lf 119860592590926) (lf 1564827) (lf 1564827)) (node (lf 15906611397) (lf 990900776048754758) (lf 15906611397) (lf 15906611397)) (node (lf 16846332147) (lf 7305793456577180106802) (lf 16846332147) (lf 16846332147)) (lf 3375473))) (node (node (node (lf 9731907717) (lf 136349643374616) (lf 9731907717) (lf 9731907717)) (node (lf 133053390700723) (lf 882810539720867852) (lf 133053390700723) (lf 133053390700723)) (node (lf 51133398278171) (lf 7453331357280361742344) (lf 51133398278171) (lf 51133398278171)) (lf 9445872513900345131196)) (node (node (lf 10805715085) (lf 113261375242286) (lf 10805715085) (lf 10805715085)) (node (lf 35738222026781) (lf 111063492804644) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 801722101290909716) (lf 7047258181) (lf 7047258181)) (lf 3178765)) (node (node (lf 10537361555) (lf 9150512902146787754038) (lf 10537361555) (lf 10537361555)) (node (lf 1646665) (lf 107758515421240) (lf 1646665) (lf 1646665)) (node (lf 1639378441399517284) (lf 1062977062656868388) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293511)) (node (node (lf 10805813401) (lf 131956025983066) (lf 10805813401) (lf 10805813401)) (node (lf 16040714383) (lf 1062960569982378058) (lf 16040714383) (lf 16040714383)) (node (lf 136355885498596) (lf 1098981670956531768) (lf 136355885498596) (lf 136355885498596)) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 12953329817) (lf 138553498501216) (lf 12953329817) (lf 12953329817)) (node (lf 1974479) (lf 1004423677276291154) (lf 1974479) (lf 1974479)) (node (lf 8121147447) (lf 1044942872669356088) (lf 8121147447) (lf 8121147447))) (node (node (lf 13490069641) (lf 8264961083723387158552) (lf 13490069641) (lf 13490069641)) (node (lf 3825623077) (lf 909832137485139980) (lf 3825623077) (lf 3825623077)) (node (lf 138003542139091) (lf 7305793433487435923464) (lf 138003542139091) (lf 138003542139091)) (lf 1056891)) (node (node (lf 1543675923) (lf 105565330604086) (lf 1543675923) (lf 1543675923)) (node (lf 4362575901) (lf 122609640030244) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 846758097833099284) (lf 7852564549) (lf 7852564549)) (lf 3375377)) (node (node (lf 14698111123) (lf 9150666024534118629430) (lf 14698111123) (lf 14698111123)) (node (lf 4899528713) (lf 122609103093816) (lf 4899528713) (lf 4899528713)) (node (lf 16980517101) (lf 7231925408891845099558) (lf 16980517101) (lf 16980517101)) (lf 3260747))) (node (node (node (lf 2483101701) (lf 109960827043856) (lf 2483101701) (lf 2483101701)) (node (lf 1908903) (lf 105012487553032) (lf 1908903) (lf 1908903)) (node (lf 63228026183699) (lf 1099008059235991647) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121131065) (lf 1098999263142838328) (lf 8121131065) (lf 8121131065))) (node (node (lf 7453250302387237781643) (lf 117657945423896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852236837) (lf 860278798225293332) (lf 7852236837) (lf 7852236837)) (node (lf 1567320846287716380) (lf 8707529812508821061644) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 2056415)) (node (node (lf 1946361877) (lf 117660629778496) (lf 1946361877) (lf 1946361877)) (node (lf 516155) (lf 105014500982822) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 8560181044298291658772) (lf 15638257831) (lf 15638257831)) (lf 3178789)) (node (node (lf 88521223348365) (lf 117660629778496) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 1004418178241675324) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 882798990016839722) (lf 1974385) (lf 1974385)) (lf 3244381))) (node (node (node (lf 1543577607) (lf 7896107262643771342864) (lf 1543577607) (lf 1543577607)) (node (lf 1053944579064422538) (lf 945830694914506760) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7986667603) (lf 9002677715489687502856) (lf 7986667603) (lf 7986667603)) (node (lf 16980599019) (lf 8560181070686570725444) (lf 16980599019) (lf 16980599019))) (node (node (lf 1171471) (lf 123155772080156) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 945837291984273428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 990868890009927692) (lf 778319) (lf 778319)) (lf 8657969249)) (node (node (lf 14429659287) (lf 1785946) (lf 14429659287) (lf 14429659287)) (node (lf 1153027620231151776) (lf 891806191083634730) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257865) (lf 990889780730806308) (lf 15638257865) (lf 15638257865)) (lf 3424565)) (node (node (lf 778273) (lf 123158724870216) (lf 778273) (lf 778273)) (node (lf 1810635) (lf 1062957271447494724) (lf 1810635) (lf 1810635)) (node (lf 1974505) (lf 891810587452309554) (lf 1974505) (lf 1974505)) (lf 3178857))) (node (node (node (lf 40133852274697) (lf 8264843990133075312664) (lf 40133852274697) (lf 40133852274697)) (node (lf 1974465) (lf 122604942032908) (lf 1974465) (lf 1974465)) (node (lf 5839069209) (lf 9002812823478508863496) (lf 5839069209) (lf 5839069209)) (lf 139105067245757)) (node (node (lf 18143082815497) (lf 8265069172313467502620) (lf 18143082815497) (lf 18143082815497)) (node (lf 103916399648923) (lf 122607492284452) (lf 103916399648923) (lf 103916399648923)) (node (lf 942187) (lf 81367618846740) (lf 942187) (lf 942187)) (lf 3227907)) (node (node (lf 720660063086346376) (lf 8855301942174068244526) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 118211393167559) (lf 990889780932476978) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726059) (lf 990895278289027108) (lf 15906726059) (lf 15906726059)) (lf 3547567)) (node (node (lf 8191210140627507527822) (lf 8043744299713359953998) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 1062958376529264710) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 9002920932959310135346) (lf 16846315731) (lf 16846315731)) (lf 3539313)))) (node (node (node (node (lf 155659) (lf 5756068777307456864272) (lf 155659) (lf 155659)) (node (lf 8265006124671490523280) (lf 9150593984532266614870) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13893181585) (lf 1099000918718709842) (lf 13893181585) (lf 13893181585)) (node (lf 16712130791) (lf 1044943972181000248) (lf 16712130791) (lf 16712130791))) (node (node (lf 1006739467) (lf 7600923333064909127704) (lf 1006739467) (lf 1006739467)) (node (lf 4094058517) (lf 1004418175020449804) (lf 4094058517) (lf 4094058517)) (node (lf 9224371956933029675162) (lf 8560181037701221892104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1007735)) (node (node (lf 5570453523) (lf 123157516910646) (lf 5570453523) (lf 5570453523)) (node (lf 11658900736126696767516) (lf 127556167467044) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16443580645) (lf 1044916484390191124) (lf 16443580645) (lf 16443580645)) (lf 3522833)) (node (node (lf 1286173) (lf 109963645616186) (lf 1286173) (lf 1286173)) (node (lf 57729259970569) (lf 127556167467064) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211023) (lf 990883183661088806) (lf 7584211023) (lf 7584211023)) (lf 3457359))) (node (node (node (lf 4630618117) (lf 119856431841296) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 105012487716872) (lf 1400875) (lf 1400875)) (node (lf 1522279352254488594) (lf 630578718380752904) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 141303956283625) (lf 7305793462074738245692) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1206973497100812292) (lf 136349643374616) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1499191) (lf 1004400583371014164) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 882782497342259212) (lf 16980353243) (lf 16980353243)) (lf 2023615)) (node (node (lf 702645114753925252) (lf 138551351017536) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564859) (lf 1004411579695415334) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 9003001981259928535060) (lf 16577781927) (lf 16577781927)) (lf 3309861)) (node (node (lf 121508719763613) (lf 8855446067257749012544) (lf 121508719763613) (lf 121508719763613)) (node (lf 1486246156383641610) (lf 891820491177246788) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1657395039200723052) (lf 1062942977796014122) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 8265069165716397735952) (lf 4765048839) (lf 4765048839)) (node (lf 11745452199) (lf 1004423672310235144) (lf 11745452199) (lf 11745452199)) (node (lf 135804116164807) (lf 882780298319003656) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 9003056050843736145988) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301723143) (lf 8264979100320919928860) (lf 5301723143) (lf 5301723143)) (node (lf 35737953558553) (lf 1044940126843371540) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 7231970430594467725324) (lf 1827023) (lf 1827023)) (lf 17249050865)) (node (node (lf 14429642887) (lf 2064508) (lf 14429642887) (lf 14429642887)) (node (lf 1459221259681832964) (lf 1044940128319766570) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 15638241481) (lf 107756703383588) (lf 15638241481) (lf 15638241481)) (lf 3277113)) (node (node (lf 1319067) (lf 8265105225299742343240) (lf 1319067) (lf 1319067)) (node (lf 15906463885) (lf 1099000917779185732) (lf 15906463885) (lf 15906463885)) (node (lf 7852679219) (lf 1062947375842525234) (lf 7852679219) (lf 7852679219)) (lf 3178861))) (node (node (node (lf 9740205143287027277830) (lf 109961363914776) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3959873587) (lf 765688908842614796) (lf 3959873587) (lf 3959873587)) (node (lf 8120967193) (lf 909801896486043656) (lf 8120967193) (lf 8120967193)) (lf 141304224719037)) (node (node (lf 1224996691971768328) (lf 136349911810076) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 7010609527555859234970) (lf 122608163455012) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 1062930883167944724) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 87971199107208) (lf 8043645207327418089526) (lf 87971199107208) (lf 87971199107208)) (node (lf 127008023109831) (lf 1062972119552196658) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 891820483057057828) (lf 16846250155) (lf 16846250155)) (lf 3260741)) (node (node (lf 6509830173) (lf 9150593980134220103758) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339945998) (lf 945866978798223434) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389599349) (lf 882808885621522488) (lf 8389599349) (lf 8389599349)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 7379382255796850196496) (lf 1204357) (lf 1204357)) (node (lf 1324114369164140550) (lf 122606687084582) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1646737) (lf 1062972122370768988) (lf 1646737) (lf 1646737)) (node (lf 16577880247) (lf 1044946171204288568) (lf 16577880247) (lf 16577880247))) (node (node (lf 9597722763) (lf 9150449835259330035736) (lf 9597722763) (lf 9597722763)) (node (lf 7852154901) (lf 1044912086343999500) (lf 7852154901) (lf 7852154901)) (node (lf 68725987057755) (lf 9003056017858387312648) (lf 68725987057755) (lf 68725987057755)) (lf 115457138689183988937637950)) (node (node (lf 14161191059) (lf 109963645616186) (lf 14161191059) (lf 14161191059)) (node (lf 139101174472861) (lf 129749620613156) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547845) (lf 7453331363877431509012) (lf 16443547845) (lf 16443547845)) (lf 3375389)) (node (node (lf 51131384569877) (lf 9298276008120105762874) (lf 51131384569877) (lf 51131384569877)) (node (lf 15638012103) (lf 129757338239032) (lf 15638012103) (lf 15638012103)) (node (lf 16175194347) (lf 9002857875967457067046) (lf 16175194347) (lf 16175194347)) (lf 3227987))) (node (node (node (lf 9463472261) (lf 138548129792016) (lf 9463472261) (lf 9463472261)) (node (lf 102816082649227) (lf 882810539452432392) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361344659) (lf 9002641686692668473352) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905708437736) (lf 9002893916859104002108) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 86321394720907) (lf 8265123213309972791320) (lf 86321394720907) (lf 86321394720907)) (node (lf 100617327796375) (lf 1004406080929234964) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 7231925394598193938444) (lf 15101304989) (lf 15101304989)) (lf 9445859000902036996286)) (node (node (lf 85771907383428) (lf 136352864600136) (lf 85771907383428) (lf 85771907383428)) (node (lf 11806208975238779568160) (lf 1004423674323501094) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 108807751488355205487820872) (lf 91263223513124) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162411)) (node (node (lf 121508719730829) (lf 9298276011418640646208) (lf 121508719730829) (lf 121508719730829)) (node (lf 15772278987) (lf 1004413780731969604) (lf 15772278987) (lf 15772278987)) (node (lf 16175194345) (lf 8560199070791429079082) (lf 16175194345) (lf 16175194345)) (lf 3490145))) (node (node (node (lf 13355786375) (lf 123154966773776) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 1062954524547579912) (lf 16040452263) (lf 16040452263)) (node (lf 999917328870719638) (lf 765686707202113544) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 8560280153176907939914) (lf 2072701) (lf 2072701))) (node (node (lf 11745222795) (lf 8265006121918684200988) (lf 11745222795) (lf 11745222795)) (node (lf 8120705081) (lf 1062972117538930708) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450695200) (lf 9002893890470824935436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17249018081)) (node (node (lf 13745439023113) (lf 123159932829786) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630279) (lf 122607492333618) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 120952453529636) (lf 1925227) (lf 1925227)) (lf 3277117)) (node (node (lf 1826977) (lf 9150593976835685220424) (lf 1826977) (lf 1826977)) (node (lf 1941725) (lf 945864779774967878) (lf 1941725) (lf 1941725)) (node (lf 7718199347) (lf 8117414167024857743410) (lf 7718199347) (lf 7718199347)) (lf 3309933))) (node (node (node (lf 10268778631) (lf 119856968712216) (lf 10268778631) (lf 10268778631)) (node (lf 133602945163411) (lf 76972189745164) (lf 133602945163411) (lf 133602945163411)) (node (lf 1549304248956272664) (lf 1098953083654176776) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 139104664395965)) (node (node (lf 88520417976457) (lf 100067235512366) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227823600260169882) (lf 108864469516324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 133056612319460) (lf 7231871355800711905300) (lf 133056612319460) (lf 133056612319460)) (lf 3227913)) (node (node (lf 3959660571) (lf 109963377180726) (lf 3959660571) (lf 3959660571)) (node (lf 1035941177416278150) (lf 122608163455032) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 68727060930667) (lf 1044943972181000228) (lf 68727060930667) (lf 68727060930667)) (lf 3211591)) (node (node (lf 4362346513) (lf 136353804124246) (lf 4362346513) (lf 4362346513)) (node (lf 13893197967) (lf 1044946177043005514) (lf 13893197967) (lf 13893197967)) (node (lf 1135043461982863588) (lf 990895278289027128) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3187075)))) (node (node (node (node (lf 80273610948740) (lf 7084252365015470014480) (lf 80273610948740) (lf 80273610948740)) (node (lf 15503646887) (lf 860264503768612872) (lf 15503646887) (lf 15503646887)) (node (lf 15101141137) (lf 1062977062656868447) (lf 15101141137) (lf 15101141137)) (node (lf 9150697582724241866934) (lf 1062964968028782648) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11476787339) (lf 8265042148516679974936) (lf 11476787339) (lf 11476787339)) (node (lf 3825508373) (lf 1099000914021089292) (lf 3825508373) (lf 3825508373)) (node (lf 1567320846489067610) (lf 6936642381429482881036) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 2105567)) (node (node (lf 14161240211) (lf 138550948364346) (lf 14161240211) (lf 14161240211)) (node (lf 1135012671898730652) (lf 134155384815652) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6912794663) (lf 9002857866071852417044) (lf 6912794663) (lf 6912794663)) (lf 3522845)) (node (node (lf 86322065875085) (lf 113262583201856) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490495625) (lf 891816086688284732) (lf 13490495625) (lf 13490495625)) (node (lf 16040911055) (lf 6936777505910978658346) (lf 16040911055) (lf 16040911055)) (lf 3277145))) (node (node (node (lf 13221601413) (lf 102264245534736) (lf 13221601413) (lf 13221601413)) (node (lf 102266259726474) (lf 1004411577682149384) (lf 102266259726474) (lf 102266259726474)) (node (lf 133055538421906) (lf 6936642379230459625480) (lf 133055538421906) (lf 133055538421906)) (node (lf 8255332443) (lf 9003002003250161090620) (lf 8255332443) (lf 8255332443))) (node (node (lf 9731940485) (lf 105563585773596) (lf 9731940485) (lf 9731940485)) (node (lf 855784546461073558) (lf 891794096455729172) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826911) (lf 882782497342423052) (lf 1826911) (lf 1826911)) (lf 8658067521)) (node (node (lf 5838921751) (lf 123159127523406) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705568800) (lf 1098983323579875366) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860028488) (lf 909820588183601188) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3359023)) (node (node (lf 8117414157133615939724) (lf 8265069196502723313736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15772246155) (lf 1004423676336767044) (lf 15772246155) (lf 15772246155)) (node (lf 17248952557) (lf 8707908131370195288106) (lf 17248952557) (lf 17248952557)) (lf 3228003))) (node (node (node (lf 13355901063) (lf 9298167898639304491024) (lf 13355901063) (lf 13355901063)) (node (lf 1581231) (lf 666609717040283660) (lf 1581231) (lf 1581231)) (node (lf 6510272585) (lf 6936777487219280986120) (lf 6510272585) (lf 6510272585)) (node (lf 114852675792889672658288700) (lf 9003056064037875679324) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13892968591) (lf 8043681221830785957916) (lf 13892968591) (lf 13892968591)) (node (lf 1531963) (lf 122606686879780) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 8707908114877520871436) (lf 876645) (lf 876645)) (lf 3162371)) (node (node (lf 31338296188937) (lf 136354475212896) (lf 31338296188937) (lf 31338296188937)) (node (lf 12027736550504854519879) (lf 891810589130145842) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7181262891) (lf 882808885621522468) (lf 7181262891) (lf 7181262891)) (lf 3440961)) (node (node (lf 1826971) (lf 123159127523406) (lf 1826971) (lf 1826971)) (node (lf 14832672909) (lf 1004423676470984774) (lf 14832672909) (lf 14832672909)) (node (lf 16443662547) (lf 8560172053591711318066) (lf 16443662547) (lf 16443662547)) (lf 3441009))) (node (node (node (lf 10268778629) (lf 138548666662936) (lf 10268778629) (lf 10268778629)) (node (lf 133053122240658) (lf 882782499154460684) (lf 133053122240658) (lf 133053122240658)) (node (lf 67626072694859) (lf 8117414143935113560072) (lf 67626072694859) (lf 67626072694859)) (lf 9445872513900345000124)) (node (node (lf 1187981) (lf 1425454) (lf 1187981) (lf 1187981)) (node (lf 68723839311931) (lf 111057050353700) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258149) (lf 6936777493816350752788) (lf 7047258149) (lf 7047258149)) (lf 3195149)) (node (node (lf 10537361547) (lf 119858981978166) (lf 10537361547) (lf 10537361547)) (node (lf 4899528773) (lf 122608700391480) (lf 4899528773) (lf 4899528773)) (node (lf 1639378441600868452) (lf 1099005860212703268) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3342663)) (node (node (lf 10805813393) (lf 136354072559706) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717255) (lf 1062972121162809418) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554908754148) (lf 891820483057057848) (lf 138554908754148) (lf 138554908754148)) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 155653) (lf 155653)) (node (lf 15100813465) (lf 136355548954736) (lf 15100813465) (lf 15100813465)) (node (lf 1695889) (lf 1044950569250971730) (lf 1695889) (lf 1695889)) (node (lf 7986896983) (lf 1062957271447273528) (lf 7986896983) (lf 7986896983))) (node (node (lf 13490135177) (lf 8855256894083166552088) (lf 13490135177) (lf 13490135177)) (node (lf 3825623061) (lf 909804096918732812) (lf 3825623061) (lf 3825623061)) (node (lf 121510733439131) (lf 8560172030501967134728) (lf 121510733439131) (lf 121510733439131)) (lf 1056887)) (node (node (lf 3422724115) (lf 109963377180726) (lf 3422724115) (lf 3422724115)) (node (lf 8389140541) (lf 120959097602084) (lf 8389140541) (lf 8389140541)) (node (lf 7852564517) (lf 882786895388934164) (lf 7852564517) (lf 7852564517)) (lf 3408145)) (node (node (lf 12550627467) (lf 105565599039546) (lf 12550627467) (lf 12550627467)) (node (lf 57729259986953) (lf 122609640030264) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980484325) (lf 9002812839971183280166) (lf 16980484325) (lf 16980484325)) (lf 3293515))) (node (node (node (lf 4630585349) (lf 113259361976336) (lf 4630585349) (lf 4630585349)) (node (lf 15637733513) (lf 74773166325768) (lf 15637733513) (lf 15637733513)) (node (lf 1522279352254513235) (lf 1099008066416705644) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 8121032761) (lf 1062977062656868408) (lf 8121032761) (lf 8121032761))) (node (node (lf 1155085) (lf 119856968712216) (lf 1155085) (lf 1155085)) (node (lf 7852236821) (lf 747678908379611156) (lf 7852236821) (lf 7852236821)) (node (lf 15101305051) (lf 9002677717688710758412) (lf 15101305051) (lf 15101305051)) (lf 2056383)) (node (node (lf 10182728842672787832836) (lf 123158187999296) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516151) (lf 122606687027238) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 8560199058696801173524) (lf 16040911047) (lf 16040911047)) (lf 3195173)) (node (node (lf 103914654638229) (lf 119859653066816) (lf 103914654638229) (lf 103914654638229)) (node (lf 58829979639883) (lf 990895278490615868) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856946281) (lf 891806189405798442) (lf 62129856946281) (lf 62129856946281)) (lf 3277149))) (node (node (node (lf 2617319431) (lf 8265042144118633463824) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 1004418174752014344) (lf 1433647) (lf 1433647)) (node (lf 5839151127) (lf 801715503818375176) (lf 5839151127) (lf 5839151127)) (node (lf 16980599003) (lf 8707755023276515573828) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154255887) (lf 138548935098396) (lf 3154255887) (lf 3154255887)) (node (lf 4362543159) (lf 1004418175557320724) (lf 4362543159) (lf 4362543159)) (node (lf 1843423) (lf 1044912086343680012) (lf 1843423) (lf 1843423)) (lf 8657969217)) (node (node (lf 12282159251) (lf 1835104) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 909820589593149482) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 1044932977064558628) (lf 136905372803301) (lf 136905372803301)) (lf 3359031)) (node (node (lf 221207) (lf 136352864600136) (lf 221207) (lf 221207)) (node (lf 1941707) (lf 1062972120760156228) (lf 1941707) (lf 1941707)) (node (lf 2105585) (lf 945853783786061874) (lf 2105585) (lf 2105585)) (lf 3211625))) (node (node (node (lf 9739988966106397196292) (lf 95667712540696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1974417) (lf 747674510333100044) (lf 1974417) (lf 1974417)) (node (lf 8120885273) (lf 846751500763332616) (lf 8120885273) (lf 8120885273)) (lf 139105067180221)) (node (node (lf 1224988445433233416) (lf 117658213859356) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 138001394393267) (lf 12818251812) (lf 138001394393267) (lf 138001394393267)) (node (lf 1594336947366314084) (lf 846758097832935444) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3260675)) (node (node (lf 720660063086346376) (lf 7379562420672666271798) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 113812943986823) (lf 1004423675128807474) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943819) (lf 1044938474622779428) (lf 16040943819) (lf 16040943819)) (lf 3178821)) (node (node (lf 2214830105) (lf 8265105228598277226574) (lf 2214830105) (lf 2214830105)) (node (lf 61028197556295) (lf 1062958370959122502) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 9003001997752602951730) (lf 16846315699) (lf 16846315699)) (lf 3539315)))) (node (node (node (node (lf 1161938600137375748) (lf 83572547584016) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 160535408844804) (lf 9150593986731289870426) (lf 160535408844804) (lf 160535408844804)) (node (lf 16175079631) (lf 1044956072647655516) (lf 16175079631) (lf 16175079631)) (node (lf 16712130775) (lf 1062958370958917688) (lf 16712130775) (lf 16712130775))) (node (node (lf 2885787659) (lf 105563317338136) (lf 2885787659) (lf 2885787659)) (node (lf 7852236851) (lf 990868890211549196) (lf 7852236851) (lf 7852236851)) (node (lf 9224371956933029609626) (lf 8707754990291166740488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1007711)) (node (node (lf 10134659219) (lf 131953610063926) (lf 10134659219) (lf 10134659219)) (node (lf 106115557187741) (lf 127550328922148) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638241477) (lf 1062930883168108564) (lf 15638241477) (lf 15638241477)) (lf 3178773)) (node (node (lf 51129505521677) (lf 8265069188806141919290) (lf 51129505521677) (lf 51129505521677)) (node (lf 7047028745) (lf 127558314950712) (lf 7047028745) (lf 7047028745)) (node (lf 7584210991) (lf 1062940778772758566) (lf 7584210991) (lf 7584210991)) (lf 3490127))) (node (node (node (lf 2483200005) (lf 123154966773776) (lf 2483200005) (lf 2483200005)) (node (lf 1342130966965370923) (lf 74773166489608) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 12470512453668972421138) (lf 6936606350433440595976) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 1153058410315284712) (lf 7748515319844572790844) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1206980094371930122) (lf 138548666662936) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 31339772796967) (lf 105013293023252) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853149) (lf 1044912086343516172) (lf 14832853149) (lf 14832853149)) (lf 1958111)) (node (node (lf 702645114753925252) (lf 1638472) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564855) (lf 909818390569893926) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 8707908119275567382548) (lf 15503777959) (lf 15503777959)) (lf 3326245)) (node (node (lf 103914386137229) (lf 9150593972437638709312) (lf 103914386137229) (lf 103914386137229)) (node (lf 1486246157188947978) (lf 891820484734795844) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1657395039200723048) (lf 7453367404769078444074) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3375457))) (node (node (node (lf 9597689991) (lf 9150512881256066826256) (lf 9597689991) (lf 9597689991)) (node (lf 11745452175) (lf 1044940126038065160) (lf 11745452175) (lf 11745452175)) (node (lf 118211661586583) (lf 891787497707962376) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 9003074065242245660740) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 9150422815860589019164) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023607) (lf 1044916484390510612) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 8560136003903971360780) (lf 1843297) (lf 1843297)) (lf 17249050849)) (node (node (lf 14429905047) (lf 123159664394326) (lf 14429905047) (lf 14429905047)) (node (lf 1459221259681832964) (lf 1044957720505810986) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 16712081641) (lf 108856349229092) (lf 16712081641) (lf 16712081641)) (lf 3359035)) (node (node (lf 1319063) (lf 9150548940839411433544) (lf 1319063) (lf 1319063)) (node (lf 1810629) (lf 909835989198389318) (lf 1810629) (lf 1810629)) (node (lf 7986896979) (lf 1098976173398360114) (lf 7986896979) (lf 7986896979)) (lf 3195245))) (node (node (node (lf 9740205143287027277828) (lf 113259898847256) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7718002739) (lf 860285394758287372) (lf 7718002739) (lf 7718002739)) (node (lf 8120770585) (lf 990866690986672136) (lf 8120770585) (lf 8120770585)) (lf 141304224653501)) (node (node (lf 9731956877) (lf 138548935098396) (lf 9731956877) (lf 9731956877)) (node (lf 9224227824150620029098) (lf 107764957872164) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 1098959680723779604) (lf 1925351) (lf 1925351)) (lf 3326211)) (node (node (lf 87971199090824) (lf 8265006136212335362102) (lf 87971199090824) (lf 87971199090824)) (node (lf 118211393151111) (lf 1098983324385181746) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 1044942872669356068) (lf 15772246187) (lf 15772246187)) (lf 3293509)) (node (node (lf 2214797329) (lf 119861129461846) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339913230) (lf 1004418179181199434) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250681444) (lf 891816085010481208) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 83572547584016) (lf 1138823) (lf 1138823)) (node (lf 12282355879) (lf 122608834625599) (lf 12282355879) (lf 12282355879)) (node (lf 1974497) (lf 1098999263142862940) (lf 1974497) (lf 1974497)) (node (lf 16577781975) (lf 1062960569982206008) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403029131) (lf 7600959361861928157208) (lf 10403029131) (lf 10403029131)) (node (lf 4094107685) (lf 1044957718492545036) (lf 4094107685) (lf 4094107685)) (node (lf 53332555816989) (lf 9003074032256896827400) (lf 53332555816989) (lf 53332555816989)) (lf 2105595)) (node (node (lf 12013723795) (lf 1523770) (lf 12013723795) (lf 12013723795)) (node (lf 105565801365660) (lf 129757338239012) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892455) (lf 8117414150532183326740) (lf 1892455) (lf 1892455)) (lf 3391773)) (node (node (lf 51131384569869) (lf 109964048269376) (lf 51131384569869) (lf 51131384569869)) (node (lf 13490512009) (lf 134153237332024) (lf 13490512009) (lf 13490512009)) (node (lf 16175194343) (lf 7305793449980110340134) (lf 16175194343) (lf 16175194343)) (lf 3277139))) (node (node (node (lf 10000343173) (lf 7084369458605781860368) (lf 10000343173) (lf 10000343173)) (node (lf 129205167055019) (lf 882780300131205128) (lf 129205167055019) (lf 129205167055019)) (node (lf 133055538446547) (lf 666607514057605128) (lf 133055538446547) (lf 133055538446547)) (node (lf 140754200477928) (lf 8560181066288524214332) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 9731940491) (lf 9150593950447406153752) (lf 9731940491) (lf 9731940491)) (node (lf 135801968418983) (lf 882810540257738772) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218653) (lf 8560090967907697573900) (lf 139103322218653) (lf 139103322218653)) (lf 2105473)) (node (node (lf 85772108734596) (lf 138551887888456) (lf 85772108734596) (lf 85772108734596)) (node (lf 11806492703664705601592) (lf 1044926379995160614) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860044900) (lf 846767993437601828) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195179)) (node (node (lf 6936696433977169445004) (lf 113263120072776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13893197963) (lf 945863680263340100) (lf 13893197963) (lf 13893197963)) (node (lf 1974511) (lf 8707773023381373927466) (lf 1974511) (lf 1974511)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 136349106503696) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 1062924286098661384) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553951382) (lf 7453250292487068925960) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329366109) (lf 8707908148962381332554) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892706443) (lf 9150449837458353291292) (lf 13892706443) (lf 13892706443)) (node (lf 8120639513) (lf 1098983322371915796) (lf 8120639513) (lf 8120639513)) (node (lf 17248821409) (lf 9002902897670079692812) (lf 17248821409) (lf 17248821409)) (lf 17249018049)) (node (node (lf 31337759285257) (lf 136354072559706) (lf 31337759285257) (lf 31337759285257)) (node (lf 47834058006599) (lf 1004406082942500914) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742795) (lf 127550328602660) (lf 7315742795) (lf 7315742795)) (lf 3350935)) (node (node (lf 1269911) (lf 9298167929425630068808) (lf 1269911) (lf 1269911)) (node (lf 1810573) (lf 1004418178912763974) (lf 1810573) (lf 1810573)) (node (lf 111830139851395719213236274) (lf 8707709977384637136946) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3342701))) (node (node (node (lf 110511187370119) (lf 123155503644696) (lf 110511187370119) (lf 110511187370119)) (node (lf 133603213598867) (lf 122604942196748) (lf 133603213598867) (lf 133603213598867)) (node (lf 1794139) (lf 7231970428395444469768) (lf 1794139) (lf 1794139)) (lf 139104127525053)) (node (node (lf 9731940489) (lf 105564793733166) (lf 9731940489) (lf 9731940489)) (node (lf 1548349) (lf 108858027065380) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 9002758786880050085908) (lf 7315726437) (lf 7315726437)) (lf 3293449)) (node (node (lf 6107144219) (lf 9150485880549023481910) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575462789254) (lf 107756703440952) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1639371844329750628) (lf 1044956066809085988) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3227975)) (node (node (lf 6509830161) (lf 138552827412566) (lf 6509830161) (lf 6509830161)) (node (lf 16040714439) (lf 1044946171204460618) (lf 16040714439) (lf 16040714439)) (node (lf 1135043461982863588) (lf 1044938474622779448) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 85771570872336) (lf 1089541) (lf 1089541)) (node (lf 15503515783) (lf 630578720997998600) (lf 15503515783) (lf 15503515783)) (node (lf 1080987069697294480) (lf 1062977070374420584) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2039929) (lf 1098993765584617528) (lf 2039929) (lf 2039929))) (node (node (lf 13624270987) (lf 9150485864056349065240) (lf 13624270987) (lf 13624270987)) (node (lf 7852204069) (lf 105013292859412) (lf 7852204069) (lf 7852204069)) (node (lf 1567305453124927516) (lf 7231790286609372577804) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 2105535)) (node (node (lf 14161436819) (lf 109964048269376) (lf 14161436819) (lf 14161436819)) (node (lf 138551150198940) (lf 1004396186532397094) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040927463) (lf 7305793440084505690132) (lf 16040927463) (lf 16040927463)) (lf 3359007)) (node (node (lf 103914386186389) (lf 8043708263219759530048) (lf 103914386186389) (lf 103914386186389)) (node (lf 128106595131529) (lf 1004411581171810364) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911023) (lf 7453286339975785627690) (lf 16040911023) (lf 16040911023)) (lf 3342681))) (node (node (node (lf 13221666949) (lf 105562780467216) (lf 13221666949) (lf 13221666949)) (node (lf 128655344124075) (lf 909832137216704520) (lf 128655344124075) (lf 128655344124075)) (node (lf 1089990970954113170) (lf 7231790284410349322248) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8255332411) (lf 8707908141265799938108) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537279629) (lf 109961632350236) (lf 10537279629) (lf 10537279629)) (node (lf 1107989974220161190) (lf 1004411578487455764) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 794719) (lf 891789696731381772) (lf 794719) (lf 794719)) (lf 8658034801)) (node (node (lf 10268893331) (lf 136353267253326) (lf 10268893331) (lf 10268893331)) (node (lf 12953559201) (lf 1099000915765919782) (lf 12953559201) (lf 12953559201)) (node (lf 136905372803303) (lf 97860293378084) (lf 136905372803303) (lf 136905372803303)) (lf 3408175)) (node (node (lf 8117414155484147122316) (lf 9150512912042392404040) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129207314800843) (lf 1044942878508122180) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952557) (lf 9003074050948594499626) (lf 17248952557) (lf 17248952557)) (lf 3260771))) (node (node (node (lf 13356032135) (lf 9298275985030361579536) (lf 13356032135) (lf 13356032135)) (node (lf 1433745) (lf 1004384090159480844) (lf 1433745) (lf 1433745)) (node (lf 8120967255) (lf 7231925392399170682888) (lf 8120967255) (lf 8120967255)) (node (lf 114852675792889672121417788) (lf 9003074085033454960744) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7600842263877932630150) (lf 8265042150715703230492) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33539064487979) (lf 105014769303588) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 9003056020057410568204) (lf 942181) (lf 942181)) (lf 3187075)) (node (node (lf 3825410057) (lf 138553498501216) (lf 3825410057) (lf 3825410057)) (node (lf 12027664488512367419398) (lf 1004411580500721714) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16040960235) (lf 891816085010481188) (lf 16040960235) (lf 16040960235)) (lf 3473729)) (node (node (lf 1237135) (lf 131955220676686) (lf 1237135) (lf 1237135)) (node (lf 15906414733) (lf 1044943978019749958) (lf 15906414733) (lf 15906414733)) (node (lf 16443662515) (lf 9002893911361545863218) (lf 16443662515) (lf 16443662515)) (lf 3457393))) (node (node (node (lf 110511187370117) (lf 7084369463003828371480) (lf 110511187370117) (lf 110511187370117)) (node (lf 133053390676114) (lf 891817738975625228) (lf 133053390676114) (lf 133053390676114)) (node (lf 50033349713947) (lf 8560136001704948105224) (lf 50033349713947) (lf 50033349713947)) (lf 9445872513899808129212)) (node (node (lf 1187977) (lf 117659421818926) (lf 1187977) (lf 1187977)) (node (lf 4094124061) (lf 122609103093796) (lf 4094124061) (lf 4094124061)) (node (lf 7852630117) (lf 7231925398996240449556) (lf 7852630117) (lf 7852630117)) (lf 3244301)) (node (node (lf 12550643867) (lf 123157516910646) (lf 12550643867) (lf 12550643867)) (node (lf 57729259987013) (lf 108858027065400) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104396091627) (lf 1099008059235991588) (lf 139104396091627) (lf 139104396091627)) (lf 3162443)) (node (node (lf 12953329821) (lf 138553095848026) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092016033906830) (lf 1098989367538212938) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138555110105316) (lf 909834881834975288) (lf 138555110105316) (lf 138555110105316)) (lf 3506557))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 15100813457) (lf 138555109113976) (lf 15100813457) (lf 15100813457)) (node (lf 15101190345) (lf 1044957723190165586) (lf 15101190345) (lf 15101190345)) (node (lf 7986667575) (lf 1098986069003108408) (lf 7986667575) (lf 7986667575))) (node (node (lf 7379382255801213173892) (lf 9150404799263056248856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7852204083) (lf 1004413776973873164) (lf 7852204083) (lf 7852204083)) (node (lf 9224371956933029675210) (lf 8707745983091911983112) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056879)) (node (node (lf 5570207763) (lf 1490998) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311901) (lf 120952655151140) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778560549) (lf 909808493555810324) (lf 6778560549) (lf 6778560549)) (lf 3457297)) (node (node (lf 14698111115) (lf 8265006138411358617658) (lf 14698111115) (lf 14698111115)) (node (lf 7047028805) (lf 120952453587000) (lf 7047028805) (lf 7047028805)) (node (lf 1135039063399416036) (lf 846767993437749286) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342667))) (node (node (node (lf 1409392645) (lf 1179664) (lf 1409392645) (lf 1409392645)) (node (lf 1908873) (lf 122604673597448) (lf 1908873) (lf 1908873)) (node (lf 1522266157846519826) (lf 5460866824533992112136) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 113643749955258445950943288) (lf 1099005860212703288) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15944059559947) (lf 123155503644696) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852040213) (lf 1004393986301149204) (lf 7852040213) (lf 7852040213)) (node (lf 139103322218715) (lf 76969572335628) (lf 139103322218715) (lf 139103322218715)) (lf 2023663)) (node (node (lf 86321931657363) (lf 131954281152576) (lf 86321931657363) (lf 86321931657363)) (node (lf 516143) (lf 882796792805621798) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 9002920916466635718676) (lf 16040911015) (lf 16040911015)) (lf 3227941)) (node (node (lf 121506840682645) (lf 123158187999296) (lf 121506840682645) (lf 121506840682645)) (node (lf 1486246157188972619) (lf 1044957721713770556) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 70926084186217) (lf 909820588183715882) (lf 70926084186217) (lf 70926084186217)) (lf 3293533))) (node (node (node (lf 4764803079) (lf 9150485859658302554128) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 990896930509520904) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426781003847) (lf 74770549080072) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980598971) (lf 9002902928456405270596) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301739535) (lf 100066027552796) (lf 5301739535) (lf 5301739535)) (node (lf 3825655833) (lf 990873288258060308) (lf 3825655833) (lf 3825655833)) (node (lf 1827035) (lf 1062926485121597452) (lf 1827035) (lf 1827035)) (lf 8657838145)) (node (node (lf 14429642899) (lf 1966192) (lf 14429642899) (lf 14429642899)) (node (lf 178127595176005) (lf 990885382885965866) (lf 178127595176005) (lf 178127595176005)) (node (lf 136904835899593) (lf 1098976173398310948) (lf 136904835899593) (lf 136904835899593)) (lf 3424567)) (node (node (lf 778267) (lf 138551887888456) (lf 778267) (lf 778267)) (node (lf 1663117) (lf 1098986074036666436) (lf 1663117) (lf 1663117)) (node (lf 1990771) (lf 990889780730855474) (lf 1990771) (lf 1990771)) (lf 3228009))) (node (node (node (lf 9740205138888510980100) (lf 100065759117336) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131954281660560) (lf 1004393985764278284) (lf 131954281660560) (lf 131954281660560)) (node (lf 8120967241) (lf 882780298319167496) (lf 8120967241) (lf 8120967241)) (lf 141304224719085)) (node (node (lf 1224996691971784716) (lf 123155772080156) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 103916399583387) (lf 14965735460) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 882786895388770324) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 87971199107220) (lf 7600923349557583544374) (lf 87971199107220) (lf 87971199107220)) (node (lf 127008023060679) (lf 1044940128856637490) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943787) (lf 1062952873400696868) (lf 16040943787) (lf 16040943787)) (lf 3195205)) (node (node (lf 2214830097) (lf 8265123242996786741326) (lf 2214830097) (lf 2214830097)) (node (lf 43435743043599) (lf 1062972120894373958) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 9003056040948131495986) (lf 16309182643) (lf 16309182643)) (lf 3277173)))) (node (node (node (node (lf 1106053) (lf 6715299469142098378768) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 9150666047623862812768) (lf 1368103) (lf 1368103)) (node (lf 1843401) (lf 1044957723861254236) (lf 1843401) (lf 1843401)) (node (lf 16712130743) (lf 1098987168514752568) (lf 16712130743) (lf 16712130743))) (node (node (lf 5033271307) (lf 8265006119719660945432) (lf 5033271307) (lf 5033271307)) (node (lf 3422855189) (lf 1004423672578670604) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956382669815962) (lf 9002902895471056437256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 974959)) (node (node (lf 10403094675) (lf 136351656640566) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472891) (lf 127558314950692) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443613413) (lf 1098959680723943444) (lf 16443613413) (lf 16443613413)) (lf 3277077)) (node (node (lf 33537050976269) (lf 119859250413626) (lf 33537050976269) (lf 33537050976269)) (node (lf 13490512069) (lf 129755190755384) (lf 13490512069) (lf 13490512069)) (node (lf 7449960495) (lf 7231970444888118886438) (lf 7449960495) (lf 7449960495)) (lf 3539279))) (node (node (node (lf 4630683653) (lf 131951059927056) (lf 4630683653) (lf 4630683653)) (node (lf 1342130966160039946) (lf 122604673761288) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 133605361377491) (lf 7231754255613330292744) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410315284712) (lf 8560172059089269456956) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1206980094170578948) (lf 8265105198911463276568) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 93696104730989123407855638) (lf 81370236256276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 747674507715854348) (lf 139103053766813) (lf 139103053766813)) (lf 1958079)) (node (node (lf 85772108734610) (lf 119860189937736) (lf 85772108734610) (lf 85772108734610)) (node (lf 1564847) (lf 1004413778718703654) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 9003056024455457079316) (lf 1908841) (lf 1908841)) (lf 3162407)) (node (node (lf 121506572181645) (lf 9298167925027583557696) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328519692063694858) (lf 1004411581708681284) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 132507192107241) (lf 8560172049193664806954) (lf 132507192107241) (lf 132507192107241)) (lf 3408225))) (node (node (node (lf 10134560903) (lf 117657408552976) (lf 10134560903) (lf 10134560903)) (node (lf 16040452267) (lf 1044909887320743944) (lf 16040452267) (lf 16040452267)) (node (lf 135804116066455) (lf 1044909887320260616) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 8707908146763358076998) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956875) (lf 7379562406379015110684) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136281) (lf 1044957719029415956) (lf 66524279136281) (lf 66524279136281)) (node (lf 8657838173) (lf 8707709956493916209164) (lf 8657838173) (lf 8657838173)) (lf 17249050817)) (node (node (lf 7896026202252887867526) (lf 136353804124246) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 178127595151364) (lf 1062972119015325738) (lf 178127595151364) (lf 178127595151364)) (node (lf 16712016073) (lf 111055640920100) (lf 16712016073) (lf 16712016073)) (lf 3391803)) (node (node (lf 1319055) (lf 8265123239698251857992) (lf 1319055) (lf 1319055)) (node (lf 1941701) (lf 909835982755938374) (lf 1941701) (lf 1941701)) (node (lf 7986896947) (lf 7231970451485188653106) (lf 7986896947) (lf 7986896947)) (lf 3244397))) (node (node (node (lf 84122371432583) (lf 1245208) (lf 84122371432583) (lf 84122371432583)) (node (lf 102816619585683) (lf 801717705861644300) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549304248956272712) (lf 1044909887320424456) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 139104664527069)) (node (node (lf 9731956873) (lf 9298167905236374257692) (lf 9731956873) (lf 9731956873)) (node (lf 9224227824150620029082) (lf 107758515421220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 6567788569145960087572) (lf 1990887) (lf 1990887)) (lf 3178761)) (node (node (lf 1269787) (lf 8855301946572114755638) (lf 1269787) (lf 1269787)) (node (lf 1035945575865450695) (lf 1099000916571226162) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9224444023324234301610) (lf 1062957271447273508) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342661)) (node (node (lf 4362346521) (lf 123159664394326) (lf 4362346521) (lf 4362346521)) (node (lf 13893198023) (lf 990902975072010314) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028083) (lf 909830483788398648) (lf 139104933028083) (lf 139104933028083)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 8264825971336519286800) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 122609103093823) (lf 11745419399) (lf 11745419399)) (node (lf 1843345) (lf 1099000919389798492) (lf 1843345) (lf 1843345)) (node (lf 16577781943) (lf 1098989367538040888) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476770955) (lf 109961363914776) (lf 11476770955) (lf 11476770955)) (node (lf 4094107669) (lf 1062926485121916940) (lf 4094107669) (lf 4094107669)) (node (lf 68725718605853) (lf 666609713080860684) (lf 68725718605853) (lf 68725718605853)) (lf 2105591)) (node (node (lf 14161207443) (lf 123157785346106) (lf 14161207443) (lf 14161207443)) (node (lf 138551351550138) (lf 134153237332004) (lf 138551351550138) (lf 138551351550138)) (node (lf 7047274567) (lf 8560136008302017871892) (lf 7047274567) (lf 7047274567)) (lf 3473693)) (node (node (lf 85837127663781805736280084) (lf 9150485886046581620800) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 128106595147913) (lf 134155384815672) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943823) (lf 9003074048749571244070) (lf 16040943823) (lf 16040943823)) (lf 3178841))) (node (node (node (lf 13221568645) (lf 100065222246416) (lf 13221568645) (lf 13221568645)) (node (lf 129204361715851) (lf 891817738707189768) (lf 129204361715851) (lf 129204361715851)) (node (lf 119861130453138) (lf 6567707497755597504520) (lf 119861130453138) (lf 119861130453138)) (node (lf 140754200461544) (lf 8560199080687033729084) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10537246859) (lf 9150666008041444212760) (lf 10537246859) (lf 10537246859)) (node (lf 135801968418967) (lf 882786897200971796) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980353181) (lf 9002812825677532119052) (lf 16980353181) (lf 16980353181)) (lf 8658067569)) (node (node (lf 3691192343) (lf 1687630) (lf 3691192343) (lf 3691192343)) (node (lf 96718788228421268288241696) (lf 1044957720237375526) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040712) (lf 93462246801444) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244331)) (node (node (lf 8117288054694580748428) (lf 7896134315027861192776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15772377291) (lf 1004418178778546244) (lf 15772377291) (lf 15772377291)) (node (lf 16175177961) (lf 9002920928561263624234) (lf 16175177961) (lf 16175177961)) (lf 3539297))) (node (node (node (lf 13355835527) (lf 9150566924451595370512) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 1062972116733624328) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553853078) (lf 8560054936911655288840) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329366077) (lf 9003056054142271029322) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745222791) (lf 7600959364060951412764) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023577) (lf 1099000914557960212) (lf 66524816023577) (lf 66524816023577)) (node (lf 1153045214564941984) (lf 8560199054298754662412) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17248821441)) (node (node (lf 1677893641) (lf 138553095848026) (lf 1677893641) (lf 1677893641)) (node (lf 56630151028807) (lf 882810542271004722) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315742763) (lf 129749620293668) (lf 7315742763) (lf 7315742763)) (lf 3375425)) (node (node (lf 1269903) (lf 117661569302606) (lf 1269903) (lf 1269903)) (node (lf 1941645) (lf 990900782491205702) (lf 1941645) (lf 1941645)) (node (lf 16577896691) (lf 9002857882564526833714) (lf 16577896691) (lf 16577896691)) (lf 3285391))) (node (node (node (lf 13490004103) (lf 131951596797976) (lf 13490004103) (lf 13490004103)) (node (lf 102266796662930) (lf 846753702135431180) (lf 102266796662930) (lf 102266796662930)) (node (lf 51133398278219) (lf 7305757404690416893960) (lf 51133398278219) (lf 51133398278219)) (lf 9445872513900345131228)) (node (node (lf 9731940489) (lf 109962840309806) (lf 9731940489) (lf 9731940489)) (node (lf 4362575931) (lf 122608834625572) (lf 4362575931) (lf 4362575931)) (node (lf 7852597349) (lf 7453250299084138692628) (lf 7852597349) (lf 7852597349)) (lf 3326217)) (node (node (lf 6107389979) (lf 8265069186607118663734) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575865442438) (lf 107764957872184) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1639378441600868458) (lf 1098999263142838308) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3260743)) (node (node (lf 6510092321) (lf 123159932829786) (lf 6510092321) (lf 6510092321)) (node (lf 13893165199) (lf 1044957722653294666) (lf 13893165199) (lf 13893165199)) (node (lf 138555110105330) (lf 1062952873400696888) (lf 138555110105330) (lf 138555110105330)) (lf 3391869)))) (node (node (node (node (lf 872488965) (lf 8264843985735028801552) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 666607518017028104) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50033618214931) (lf 1099005865245966440) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926621122665) (lf 1044956066809086008) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11476885643) (lf 113259898847256) (lf 11476885643) (lf 11476885643)) (node (lf 7852204053) (lf 81370236092436) (lf 7852204053) (lf 7852204053)) (node (lf 12839492374438441861148) (lf 7305577262904345001996) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2056439)) (node (node (lf 1220629) (lf 113262583201856) (lf 1220629) (lf 1220629)) (node (lf 138551351550108) (lf 860285396503117862) (lf 138551351550108) (lf 138551351550108)) (node (lf 16577798375) (lf 8560172037099036901396) (lf 16577798375) (lf 16577798375)) (lf 3490079)) (node (node (lf 121506572230805) (lf 8265069192104676802624) (lf 121506572230805) (lf 121506572230805)) (node (lf 15638012041) (lf 909830485197799484) (lf 15638012041) (lf 15638012041)) (node (lf 16040714415) (lf 9002812842170206535722) (lf 16040714415) (lf 16040714415)) (lf 3359067))) (node (node (node (lf 882786900221427845) (lf 8265006115321614434320) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 128654538793098) (lf 909801897895477256) (lf 128654538793098) (lf 128654538793098)) (node (lf 1761367) (lf 7305577260705321746440) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 9003056046445689634876) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537246853) (lf 1277980) (lf 10537246853) (lf 10537246853)) (node (lf 1107989974220161174) (lf 909808494965243924) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778331) (lf 909804095509299212) (lf 778331) (lf 778331)) (lf 8658034785)) (node (node (lf 10268893319) (lf 138552290541646) (lf 10268893319) (lf 10268893319)) (node (lf 17248559293) (lf 882798991828877354) (lf 17248559293) (lf 17248559293)) (node (lf 136904835915977) (lf 846774590507466788) (lf 136904835915977) (lf 136904835915977)) (lf 3506479)) (node (node (lf 8117414157133615890572) (lf 117661166649416) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1053962173398212746) (lf 1044942872669577284) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1974509) (lf 846774590507515954) (lf 1974509) (lf 1974509)) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 7084252369413516525592) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1974447) (lf 105012755988492) (lf 1974447) (lf 1974447)) (node (lf 6510272537) (lf 7305712368694143107080) (lf 6510272537) (lf 6510272537)) (lf 139105067245805)) (node (node (lf 1187857) (lf 9298059818845317169180) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665754) (lf 122606955348004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 9003074034455920082956) (lf 876647) (lf 876647)) (lf 3195139)) (node (node (lf 84122774184073) (lf 138555109113976) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027736550504451858438) (lf 1004413779524010034) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16846266603) (lf 909830483788398628) (lf 16846266603) (lf 16846266603)) (lf 3506497)) (node (node (lf 1564823) (lf 136353267253326) (lf 1564823) (lf 1564823)) (node (lf 15906611341) (lf 1044943972181205062) (lf 15906611341) (lf 15906611341)) (node (lf 16577880275) (lf 8560181060790966075442) (lf 16577880275) (lf 16577880275)) (lf 3482023))) (node (node (node (lf 13490004101) (lf 7379517368183718068248) (lf 13490004101) (lf 13490004101)) (node (lf 1089973376620322962) (lf 891789698409218060) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104576584825608357357961242) (lf 8707709954294892953608) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9335178535360133824700)) (node (node (lf 1319057) (lf 123156980039726) (lf 1319057) (lf 1319057)) (node (lf 8389107771) (lf 115461539381284) (lf 8389107771) (lf 8389107771)) (node (lf 7315693637) (lf 8560090972305744085012) (lf 7315693637) (lf 7315693637)) (lf 3293453)) (node (node (lf 14698127515) (lf 8855446061760190873654) (lf 14698127515) (lf 14698127515)) (node (lf 40136939708425) (lf 122608834625592) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484331) (lf 7453250308979743342630) (lf 16980484331) (lf 16980484331)) (lf 3195211)) (node (node (lf 15100813469) (lf 131956428636256) (lf 15100813469) (lf 15100813469)) (node (lf 1695945) (lf 1099000918181838922) (lf 1695945) (lf 1695945)) (node (lf 8121147507) (lf 945863679390810168) (lf 8121147507) (lf 8121147507)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p27001 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba23d3c7ab0f4d1bfe3d586fe8fbb1f7c3ee478b8fbe1e2a3a1c7ef0e851f963fc87f68e9f1fe43a747bd90061ef2376c8030dd91e7e401879e8f13200c3c4474d90061d323a2c8030e891f5e3eb87e68f4b1f5c3d2479b8fae1e6a3a9c7d70ea51d2e3eb874a8f471fac3d147818fd61e0237ec7eb0df91e663fa87988f731fcc3dc46db8fe61b6a3c8c7f30f211a4e40286928f83202434947bf900e1a4a3dec8010d2517563f285d489cb1ef427247bb8f7613923dcc7b909c91c863e084e48e3f1efc27241c98e3e072238ec72103911bb638e81c8801b1bb400646e98dd20032372c6e500191b8e371800c8dbf1b7c00646db8db60032191c3ef077d0b7e19182de88ff12fc23f43e989860fa21f6c4c307d93d461958f50826b131c09a4e8d86523a327a0c4c51e813c562648f149e670cac7994efb83ea3bea785c55b1e153bc62f38ef09d73014c75c4ecf86463b3a443c4af110d0966197825887fb132c1fe4487898e121a15ec32d05790b0619682c085870cb416142f386560bca176c32b05d90bae19582ea84ab026c12a44598992116222bc4c908ad1156264845485770cb415d42bf865a0afa228c4c908a1114e264845286870ca41a144d7898a135a247c4c7091d122e263848a8913131c244448d898e123274bc4c91d2d3a961968ea49ec3142c2fa4f5f836204ba7aec02f06993d6e27785f48e8f1fbc3a34f59849a3d5e04d823e80a3014402e83a09eab0174296837681af035c069801a9ea70cb43078141057d1ede0f482f902e6065a38dc1eb0f6e065c3b1871a9ea3191c1764595806e0d422c9c5950b2613ca7a7c32d02820aea3f6c7ef0fd93d3634b869f0ced3d262f38f489e9708140b34f49823a10e27a3c3a107de0dda7a2c0390af53d0e26282050d9a135a177c32b05dd3d0610284d69e7f044c21d4f3d84fe006c119818505e13cee26384c908693ce629585270d653cde0fc81629e6b044c21c4f338c8e0bba75bc5571d6d3a3636783428f93145c023853900d21f2437ac7ab0de91cee2d68e8d0e753cc6062824885e30cac1784f2f8656191c1784f2d82fa06ea795c56d01420902794c4f90a713c9e2ce859909e53c9604682309e470e841fa83769e4339e41d04f1f88da272a4e9c46508be118c4e94f1d87163c6e27c834c9e330fc41df4f178d3e1a5431a4f1582861152789c32b0bb2177417947858ab61e147854f1180563c22787c1cb03aa0592786c32b0bb217741764f0b812208c2784c4ff069d3c1e27f8557011a00ac1188733069d1db63d5876c8b83072c0ea816a8b6717042d986b29e0b143c33885f49e0719cc2fb47118ede1d543884f0186521b5c10483429dff1b3c33e4efd8b1a0c9c06282469df712f436184d29df33b6c36486b29def132c26483769deb05740ab8d049de70244117416d82da14142808e4c82db35bc27e8d7082d305a40e6816c9de3047421e42af864a0aba777c6f10ecd3bb6012834a9dd7117c4564ee98eae3b9e401873a8e2b1fe438a4ee584063b8e0a1816a9dc31b0c25e858b07da3b7e2d68edd9d1a1e2276dc6430c8213ca76cc5650b413b5625e81f71daa134c76bc75f0f671ed43d94ed583ee0cea769c0391d1e006a768c141040605aa767c63f02ee0b7a766c5e7023a09ea0dfc5d709e6182c2fc41bd837a072c0df4eb789ca3adc2bc4ecb8a36012c1af4ec9840205aa763c0671d8b1c94378c7f50de13b0e0888637807206b409946338c6e1a5c3194ec18d9619da75fc7cf0e4d3af632a85789d771b743b24eb989ce0e541b94eb78f961fcc3dc4eb58aaa15d2759c5570ae93ac610181669d5f07e40b34ead8182066c0d181e29d570d2c2bc8ea98ed21f3e3f587ce9d4706a407980c08e673a8c39946eb8eda1bac753c72b04193a9630c814d057d3a7604a8e9c8efb1df4751c7f30ec93a863be87f30e453a7e015850704193a7600a8011012603dc0438e9b82c2057c0f14e998a0600bc1a74e978c32053422a470f8fae1c3a74ac77d0fe61be2749c6290c561aca09ac645091504be09a8013025d15ee04b80c08aef15ec26d85769d2315542bc4e8f821e04340f146818996167c1fe467f8cfe1a5434047798f561de2740ce810e653a3640187d88ee31fcc3be46dd8dba1dc2745c7f30e653a2600c81329d0f000c3e2c557045d1e560a181e28dcf1b9c3ca46e18dc21f123b9c6e10ee53a163c087eb0f251e161d587850e713a0e1cc83509d031fcc3e54e7f8d6e16b273ec11102651e1637587848e5f1fcc39747378fd61cda73dc11302651ec63d887078fbe1c1a4b8c1470296006a0a4c149028a006a449c13f027a006a443c64502fe122a2fec0c501d10ce6190833880f3044413d407180e201e400d45f78bfa13ac2fb487d910e224c16a82c910f9224e4438971058e224a443c2d3058a0b44443425584aa08ea73cc37507fe0dda73bc1111ceb177413d4e73839a07540dd4e7183f205040b54e6f839e075c0dd4e6d9c460a8c6a94e6b89de09c410f4e679cd2399c7358d690506375a734ce6905320a0414a8d469cd70a1c14e8d3e9ccf399c734ce69051a0a8c69e4e699ab20a246e64e679a9236fc1488df89ccb015402c81e29cc705040b44e61807204ca613ce61184e007c0118c96984f398461a8029184d39860108027005a30a272fc1f7066d) (ReplayFast.packedGroup 6 0xc40128a22a15704140838ae120aa2bfa854c61d0aa1429e2db8550a14b00943b787670dee1b8403482cf1e511cce399834a946f0df41c58a36a147168c2ba50a186560cb4197906f847a41bc11d509fa13e13ec27c8aeca13f2ef42838b0aa13b1b8429a509b84422a8a84cc04700d1425e27885f496ef2d5c1418b76a12b003c00b8130a12719c42fd509184f209dc277908f802e087a5e3c32b065a2f1c56c8b56a10f0df41c59086a11b0234055508b844228ca844c72d0419421e1108a36971f008c28b8385008e1bbc3e180690a720b545c7508586560cbc121c56d0142090a841c72b0e4a1b7437a86e121030d7c034907f88ca14e283ec5570f7141ee1118aa2a0f3156c1d54ec59d8a083283bc7730dbd41d640782cd102141ce196832f20e314b402e821ea0df13b400a821ea01b023c80680aea0db03ec1334fc59f8a065a835c15d00d141a6047872b0dfe02ba833c44113e5419628b835aa0c7014c1ba50618122156c1d6505f811e02ba82ec76d069d416e289839b0b294166339831aa0af176c2f9505586560cb408e85e704fd414e4d882cf12dd41461978329209f170c133504d86560cbc821504b86560cbc7cf4b23835a0c5256cc5dd04f12a8e5518ad8963f02340574aa395462c7c1418b22a093176c7e35047870e0d2a822c1af1cc1410e04b823aa0830e1428b804706bd40fe2898594a07b0df428b8f28a0770cbc1948266a07314841ba50378ba6042c2145035844e18d2819c11302612cee07e808695470cac19682791fc6177455182a7167540c61ce850d0b2940be2ed8f3ea05b16342d547458e8a1d5a815c6c51f0307cc7c0502980621bac1a35027886211627d7c5e51f5d409634b845687d703341f5502382860592810c0bd03f606ea80fc1890ca2122a80ec6d30c61034606780d10035406e3699016a0333d9419d501783fe135a7e1c1f51f854056283834c9e3f162c2d547178fba1c5a769c0971da5282e30182cf0c4d0ac616781370c060ac24e9c9d31c4a188c72e49d38c42189471448af88ca27ba44dc9d3116a226c23088ae93a7274c78f8a0a939b256c498846d10e9227680788aa8237046c44e49579182255c24a88c49183124c24c88c0823711a408d48b1829a116232ec6390cb9227644e89cd08d6226244ec45d08be227208dc46708b622c208bc11b022e078a809c1bb1e5a05ec120501188d22712807c467112d403624b83aca0170cac0be81e2a01305f4178500782fe0edc2465005842a09627f0c13b1fc1400e0d28e8ea0033f8c7334759807a04c23a7c3390e9e1d627e9cfd306953ffe2b1823e9f770c447dd4f6383ee3d8a7fec17d1e653fee2ee85f89ff3075c7ac82f08f631ec40734ff78dce10aa7fac03301813fae7f5818304ed3fce28785f49fe301141094feb9d9a3fac13c4fef8ad609027f6c12303ca065a7d0c1eb1f413fae2f2848a9fd300d40434fe784d63b3a7f2c26b05bd3f8e08882768f83053422b47498286115a35cc2af0e921f0232ec6b90cb93f8630382ae87730ee40c3848c9fbf005c0954fdd8276181c0e44fdb80c203a27eccead01d11cf63a7873c9007011428c88029faf00e40604fd58e021dba0b8c231008a1ba439c4121824205c27e9c5391fa31b843b34fcf806a201400d4fcd8a520dd27e5c14102cd3f2627484f10bf1397e11f823b0ada397a7e3c50b0bf13f1638c875e9f87031c073407182f205ec0384fc182f205ec00d4fbf8bb63cd27dec6d709ad3eee0be8f2e9f73144c2fc4fb78d2e1a7c33e4fb58e021f527d9c6cd0c8e19f27d8c6110d650fae2c883ea9f5f17843594fad8b22091a7d5c1fd1e593ea629c8fa78dc21c927d2c645094e19f27bbc3071eed3e8e35382589f43126435c84d29f130c1c7c44f9f8ac608f27cec51306a11e5626487949f3704a4093801a9f331d543df4f9780c603a27cac1f71e393e4e37087cc9f233bf47c7cee70e053e360a482c09f1703341f64f8983d2126478e4f878ca2123a0b8c171032d3bce2c58ef29f0b031c1f683850b593e0e0628f8186723d940734f7f8c96060413a82f29efb1f8c2d54e5f831212320ccc1991cbe039a7bdc26f05753de60a082c08cbb19742694f778d760ce27bac17f09193dce2c583ea9ee314b41ba4f6f9d7e15e27b6c3b11ed70624328848c9ed307a47b3c6c506713d96384875e9ec71b1c19c4f31814a0e8c1f04f1d8d8e0ce476bced709a53bce06383ea9dab1f742d643558b160d541f647e38ec21f8a75ec4d30fc31ecc3f04ead8f121c0a751c5910491200640085ac9cbf1c1c38b48098dce1daa3f2c1dd02d5197632e87e50f5d201e77d87b101d12016026804f03c5200e374871e839307243df48018e161f8a3fcc0c701d11fde08e85e704f91fd6007801702651fce01c8eac8f930e143e447ef89fa3af23f5c3211da91f9e0128f1c8f0b02443c247df864e3cc23dac55b1de51eae0198ea286770c8419d4247864e091a2fec1f30bf9134e25e84d285630c941584249864e09223c6c3211cbd0cde1908336866b0c8419a433386420cca3b1c02f06910fae26183ea8e3b1d8c38e47618ec61d823a4c7630e911d063b187408e171d8c38541c98f6a072238cc7b50e311d563da878c8e131ed4384400d8eaa0032396c7550e591c063aa87008def1d5437b46e98f56)) (q (ReplayFast.packedGroup 6 0x1c3c85c8c0714a20f645e0802b0a060d3c50c876494a342e460390cd083e131426389f70d361aa4316845d13f5286626584c9219a11045f08f55166e436436d8041008a0dc40428a508e1f30845678ee1180e438c387876b1d322862871c107004e13142638125054a062c5d3867509713b8626484c71de20a4c5b44a1987b22f02223cc1d088e00ac1e78bc0888f308487883cf21c630845e08503069e1d943c887710e222fdc04785c908ee29f41d4842b0ab204243888bf708ee433450c84c5098e27dc223845b1381111e26284c713ee12ec208841313f2214436181f5018e111c77050f1959e0a9c58747118992131c3888c07099643c41df8019086d43c63888c0709e23cea388c711078e2a52877c4c5098e23b44fe849514051c4658790ed0e222d32876c4c70996433e050856d077d1c463888acf078a30748678f0705b62e3414e828318422da4875c11121cf177413e47118e220f1460e4711a1ce433c01381070e223c42874c6730971439e0c883c3181d112632984b8888f112422383e707ca0722872c0150181436634d86a90c6a4362871d0b9180d032606480cb0db543863eb85eca1b3433426290d8a1bf0b8418b50d5898a131c86a50dd8992131c77850db8992131c265836f06e213b400a83bea1b3229c22e88aaa1af044409850d5914a229c24a8860a1a717742fd4fad819a3eb2868c5830839433e1e08bc0a19b13244a047118e220492865c4710f331e643b350c9a176301a863c6c50b1607cc862ced506751f863618efb0fc216b276aced50eb9430e26284cb00d20194860c37901be107285fcec500d942f62d18586a173132426390b8a177176c79d50b9822610da540ca811eaa299a85bc05306e112d636684b5202d42d6328818905e13dc602e8f70a1671b4431a50b1870e13e452646b9809608422c7c2110426163c30186b8a15b138c21550a78a420dca753c6ff1d4d42861708f2aa13f18842f64009885200241af509b84963ffa845c4fb04193e9e7d3820ca113023c055508785b609fa842c519008a0842841c08f0aaa0eaa840c5571e4941ee32386789fe314647f850738a2e0e1429c48b18c3222c2617c029004630ba836c809069d4166195832903624162240c4811e7d41760188507069d2d5e36384d287971ac482e83cb16ae0a3c55a505d98321ac282ac32f0652170c836503d8e5a403258bc10b162d40362838031041930662838031181b1bac1a74b178ba610aa582c50f0bf52bfe0ab80688fe31d843f846b187961ac45724ae98d820cea556c4e9212d1ac65708a5f0d622a74195832905022c8c57446b1850a2b821e5caad14be4154195832d06523f8c13c85dd162e0c5c57f86a506561ac434e8329062a06cc4438b050cee0f2c57c847712852e561c98550962f2c5c54e82a515d12b563978210955b2f5c55682a706560cb414d82790bba2e52556c32b065a2b645568ad497e714248534be386560cb456c4bdd808a05540324bc7854e2f1a5ebc32b065a3f8a5e6c5c30aa12ef602280689757004c00b8b3a971f41743954b4b81f640ea551c5570fdd29f60478477075928f61c5834a946f3afc2ba473b870a4262210c73b07a21082519c5750df342243ea4421946e1cec51984210df213ec551907307820f341068a3d0e461cac3938a7d179a2f5c3b886ff15231f3c5a54a47892e3a4251ecaa3044228dc51984210df213ec1068a47147a286a523c42114661be427d820d0e4a1b8439586f50a2e0e1402385370b462a440334a3d8e4e1f3c39586ff0e461dc439d83cd078228cc21086f909f6291c51e8b4b9d2215548064a9181be40ea51bca371466108437c84fb154641cc5f185170442294c1c28047171e420c1064a37879e1cee51984210df213ec5519073146e018410687230e561c9436e86f50eda1b8439d8bab216640f428b9080946f28cc21086f909f6083451984210df213ec55190730e561db451b908b154529363128538946f421c1a54a33954608842108023005200c451983d114351be6551822120f6293437c8a9116962ef439d876f0e5a28dc2104b4b87a21be2548c42120f6427c28083dd18311be683d86f918322a4483d83cf213d2a4683d86f9183210845268023041a41ec395876d0e760f3c5de473b8842008c5ee46f9a0f62a442108a4d0046140437c873b17e6023c5a587230e561c9c3b886ff0eda1f3c1d680af0af2125c60683cd177a2f765ee834a969710842808a378046083239dd07b0df210845488501149a008c8428b4b041a0234391872b0e4e3a2c37f87cf045e02ac2ba85790b1a1adc39d87de8df3155c2aa8b4b210a2fca210caa304421be42108a23003e297a37cd09b084242b437c496b92d6009400f8a7892d728cc0158a1a8843108451b86f987a22bb2210d0b114be2c4451b8aed20f62c2c551907315e6428456e855707822be40ec86a5079a1234582808d09ea145c19683290442288c5728047070a108437786f90f861f2c84c8b1f0a723a4416b82cf092e25aa210c6dd0f721b6c1af85c70842040421f843d15fd42868508aa2a16728cc0238baaa16328dc1e78aeca07b28cc1c28baa946f41ec58584f9154641cc1108a3706961d9c3708af315ca189481e4bdda0f62a8c839838b06fe2f72857c5db08712ab614e82a71559428e2aa90a2a15b) (ReplayFast.packedGroup 6 0xd2a064c00d01921342065c6db08461ee2064c00d15820f4c5698555001a2b040648abd07b2111401584f9069e1db438f863b019604e626484cb06f20e2c1b880531441032e222802b09f20d3c3b6871f0eca1dc404783ab0ece1b8429b84cb09922af47aa8aa7088a284425d85a50b4e1d9c37087650e5e14e42ff87bf0eaa0fb406580cd0421032655e81d303b6029421e81b5079a2ae41ec80c91442014c23c8ef715ae139c27786730bf5032601584f90996132455e8f55154e023c2228a11097601141c580c906962b5c3b2876721761cbc3b886db0dc22b1410983ad0272042c29c8537214a156435e858e887b10f4268c3cd157110f61ec808f09f200ac1c3834b0eca1dc41d68555087a2b4a23cc3d9070e132c2648abd1eaa2a9c2228a110d3612ec35484c70bd20324310862d14420e544e8443d87b21a6c26286a9098e12e43378ad70c5a18844fd40c989ee011400f808f07160d2c3b287670e5e1dc4370821304220eb41d485390a6e180c066858d0ab2187c7cc83ec801b02940e981db0192003456481b70879111626484cb0a32145c5538f55157910f656b83d90d361314354862d0c420e961d28a01092a23aa084c38d070228842238abc801b03240068109087a1a6c354862d0d461a6c26284c713f628042498a07079e19da21ec00d0192042422290b9098a13242638479087a302a23cc62107b111161ec8bff08f2188422244798d361aa4316444587b242e45f68445138a0e341c08a41088e2f42222c4c9071e419c5e8400989c6137c004444396523d545d7441f959e042c3724109801a03241ec869b0d5218b40848bb3179618841d2847721722eda1d2c4c713f5042635480c90d3618b400683d9074a188401584f9069e1d9c370841f02110e961ec84430a32145c1d2444387b200ac27c834f0ece1b84354869b0c5a04243128b96887b11dc4fb845d13d9107e01584f9098a131c27085190a2e0e941a789fb14021dac24990e0874b13242658b3d1eaa2fa2084c10917fe42e42638c0b08ee27ea084c02b09f21a8c34d84c5098e0d3c3b587d7021227ec5008493092a17b450388eb0b8e172c2e4867b06222a545b0410989f213242638ef1022610f42e384f109d617b43298655074a0a440848b6a874b13e458a8109870e42f4299400d819200340148b08801b305c85c8c030b920f6422284f717e2023c34d84c90d52131c1d28c130aaa18b431089f313f6107c2208721021200321d2c3a5079e2eea1d2d0b91806172422284f717e2023c263834f0eca1ee44a190b9180613242658443074a275a222c4c90996146428b83e996663d545ed410987d22f6a064c3d916d204240648bbb005613e41a78a511611110e20f86db07d211045ed43e9808213242658f5506e22ccc1ca80451495032605283e10192023c85d8b4d08ee2edc27c802b069e1dbc38080af0316065424b8ba30ce243ba071c5630b0d032685d8bed17e22ecc27c802b069e1d943c8844317f6143c0648b1716be17742fd86710d2606545d040c997e242ec5f68bfb005613e41a78765098a1324265847909a227bc4ed841f0192131426589db099227bc50b84bb070e111422089c317a20fa420983950f1e214c52080e30e39134685d8bed17e211e450b84c90976132c24984950d2627d44f0841f0192111422084d10e3a1e3c1f44693814a074c0ed8671037622fa221c0a50ae20f82084d0bb07b21324289803d06a20de41e7839b071e104c208810917da2f442208940821342ec5d38109181229145ea84f5003e011c28b84430eea1a4c1af44438f02110a349c6f30f8e41fc86144438dfa2a42084c4c5099212ec26384cb08ee27dc4ec89ed10a227e40fa80c70b161b0c2208a1517ce0fb42aa844508861e3c3c58a7d0e3a1a4c3c181090ba23fda5d3c08f2176300c6098a4b17b613d42aa801f008e145c220835f0ef61dd43bc8781075a1c7c211800c971b092c10f4b69a1762b245608ac508ee2d362638942966f00a41064acf88ee2c5a54ac11104f9294601486eb89f61baa457cb1f1faa3c221ecc6a90d36294426284c907b222bc31a8a0094a30f6434d84c90d52117c235863513e51c4625b81b88e1f26fc22f89c28dcb1b9c372443788d622ba1ecc71117ee0f642aa843717821c3c6078a51180e11dc5678a9518421724215800b000a0eb4587c77d1e112a5654a8b0e959f15543c986e70f021dac1d680031e112a5654a8acf086e2f043878c0f14a2301c3888bf708ee0f6427f855500623c243b287690ee21e443e783ad162e02445b48b4d0bba044413e82e1174e19642bc4a95961e0a6c5c64a518992131c7788b6921722b3c1478b0e9433014c77b470f898a131c38784b9031610dc5e083d5152a00ac3888bf7011e0f6478489fd8ede1c04057470f87aa2a543298437178200ac3888bf707b213fc2aa85790fa61db47844437879a10dc603870f18420f642b8871117ee1a8c34d84c7181e19dc23b865513f910de85c90d903c213240e984c7086e3cec00984eb06a20e6c0b2470fa192144c86c90cd03c2074c2208be1088e059401e838f06a1111e26484cb088d0f661ec8a9507ae30721eccc1d0e222fdc1ec83d3181e42ec6038477098e13144fb90cd0d361aa422e863513f5111e029839106e10f663888bf7011e30746108447181e))) (q (q (ReplayFast.packedGroup 6 0x1ec477d478b8d8e1faa1f6c0c70b160fb2379c2091f791b9604b82408c771b24316461f83fa0d0a2fac58b0fc115660f5819689770b3416588b488870df47ae4009801242ec2ac8443079a300a221c559097600242978443023e00341e68a8e8887110c0048441079a14bc08480090ab20d142fa86e5161117d60f084c903a6059452581571145156622184bb001214bc2fa8441092213240e981db0c3e23940db811f001a156423b83c1150d187e22084c50992156424a89ee8beb12ec85d852f151600342fa8159170917d625d81d30922076c29790bb1516003408f81b703c2059c86a45598992131c22089ec89770f44004447d888240da004c44306a614bc23e800d021242e400484bb04420e8225dc6a90a5e1a6c31a83810992131c4e28625170a29d422083c707aa27245c18477171111f623e8221001111f6221838106a61314264852f07421c3c08f81d303c2059422183530a5e0e841c0889688f717742fa4429835a3d121f3c50f07cb158c39043ab8a1e3c1433884f10b0d0d7e170831c809311dc8568a7c8013110c0f081d30a5e0e04024800916520d7c08f86f31452059430f435f801a1f1a004c44307020eac29784f907ca0d7c084863b08820d343b286dd0f2200243dc85c90ba62cf42ac8b2086bf0124221838109920d7c5988441137d0d7e26484c706bd0f960188ada839300041a640498f162cbc22184c9098e012453383d516660724598844108ee27b20e4c4c9098e14bc77890b921762c840e4810880931efc59484f9088614bc3c58b2f0702284c1d584c5099212ec26384cb001a009c82387650dba1e440248b3106bf3bc485d8b2103930a4c59e4049820e11044f789ed13ae0d7c2148413082211f423d83e707ca01242e6884f13e207d436181c88f7f1efc3e3c3d114cd1efe0f081d303b614bc052800d023e0f3459981b707360644514816502ae21823c5c3c30a5e0f1c533800d166643b458e844307020f0459484f9005e0d341e3876f14ce1c040c88b1e8de700dc22183810d361aa42978f9d0c5a27143108b3c8dcb0a9c14d8b970536416c5bd4693879e304a221c4430421187e0ab889684231324265821088871a4c297800d0c3e1b941e884428dcb1bcc37286eb80461bac3f346f981f63d12221c4c90996110a349c29b0d251bce37c86f28e4319c42c3471f835a3f5a37cc3950ae914560d6812e8757145428c85170df21b9450c871f07561a4a37cc0610a2e14640f0869b03a61aa4297869302d618d40ae86f88757145c28c852f001a042430f83ab05060a545ae8ec317391c7e0f081d3023e059c28b85190d260564354852f0d3618d437cc62511551bce1108b2a8dcb13242658a3b1eaa28a2349c4c909962dfc7aa8b248c7742e4598461f8992132c54045ff807204c21d5c4c909960eaa2f6c097047d163e28790928aeb132426590b68ab3078435482c11ced11162228283052a2d5229bcf55045111165b9828916a504e637b877a8213003452e810907ae2b4a084c3d9088a04e40848ab8888b2a842c7855915ae14dc1ec844509f61c7c3b685751572172e018834a8aeb00341e88a5c8ab3003452e83d90ab204e42ba8513157115662c783d9154213ec2ac8513157200c4375834a8b1f15542ab8ac121da2aa22bac37902722ae401dc03b06a11566550800d14ba0f642ac83d11571156627d844500620d2c3b287b90b8e1d9c3708f290c3a17e229bc4c9098e17242e58ac51de22aaa23cc537068d112627a907c887b09ec179400d801a0f14224843d15411126224843d001a43b41ec8adf07862c2423c83c115e111e62ab808d09ea00ac23c8b1b21722c0c7888f070eca1dbc3b482db0f221c043e790eb015e15e45718497162d14de7e88f288a670e1c7e9447995463aa47884449962a10f600683d9087a112427d847900520834395876d06960f045e244d1803204aa23cc37921b60e045f3413982720df455e444988f200a41ec84fb0892062c268444988f200a41ec84fb089213467538b1e8893003423c8557011a00a41ec84fb09a2112410644d18aae00a427d84c5099614cc2ba85790b4613441e08bbb041a1cac37f876d211a43041a54533805213ec37c44d1898a131c24b88c112a511e6006843d07b243b41e08b4f005213ec5a08b8f005214da21ec3c500190326088812a801b0034064843d09a214cc23c808f0aaa0f6427a85ed0ca615e43e9876d089215642c745ed801a032421e84d107b213d423c8533011e15542248559098a131c25c818b015e1c043b7858f879a411c5784449898a131c39587270dfe11222acc3d909a211e429bc4f5041914ce23c83d909a213d457e820d0e561db478883cd176511263e780af0af2062c22444d189a200a458a44d187b213443b7872d0a6d13462688a5717f60f642ac8b150a66023c27d86db041a040439586ff0b1e00f451e8bc48b1f04cc0c580ae8ab31c8c29bd08b162913460f086a91726088458a82c109a239dc1418b6a8a6713242658047008a2f9c7aa8b3889c306c426284c721d113465c9829d184911e61e6802900562bc221ec3d30019108e2b182408757146428b821195b63d5457b40c9801a2b0406483cd157200ac1ec84f906fa0d2c1e98ad3011e1da43e784c5098e08440c584b90ca63a42108cab900560f6427c837d13fa) (ReplayFast.packedGroup 6 0x193453a4ffd86223ff2849ccc5197a0df465d4a0187ea284a455c0bb11562802605c86f181624b283fc9c3138a11744df507d90de251422f8940a0f3014c509451d8a3a16824f8c9f113fd3af64d388d1092a26923d1c5110b291da63d1876893e327c445445ab8d863af42d542578a4e095a83ac9311f2a2472807c91d0f1624c2803c92d10de118c4a04fd58a4a0fd42d04437886e2492465cf670fc6232a7e9c09120f13e1627d8e5c9def13fc27c8d78939313ec28085071c91220602289c8859b0b344404ed587f63b625c4c89302d527362f39006935300b461e48a389fe05b217cc2f912390c1e18388a292cf1b1476a8f6885f322f417c891291e30b3c4b3488d93523bdc44648a39faa3e12441c8a3112e3f4c4e246af8d4e14940a58f82897712ec47882d711051ab635786ad171115660ba84950ab1227644e89cc86771b1419d4ea18a0e40a25a7c457023510de21b88c293e7055c68148ab93e6117c45549938fc63d9a21bc2f9122d02ee21b8b4e816b02d405d814893233d447508f3291971b142d54863939a11ac80743079faa07bc0f4886285f7264417d8307119526464c882f911dd23c625d8980919b23c417d8307119923c647882f913251d0e287847a85531d0c154506783aa07740518892838b071416f50538096084a823c36308b141162548f74903707bc0f2881aa04f0f5437950119a0636fc1478d48a00f047421d4ff7894e19da1b0c04b06c120e601980869033206483a82d7059e20d240cc84110320b2c41c4ec59d8a01a24c3c8d3130e0c044d7412d822604b23c2c5f90ced0b7616e87848d7f1afc36089aa9fc3221416688909307260c8294fd583ee07ac0f8885e98fb31f41c3838d18e931f6717838918f93f4e23289be9147228c231846d13e5228e45188aa9fa312544e04fbd8f82046a7cec50b0f8d3e0e292836e840f081c26b4bcb89ce3e0a44dcbcb1155046e08d889a9f0b223c0f288d292eb0b4c4ba4f239e4614941d04f8389d216827bbc4ff00cd3d7604a809303c53cee007801101b93c7608c82e304ed3c662b3823e9e0f09ac7f04f05813e078a77bc46b134d3ba600a83729dc3159c11e4ed7858e240a763c7550ebd3b0e04081411d913aae088904491f3031447c4ea989de13c42d048b986060bdc45c4ea1830a08fa23fc47f12893a662ae85869d0f159c2f647c78a3a15422cdc59b0f8d391e18488ba9c8b30744964d45929221bc236892c991b00e40964c878d321a9c5d74c2f82860204764414b88aa11440a58372975f153c31a447f975e21ba0bbc63f02ee11fa612cc2112b6253e22d894e9843119c230894c983b25042308948981f35cc1bf8d6c981711a44a24c09976e21ba603c97108ad2ffe2ed85f897f703740f14bf783d6206a5f6c4ab09192f1622b8bc508a12fa63a382ae97cf0b4c16a886897c312bc7ba4bd58032005c06e48e9824623a25dbc123117d1c6e38d84d293f327e45db8d7b05260a9c6a24bd1861e09f25e5c12311d5260e16b82cb13052f160a3843a8dbf1bc436f4bc1891a121c0c184388f1b1b1c76b878c976f27e46744bb387160e146b549f188be27c25d7c46b12912e9e01190be86c3146c1b04ba380462a041c280471d8d2e860a682c095ab2b543914b9d802e021a5c9c3110cf92e3e3e587d51d161cb4743820c8d73146c35c4a8b82322a2a5c4c11708752e160148ea7211902b60148ea701592e0e5c18c8d06f6321a5c1c389070639125aecb5d09192dae75083ac96d300b410641b383660c7a451c46111452d0604a8b4096bf12ac33b4a0596be28125b0c18905e50ac636081ef05612d7e454846b13fd2d760c4817f06392a2e171827c913b2a2c44e4b55801e4392597cb2f121e0b144944b3d9a962cf46234b4f90ea11744384b4d8dea1ce25a0c1a101811cc639887791d952c7658e8c4b06f6313258ec383071235aa3a2c01116390ac61588745066d2cf61bf8d4c967300846254b3185ce0902597c2c905a6240a595ce8f02552ca64a585eb12912c9600c80c09643085416040b1842a3de2056c0b1000602b2033c02500cd246e1cb8053214d019e03387ed9dde3bb23edc7ed0fb5095e12b85a085ff0bfc18282f712350bfe48882ff12552c7600a8086962b045413d4afd80a60dca57bc1eb0cb9272601189c88a6713e42994af18aca3c6256fc4ff1d5529463088a5093f707cc4fd4ad38056411a32ec4930cb92b060f98f82942b147450a47bf83ea1efa55cc0f51fe91c862878720888713e42214aa98a3242c2548c02b069d2a2e2359010950f07d478e45cb8a0e172a540c023211529f60188c2e94f318448134a75895a401a533c1e91eed1e36363878c910f131c4434a5d862e0c7c0be82f28f8b02343e24a578a060e241a64a5192e2006c1b48456948b3a3c09947c18c321f02520c51d0a3e1aca51ec17f091528ee14d829f18a128a602d8370943307540e681b6942f15941df4a158aba14242794a138a4a0dca508c05703c527f650189c708d222b24fdc3331dd21f7a4fcc9f91bce0a9c67f49f985220a3c69749d19c8e0a446ec49c99d8a0192460cc1914f122d67d7827c901707a40f981ef10151e4e23b8acf09461e8c3c9485191a2048c44642a984d60aa23f5c58b018e1d7c3ae87090eaa1f747c280e88f8f165c27947bf818a)) (q (ReplayFast.packedGroup 6 0x3a32599c23b01363c12591c60f0c692c262a0854909e523064608a5e95db303c6ee828f1a412ad628384fb1c052a3e27684e90aa1292e2a690b2946f183c15f4877810a05a240bce8b0e464292374c6e9156a2bb41478bc68dd32bb4195832d1fc62dda371c32b06522c8a349c3ef123515d62808a372149111e165887687d33a3c01a8a450262067c74d41ef83de07cc40b439d8aae15e2082c08d0db502ae58480ab020a0f445dd4105820a40a452541058a0e00c408283d9041a1cac3b6834b06f20df42ba8bda820b02ac26284cb01ee0e7c8a440ab8dc62eec05583c117e102ae3718bbb0156140434940ab951e023c1f48a4b0dc62eec014820d0e561c9c37f87cf015604141538c168157023c26284cb001a0e7405580df079e10748518c12820b1cac2238bdb16920414374804b166600225a4d03100191b8e54780290a0e30321f4ca8f00521b8c60b850507d22fc4106872b0eda0f045dd914706990fa63718c170a0a2a3c04783e900521314265820d20521c8c3958bbb0db61bfc082800d0156037c8a646e38dc60fa626484cb008a011c1f44ac988824102371ca8f0d46076c8a58bf121da2d2404690291776144c85d8c030dc60404082810b16ca2b228a5ca8f011e40a45dd86e3020a452a5b2cb65007a43ac2ee813305e20c442fd46e38052131426586e90dc61cac37e8a810156037c1ec914d8b860e6420e514b8a262a3c564800d007a3a0a814c507228e40a2599c225166545262e1841ca28f0de426484cb07160dfc1ec912717b5451607d8fd6a1bb14242dc8586820b041c0828b6521ba300a215c5c90855450e283838920512b5656a820c85530aa43a85141861e3cca89fc60d08a144f6197859d0d65449e290836e830f061c893510b8066442a89dc1431e6d44e63b4849ca26f193488d848ca26b1b741ad51339d4a44c64e68e96877b193427983bd091944be2ec85db147906260c4865105dd44b61018342a25714848315129897e13045d88bb514f6042c2168e852201446e287911aa24f060c00d442f885e18440a54f8783123e1a892c4bf097a27da326c6490c9a13ca891c03d06a1134600884d0a243147c30884f2a23f130c25e89da8007130c25f8002a23b44040c887830f4a127288dc56109e544663b99064a22f00ac880877d069544562d886b28123130c25f80910ab60eba1b1c4c3097e130425e8a0906c6279a889d10521f24422888c72d2149443e25f84bd095a12cc4e740038eea1b743c087650752000c1a55101898612fc8805109897e12f4884510d897e13042e48424a217026400d40f3812a3d7474d80f31071441e25f84c10b92441c78451098caa126a883c8090849441626184bf0aaa0e9a832c4c309824192881c79b08e1440604783a8a1ff064424e50fd897e13040838426a1f70ea487cc7710f4143de089801a9d93011c1ae453b8c4a0e3429d406f80de3b221d6c55507591e360fb878ca1e70cb430786b28a8b017487c453d8a8a14f42794e659cca087a607d0f3054e0a4467e4bb3a1ee2ecc60750f98a5a0dca87bcc4f18960df462650f58c2a115a7f7c2e91fdd43ce67382931a8117ae7d782788bc7271c2f589c48bbf178c2ef86b2a1e3184435985e308b143be2ec85d70d6543a632382f29d47033475150e58a121542871c60b0c1213ca2a3c1f30a8d40668448e952105151e80c80e88a7f14fc2a350e18c8a190434f863b0be22f141b38eda8a8f151c76d50db8d9219da219c60d08ad01b6219848e80d701b4000806aa1b314341a850cd86de3e0c864c5290d65430e52085508f0b13a42788784a17f3c3c0db50bd8a220d42858c6d309ad425e0948127065e035c0f1904582f63e6a3c2c6430f093e8e0f988ca9f333e8c16143559f320cbc1aa84b303fe131426b86970d32248c0938129208a050c3a48f1501ae1e54805817f02f63cfc7cd84f100ba42c2822c1ff0966135c369840f1c893e662598f81882a1bcc20b82669273015c1b849239432059a419c1f3067120be0f986c50fd60ce2415c50f212e161a21ac5db08691fce27785508c03248417b891486ab02dc05f84b3082a07fc26286f309ae12d434a869d0da6100420783d7078e41141aa88930c02014c7cd81668c0302dc05f8893217a180402b8f9a86ab02dc05f835517111ad648e83051269180605b87f302c90d5634b87490d3a1a5435a80bd016e02fc86190c9017a02941aa44618b16232a1aad0bf06aa1804063893908c224f2300c83108c220a21aac92306423e04412882f106220ac41488330986162c1aa86390c023e6285fc2f505fe05f485f49239246118449450c98d2e1a5434c807301ba02c403980dd03ba09340b3856f035a049c7fc85f704ee399a861c0a50442099c7bc891d219a436406190c92185436644981e2a19b07540cd8166a1930bd40eb824d03720bc409382770bee39a2861cf8110454306063902aa17f3a6c0dc50bda04628a40b250b989ce13b42c350b184820962856c55f0b0d07163ad87570e8e1d340e282ae9efb151429e8eda801300241ec49878d8a3df419a47f3817a1fca17dc2fb130d2b4e27c8ad297bb00845ee42578ace095a77bc5071ded228e2b888a2903707b440d46bf8d7a1afa7c5c5911f15295e0128a56a14b140459b4be18c8a2f825d0c619174129e60a38a7894eb) (ReplayFast.packedGroup 6 0x19cc531829b05060424555850b21a5298e0068915038a02ac4fa867315420a1457185dd0d361aa42fb91d50c6927d64fa8b1b053e2a824fac29b053a2b5a006c6a903c2083c16084450d3618c44fa800c945f00d409949f583c2131426481d3182622aa386c8ab026600d40b5400d8d52078410782c1088a1cf40e280ab023e0034386829d15363aac5b7470d823e00340e280ab14c63aac5714445838a02ac73b84e1088a2b8c1408aea80931c343b887910091245648a89f515620a5455949f585360a845b9491595ce2a8414b8aea8e9f0a74571473d850e0a0c58d463f806a04aa215c4411d950e961d6800b0855076e463897b092a25f20e2c1c5074a1d3c26284c9115602140ed41c5838a1a6c3548634838b07140f081d3044e05ac31f812f0e791d3e0f084c50992074c0b588aa874b071426283a48e7b1a8c558815d14411a8e0ab8159145d18fe0e290d4898f0f3c33e404380861b7a134ca031dd627d20edc4c50992308483f41c5898e250c351894b03b60bd418989210992250426289450d8e0c4448a863f03ee071448381e10d520afc134874e8d47131424989448c0f3b3c39e8ea283b7131c0ed86071296124c4a14607898a25120edc49103a6076c0dd86a30d362f1a0e2c607058a09ac0e28336a397097c11d51158966406a2dec5bd222926f62bf858521c522564dd89bd08d6225281acffb022239dc7d8813088630444218502da396051c2294ff19d9a3e1a7f6c40304cd33e62a6863296bf0a9c67c47d98c8a2d7a3e5c60d0c611e3e0ba8fec8e833b9430690348e3b0314403470b83ea031436184bd0b1a1e3c3c487410e161f6477e824901d2039c81685ad008a007c2ab84f5071a15e43e587d31d161cbc37a86ff21023fc40348b1f02e61c728ecc4b10de5475e131831e82cb224c0b251d58a1617ea8e9c5090b0d284602d8a10a3a33f3c0db51cf9f8206da7f3c1f91e1e06d2154c2a91fcd47366b482931a7d036606c801a816702cc05c8892900f07d440351cb88a21f04308827aa393017c00d5053807a40ca398c73120a52bfe0108afea1931494864474d84460962157c75b0eae1d1c3a682aea38f19542bb47ef89c61fba8e2c60d2165218e30e8862a30f16348c3428d85ea0a32896c05d225910be277842e97e304645f84bed8c8a2fb20f7c503152101be09f806e830707dc0f7406d830601b238dc1eb0e352e3e2808b8e85630b2c1584fa58d9a3e92465c58d11953fb624b8fec981b0bdc1628c0ca3871d547c551c184063a327e1c14308652006361858b10023f0a8dfd0e906290cee0f9833aa37b077412c446183e611828ddc0fb018146e62a7822885bf103c1a842af85be0aba2ccc59904b146de36085469efb3df42d951b585de0bac8d9c56b0bd946c60be82f10d2a187a8d7c1f70b1643124eac9d511ba125c4e751ad8a3213ec29c453d8c96193c29e51ab83d607a40f3883e81d7077406a80d902d603ac0b350c58d8a43128d4c3851bf5469e634837d18dd46961bf838b1c15468e2589174a3430ff420e519b8b1a466a3a7c74f1d9d3e3e2fe8f8f0fbd467e350867aa33b1b543688266975f1b4c5d7519b841e09228ccc60f0581465e186861ea32b08fc1785193804a1fb28c8c69f0cf51b7e36f806897d32f44746475197d21d428c7c1f9036a46360ea816686931e641a4518b8a9e18ca8c4c6bb0a8d461e36285aca2c705d48b14fc59f8a20ca836c60f0c6108c6047855b04612b3e018850720da2b3a8c2c60f057910b626084bf085928ce01185011465292e3078a4aa30713fc77647ed8fda01a28c0c69f0d2a18c2829c51b20a545fe3178dd78d3e19e23d8c1f501cd134e0fa87b109a533ee67d8dd6a2fb07d42d54d439aee350c1438d52a2f7050c2295179840a45de36684b109ad45d610290b0a2e707540e681b8a2e3073c12c468181b61a028b7c1f920150a3614682a31bad0a368b78ced051a33828b7c28b054a351a8b6c14122d745a41604f3b87ee3cea8b4c5290c32418a8b3c6652171459674d81b6a2c707ac24a871a981f14a4306906295db303c57651618aba157c3594bfb9eba2fea8afc50f22bb176c2fd515b8d9218d283dc11d1d2d221644282c720f545660a3906aa2af176c21d5155813602742b74ef78d4e1a6431a4d6f93923bdc6b784f51ad9454e2f785f109e5454636a8b22a0f70b14448496f8d9e41ea442c88505a225ba8a7c5290c1a0dda8a6c007045d10c60d68c8c86cf0d9c0a38455086213ca6c5c5191b15452e6aa86211ab105360a68376a29332b40c88ce8a28f050c835c60d08a92bb65768d70949b14645264ed9808a41aa1f8c3f11db144b62968ea5043d2cee00a80111675440e1f785448adb02842b6823ea1ef177c21d4777a2061dda09cc139213143b62748bcca14713bc2758550a0530fbc1b94fd98a2617ea67dc29105460a9c67d4dd79fb20a3c1508dd69fb3346c1448d009f63183c7bc4f659eca0392740c5791d023c2a782c6d52259305e27484f10bf5304e113816a981b09ac6df4c0389923ec213fcfaf04fd2fc6171827e97b73ff4177864b0bf522de4c188b68383141c54840eb806a43da072c0e5038203aa38ec325026e1c725e3c3d70cf91a2e0638fd907d90b7e34582de97770edc5e04b7789ce13bc2fd4b658daa187a5a4c1fd0626)))) (q (q (q (ReplayFast.packedGroup 6 0x112e22584e094f315bc2794a51813e09021b3ca5106ce29e290bc03902d1228e2818507114635f2669c50b0cc62a9a325c2f30c96334a1f2c56301c60f94871866d0c61485628490e5217219b43328aa6a41f1a9c34c86308c9f192c3278b08a0f741ec75251eb8d3e483a559d1eb1565484e338850f24232b5c2c342e98ad60ba2907c56f23e92d8608a8e808ca319445b0520d8c16087a905c6d5166523a62c2857f23e90ba6174823c8873177c21c48a991d222a2904c4e714812dce36a8b72a40f00241ba52058032037230dca630bf2139c30d52038d662902847d08f04f548068fa84e08527356469e829319c547fe1e986f2a3fb3b348164fe1907a205416588368abf157c32584f29807300c30a84f295db3f844d649f993f20e1c5764d6ba3fa35ac1c08d6ca3fb0e1c1bd8d729eff21bc4d1845f134d0b3e4b682cf135907c60f8881099ab3dfc1798cd38c9e13ca619ccd519a60dfc61951fb8c4233128fcc85508d6214a8fbcb1b06e531068fb8d1f18820dfc69151f7a3ee0e2c1be8c3ea3ef30f41c28d1ca3eb185c30984f285cf0cbc11982e71126078a2b4c56909c147ce6a58d5506fa353256dc1f915b547c62b184f2a3df19d418f51ed89c20bcc48a861aa3d70b9c0f151e98cca19b427051e7880615124cbc9650592265a167c2cf111d47360ae91cca3cb31946f5837f1bd932f66158cbb06fe32f2227c05b089d478e04d80dca3bf0e1c6f54e3fa3be18943118e3e9c6b38d471783811c5538d61bd83871c6947864e18fd111b118be871862ea3bf37e43108df4a3bb025c8da823aa3b7025406051d1a27a161a8e6c159187527ce4f98c64a38f1b2433c516f83ae073c0dc51658d3e1a54317414f829e078a8b0c1f90f2945766fc82a71a0544f687186a8a1ef199c53150f3887e3b2a878cea9142943be14f8d68a1ab15343688f171496434e359821ea19b42cc319850f21c543267e081e281f3044400d40ed81f203b40f150c38a26457285dc8150246207284bc17d036d40568738279028a3f3a805c6c920073b6c33b4eaf91263aba7f0c2c912d93f7e0c3848a9307028c00d48b793063f8445b497993420b2c4bc4fcfa3320b0428f85509f9b1a942464ebfa14a3afc8e34faf8a0214146984ea780523a9c7ae4f7d92e2114a7aec0292111052e306814a9de315542ba4b6b8aaa2daa740c91504f50efe2b483be8f7719642bb45c98aae3a02272c951126a116c4ae44778fee3dac77843a589fa155423b85c90f7613943c086e707493ce66538d530322338a612cc2520fd236e24c849311b53be60c28eef8302006a775c6310c1209ea227c44f1f993b4e0428f709d9f0cb40a081e29d57183c2a7915a819f0354067841c99f733ec8e68ce49d3b0b843fb4e9b8d9a129c26b4e938896120c24284e100122802747c2051ccb050c0b34c2181ae09625fdc24b0ad92f1e02c805503c52ef600c8130975328845cbc19b03c5051e22a8f15028e04c25bfc647061e19ea5bdc09f03c52dce307862e96df07f40be830d03692d4e2878b05182e175c2ec85bd0b0d2cce306863496572cac0ae815719c52cae6238159186928462f987f30bae17642d947f38fe617ca004c00914212c6e00490c8960700248e845bd801216f2575c0091ef917ae00485ea95cf00245954ae380122fea56dc00922c92b5e0049160958b002487b4abd801245ba559c009166509fe004827e9563002489e40f3801203ca1f4c00907d12aae00490f0916b002445a4aa78012430a550c009212d2a6e0048f5c8bbf00242ef4a63801243ba522c009219929060048e64944f00248794a21801229124fac0091d35248e0048a408b6700242d9491580123eba44cc0092005203e004900a900b002476941178012045a3a7c0091f9d1cf600488048d67002479c46a980123be2351c0091d251a6e0048e9c8a37002474744e180121aca0f1c00903c5132e0fc89228993438c31844c58012066c59544458012197c333857f1e7213ca1ecc56d1ed5078628d87b8838b06bc09741098a8613ca055c4ef0bf1003601190151dde008c5de4009801a00245cb80ab16e60a8c57340ab801a00245cb8ae7054e2ac40e280ab0d521a6c2708b530c6206c40888444801300342708b53038a02ac0f084c90d52132c2ee810907b2002410782c11cee09ec00b891515ce19cc86984e70a260ddc5bd8b7f03a70df47504109801a13845a981090a1617740e280ab0bf619cc48a4109801a13845a981e1098a13240e986a91cee042416044e1801a13841448ae689c31384147800d15cd138600686a3156200342708ae68e1b003c7ef44e18522071405584e1001a2e5a351c00d16e5084640782c51021003600689f5038a02ac3868b1b05322bac0d8821102221a6c35486a28e1b00344fa821102220714055869b0d520a7414a8ba903621a8e318844583c2131426481d30e19084639e874f16dd042683e822502d5003635481e102120b0400682230011042600680090a16071405590bb03c213240e984cb088a24540b3867302123d541128211158a2a8455e8a21050611040ae838311322aaa108c00d001211140848225038a02ac48a867303a607840b3850b2176132414d8285160608445138ae30d4611041c1889988f6153c44c4109954e0a6c56d400d838a02ac006891513ea) (ReplayFast.packedGroup 6 0x4b1e029839514010fa62929062836b0fa40da52c589ae073421952c386fa317a95dd2bb03794b06644829118b944868908748a57f073c26b4ff19fe209e295ec65f0cce2a9a85fc6e91d421ac2425c58b1095411682290bea40b1fd451092050265112e2ef844aa57704c408781baa57300940178c348927124c4e352b78cce4ad62b485f8a5673dc474b9070a553075c0e781b4a33f0fdc1d044839aca18846b440d98906138206ac0d501b1464634c919e84ff493c13f4ccb8d2e46425dec9d508a901b60368276834f069c0cf81e293834aa474b45a180222ef2241c6b30b41112e79f8483089627024c1cca9185a450c665436586ca0fdc1f78982a5631794804428d84f20a324e0c5df1e69124e24989c09e5b07e479652af82861154955c69725554ab674b88aaa3430f148d052ab8d3e1a9c4955045a08a06ea954d2a913993cb60de8f2d15294aa685a87f6a54f3a8467e49d58d3e1a9c355892a91b7275413d44b98bc617dc46788db097238ea952cb1b09e5243e6b18ce5032232a2164c2c9058e0b544874ae185020a545704f0f833a3c3a247c64d091d4a8e0d88f4ca543009402287eca3eb188c3128cdca2c7170c11450afa15e123a576c6c722c5260676d867885a72bb416282d3130146f68fa8f7888730cac21c8f869e6f224c79b4b7b81362dea592c01316492ace7ab8ab2a35302fc05b88929faf2a6c7eb4165817e02dc0b251a7a37a46628d2d1a9234a469a4b2cc730712381a444c01701ba493a227c60b089d21fe43f8889058e25925a8cae505122d4294fc1b907aa06d247cc7f911f203a294ec56d07c10b2643382c910f14a6e1518e06938b271444b82d7132946a670191a918cd160687b865f1636160294cc64706294a5e12f856c98df31bc701838d18cd31be1c3838918dd30e663982a7187135066a082871ae14a5694a829d050e311294acc6305063142634cdc11a960a4470344bb98d212ec63351c98146419c8e448d59bd63a846a448cd919a23528aed15d0d450dbe2a2836ea527493c13d5291807a2882641c38d19054a3e30d84e0a51b0044099528b83a24a260ef816aa50f155c2ba47e5839e1f92942c521240d4a0e11b82589453248c279436f97420dbc514852905814a062cf9280889f18341ba42bd857a113c15d528181b6096293fd1f5057941be2b3856b0d450ae664684d1021e04340768fd684ab0cfc19e82e920de3b8412a84e105722aca78fc03d21b13b7678f8edd07d947ee8fd8cc8a4fb2d240974b05a48e2c1293dc24f1e313bbe31586291ddd45762ec866123a931a61c4837b18d13bbe3548a6323a926ce2498f94933345746a44989a49e09f246fc27b1d9a4562176c2ed05de08cc77748d591aa262418089b2919f237c4cc8309119d28f680f8a3ca48f13c492348df860a0c0c46f473188821cc279ec9210f162512427c84f10a6117c40a4cfba49e3cf2146c28d19f5235646688d4a4f3199c32f920099ab060466a5277835206840f151eb8d4e47aa93ac27d1d5222d2927c115249d49ce28d8130a4e3389c1488dc8a4df1b4c36685f696471b4c5914d0b9a1635541478dc8a4db143c56b865f0b0d3ea627d8fa904190efe3308645077e0f82935ce750bba275608c811513aa09e251eca3d063149a644b812311b1499e2fd85699d52298a2b2c5650ad13e9e8d684fb1f4d4996337882a9c174994701837b1c1549961c083871bf5496e018925aa4c71a641fe462f8d9218ba930c43310e1497e0e783fca4030cb4900525d978a22aa257c4af0379325e0158c96a4b700a40168c9ca4931b24924525991ce239422f8860a48f13ac2c344458b0a1112075c1cf01d503ce04980f2954307e45504b6183be2d82878c5af21e14386280839c8e9b167c3a6453f8a7e4382457c02b115d44ae2f292469ef705147bd4b7f8d9e2dfa1cbc397225519261cd87a280db1924036525789d610ea92ac07f00ee006a2c0c5810afa13ca359c20f0d653f762608fdc9f8b079c7e24bdb82fa2f6a079c01501e546c618691b0a17f07e485f525385420a8c68742bf82920afa4cbd1f5058125d64cb82c512e912ee1c18dfa859f12ec167487f858a0b4443f5251a2a618c2927c11903c510f600c818508792aae0a187490d562aaa4b8c97108a929e62c98a78929f133483f8467129d391e48e82d31265300e306915a97cf2f9c43c82d1125124ae60184e0918b2314723892aa49b21ac499846b1261492e365867ca493438c317865f09c1491e1728278a4831f04438c70f10e2490443a524594c63f1a921c64724414906438923f88c6253291ec6a10cf91aee36086bb12bd23161828303118921c6387845b08d221c219ac6c1066948de4a4923712891c3e387886aa4773b8c61251bfa37e0c7a91cd01f1e921942359c4210d6548de22e8940a46b24b4919c94908ce2512918cb1b240d3f360ec8fcca45f0bc40c08e8105d9489e2879226a45b126446c48ad914a229c24988aca45709ec52e522991322c0a0a7c73d029d489e53185f295572aac87a84f2992f00bc64b49d58656078a46dc9d511b63f4446f4f5b89ce3d6a90bd21717114896449801b0a36059a911c56b04793ba611e823b09da3ba2910c6cb0cf1487e4b08fad1335487654d871e93a30e241c189d0a43747d415f5219807a42f2598c09f1661)) (q (ReplayFast.packedGroup 6 0x4392629c521072640a2627c0730b8131360118ec48ceb31342df86710cea313c8258c4d07b247a44de840107fe3092627c59f25de10141334c4d8806038a617c4b703792f6e02680dc93a30dac22b495787120dec64546bb92421aec76e40b992ae02e462749839e560f824a7c791084d22ee03782b88ad715ac11f4531928e14c44a448a389ce13ac8474657a172038c2af46518caa271a292c2f91ed50f6633686650afe24aa17cc5251da90ac620b841300de302a100c3d90ca1067e4998905123a0ac443540d18706393a05cc3831ae502ce45c88ba81031464109406f81024a2c17c820100de02e405988a280df0be4451812702520344111808104ba09940788413129e067c285903517b631342a08eef00de17045008ee107e247220cfc2f90cae12cc0cf4657929e0be44e888a2833f03446298c2f129e104c45192f905f20804040819f250a46041e982f90316037c8e3816d09ca24b458e8b83015a260c32b8c3298a7253c20988a301a203c417c826521462ea69298e6693a304a4100806f25c9253e100841305f2020478780f10f2a0d54488c92d1282116c4a248a3810205a2068c08101a102ce09380b281a30be40b4841301a239c42e0825d2411034606885c105f239c4100825d0452290427384ef015614ac91c40d19d86097406882d3a0e208a2068c2f904c2080476184131dc618cc1aa894f20fe0b4c25d40b3816603445d445e58a023dbc85242f981fa0be4100928885f303f407d816925224be41008ee30b820be41c98d7885f34a4420984050bca2444285820102d605040b48e7704c209742e087e51442004417c92b716a643c42a086290d510be606f8c5305f2231458e8b831e66140411d829511452446100816b028205a473b825d0b821f9451080111e31179620b84050826080412e816b028217040b487e51442004448885e51ccd244648887e5040209740b581411dc624b41008265184a1b2494989d098a724b458e91e50506314a78cc50b04c20994488866b237e334c33189231e323bba2f2d12b00f217942789194a41308049049122a52308040b581411dc617040b487e5252208a412e8a4109ce13bc2959239082e08a483883a1184948e6319915b0bf50dd658d8374a29b0e241c38c4e989b428c7e349d1963a274462644b998fa12e262fc50118bd36960228c64997b023c1d64c5b894a48e2629cdcf18b60dfc6e84b3d8aae4532451ccbd167a2e146d28da306fe314a0b6c8a302d94c0602e801aa5ff144c89152fd89e22a5297dd1bf05d50366336866523d2094c06c40ab89ce02aa960c64517814ade2fb82650a1e101495b445993aa1162949d24f252522f645e830312390be617c8f33119d313658e92c106f63132979d2dd01c53f3e1118fcea5274a4c754848e9223098418f48bb92220bf445d4d6d98960e346b64f839ee209649408f82a59f1a7c34a926ca413482411452a589f618943e4509f89de13ac2a892ce9af34a14647cf71045113de27b909e98bf317c6bc84fd1af5317e27d84f709ea35f2626cc4d18be0a446474957871a0e0462641f192ae4bca0c1c18303e1245e0c1891703da20fa48bc18303e2223a461c8c312ba0c0448b51fd876e13ca740c7c123f91fb601285070fd9217e27c8346851b0c5c14641f183ea07c2247c48f1d01209656b92a48257067409540cd818a033441246178c2e2ac2405c80b10bd0b36166888aa19b381c1488dc093cb12f426084c313c939b68a990e31561374e359821e8a6718942994d779ac6374c1418df28b7316e48664d1b9cda346c14c82951aed4a6e20788aaa0030a5494d4979a5aa2662478c8f112f113160ec84c496a340044cc4ae195c22d427d5c30d1f554a0e3698b3281a7034c941496f861e25ba3a6c0db0e994be61cc8f1ea3db0cac8f650158bba405230dc6970c350d9e27583668333079c0cc4cd38cd6334a5d4c039175128462858a10898b072c2624fdd864a3f7289bc50f226d4bde14e8deaa5e725744a9849711853b764a388271dba24da977cf9f16fe038a084c509021140b644f89db08d6277a4e0c40f205a096c4e08fff00224bba4e0c8ab1382266473392b1025d40b613392f304964bd41eb840f078a0f4c0de85a108463dac73392ef1156273403f902d072608a2979c3d7081e0f4c97992f5825e2662979c1bd11562704978d2b11ccd017e1c9805ea5df266486b8e66a5db266403c8e6691e30b5c47852eb89322512974d21b032a064c64c52e7865246445bf86cf11694b967e081baa5c7099c970c21904b12c8659081dd20094b7e10a8c20a4f749ec270521b9a0637cc0c88cb8821b043490d52b1822201e49588276a5bb158c4c88f9ea5b709ec13c81191e5d4b6610a8266a4a72a5403c8141157943be10a8ba09c7735647508e069a37358c14e8e3a9333266468d925321de3392929c299052e33b24ccc999054b494c6ac82a519c5275634b89d4a5af0e4c1fe52d5952a399a5fbc1f517ed39b67368df28abf157c1784d1b85360a5414e8d1aa5a7088c968c051043d4b3e10f82289d4b388c3108e1e93832704752512ba49e09da0bdc17b01453c768958f1d24054b3654581b6a04708148115045a08a39bc02f52cb8c22051a7bec1131ef94b260d2819d0e792e760098b9c88f313e423c448f865609da0c3c187091d) (ReplayFast.packedGroup 6 0x2f1c06b80d523c6089478b90088a7b1b4429e82ef1a8f39dc775453d8a7a3c5a69dc2671a03092c1144cf7a4d60bca65bc5c320de3bbc1fa851d849e1472095c10f025532c66d28d8698b331cc1488c5898c73bdc924435f86be266262ac0291f4d2e8e873899896e73be479740d389e63c9c0694b6d8daa41b2554cb0922c9210e95584508e6f073c0ee816688bb211c421845d1089181e00c801104663082032cd3b1b4e019414d8cf680cb01946d34067a25a3dc2032c0651b5a00f4037828321ae3672032c0651b62019c1bf837d18aa089c6d940678c0e01946d880470a0e037c0334065882601946bf84050a89181e07e8c5480cb03f406f8c550046369c3038db700ca36b445d86f70ede03ec0e08cb080cb008c02287370e561bd40ae80648e6f1cdc289803b196242941e78db48e6f008c0ae8399071e36cc9528db08db705a44304607853a369a1c8c0530722021a035cd470db61cac3b6806b1bba172c303838918c5181e36d872b0eda351c0358ddd0b96089c1c38de680d7181c0358de91a8e140436d87270f9e1c8c3b883c1079a378c6f2808f1d221aec24b83ac80d70f3c6ee8dcd00d636146a387371bce089c63180310db61cac37a88bb87123b6239bc6db0e4a1b8403587371b091b6e36d8de71a8e22ec65b90a51bd240346ee839924322db245dcd4707a240346ee47379552373236dcd4709f6403459b8ddd0c0f0f4465b406b80d6088c6f3406b80d6373410a825b0a5e18cc597406b80d6340445d8d4680d708846318dcd0446379c6a38a810e4a1b846cf85a300d6037c303826680d7351c1118de715021cac37a8ba300d5181e3038cb70442318c1118de70e6e1b6c6f09071225a3dc47aa8b73080e3b4445546db9a8e2a0439586f50e4600a41c2804721321b6c0a881010eb23a846ee406b9bc244b47b8837902ba01aa6cfc2231bce351c27d853a8c0f181c7334c9380de049c59246079a8e181c5b6cd0111770a6c6e646078446379c10786070442318a303c039035a0bd46a38a810e463a2c3b888bb01823d1404c8d9f1bc641847e987b50c0e3c2a45dc1ad16da22ea39bc08f011a378c5fd8d9e898b1c34026800f098a068c39e44dfa14a15d439284df21391bf604687370dfa1f3c84080af06020e72644ce3f19260e1c6444e3f87120e347254dd792560dd2647cf6506752e4e89988aa971f177492990d693031b242a0854913011ec607387b1122d2bde2f78b0894531a5c6eb49f98cd219845318a288c4f1b04313495b8c8e2e4a4aad2cd0379085e10b826690bb099c128822890b33c9c13348578802433a3b4c769069d08ee120823b09da159c19786a88d7700a48348b368a6f2e3c87045119692099a0bdcb1f1f6a0e72075c41b0b7e03ac8ff826701d647fc287850902f613ac2888585063e4bb47338999042a044431f82288a2303ac10291ff0a1e05ec27583d30b0a135c18f869701624bb2075c5bf08360f142c283d30a1e14240bd857101d61aec20d85bf0a2210741e280eb04ce1a042c283d302f6143c28484eb09ce15c41109063174218cc29b46bb84ce18cc2758229042a14de18f88c51c7e14da32ed063191d06165d0811a81d727e412d85bf083640ec28484e7040603ac1148ed11edd03ae2df841b207614442c2850f02f6088403d8073030a080c2df851108360f1420e850f0a1218cc32e922501d645ec612465d8c66033c1fe86a70e9230920c2c203083a13ac273906307ee45b43ca9225030a0c7497645378a6e4bb2288c40f0b0a144229bc2f5063a3dac45f853710b2217457b88568a6f079c4aa895b0cba257a18dc31b25a914462df841b0a1e142431985710a2205ec81a83ff0a6e1aec4e0825b063d1aee042863307423b941a986ba8a6f0ffc288850920fe021429b83a0a0ff143c2848633115535ee8a586250c4635ea81ac5bf0836099c28785090c66139c288847f010a3b44969822889730ad410f441b87a60984037817b025e143c20d83151331106e1e2850901fa08a412e850f0c6601bc28884e71ed612e420d83a125a222ac898912c8973143c284863301fa05ec28885090b0a105c18f88c5097105ee287850902f601bc2098417205318cc44e4493a01e124c4e14f6f8b8229020bdc50902f6143c3198f6f08fe103c6a24f6f8a1e14243198b0383f23b8c7228abd881e48da0bdc3d30a1e1424319817b081e07fc80b83d70d2e1a7420083551d722e743a28b0303aa115c441417b82f616fc4fc81f900f602140398fc107ae06ec0db8f6f0b0a057c0678abd062d27e6284850f0c6611fa0bdc50f0a1218cc2df851109d613a419491ff03fa0f5c1e983c51f56096c11e817b13f20ffc03b807f1382473c7e085a117b648a24fcc1fd065210745ce8745160640a40de8a8b13f105ee0428f6f019e05ea814c1d7006a0674043861f00a6498a7b7cf6f0995407e5d088aa9fd711848164f6f80e63e6a7b1c15f154127e64fc892c8b5f1b2c285865f0afa16bc87b8a289e333b3480f8fea9e1f08a428585411ddd3b867cd88aa9313262413e801917b53b761b787c09dab0e4c8534ec58a320e92761cfef24f535e62b08720992f496c64b49939326461a3f1d1870fc63d8a486c6c9137a15fc9284447924e01bc132844712191fce28587f28d331a6491e4d73a072323a645c509227a))) (q (q (ReplayFast.packedGroup 6 0x6dc352832b0d3a0ca433b831913310cbe1e6806485d3090c78f8064859b23c416688a0855b13ec59b42438822104c81d415b85d2206c405415580e601ec00d406580ca0554585815b15962f5c2d7415b82aa019458582a7183e2f8c1478b6682ab0554572815b0dd105560aa86e9005614cc210415b870e3a820aac54d11810196121815500ca089c5188295145505568a186e880cb367c3748243044e019446085070062083406fc72b0eda3c42032c6e91b3e05541218ea10a0e00c410687231d162f5c17a852f0842077c0e8832d065e0ca41e58ab320a2037c1e28065143629b45348a711506220415684470f6a056c4c9890280cb037c2838031041a1cac37f8b851eba01921e5c38914a5090e11386e91b3e297c12180df20a1090e2108a23008a00ac195832f0796412c1218b1115f23ddc80c837906fe0f8c7748af2879700ac2108a2315ba423437d8ae50de222ea0aacda5044e1ba42108a9d14462b94022815507961b8c58843cb8842089c511804515ca2a7485583cb1b3e25ac0ef81d1065e2acc8288add01be04143778bdc9b4b30643744d9f814a15362a683ca9a53248c31a4cd984b24a0483c4ccf93aa25c2651cccf1a32328c0ca8d28999f333c0c9818f19b1333e66781911c7136761f083ff219d361631089489aff22743068870849316341244d758a2e0e0429c4cf789e63b6c56b867c992f340411f4c4da2b23a5c13d461b8d4e186a1b3c4f106cd159e3388c4c892f140424b451d8ace1472262c54d098922ee01288ba9887416467b40f38a9a03ca402c54d100915ae2b58e5e8d37153434d4b8b8d9a310a4e8c39517150e4601b8390922f18544e844cd868a325a0c1c917099a060a5fbc5631eb102d613280b4818300e40608b97834615345cb430783ee1334183806f17ed34c60fc904499f70cbc67d4d2f8a163bba695c50b2029349e195922e877f197c1df461b8d56186a690c54d1fad343e2a6921c8b031b2c2c042b98a9a0ae267bd15d1e0533d62879278994b329c7508cba988719147fb4aa78da618d4591920c89a307e497243e5807a39ea174c1e503ce07a440840d9a0960ba40ff820501b21b3420783e50836412c34f926d0cca4bd220dc585154e248c48643e5a3fe340405a826685d345dc06cc0eb01c502d607e825d0836158c11f904b016a00541748f9f01c60f943368413080a2a9c1148ca511d2036205ac25d19ee158c11f8019002a3e7c05a92dd04f639ac2778229121a104c85140b599ee161467a81d5039a02d41e981bb188601bc12e8563047e13444cc4cf58ac6097411f8f9f25ba005400c8cf5132d33de20d80e299eb39ac279821b04f533b6974921b1986063c6844ca58c8e19b486982289567158c8258ab2989b412c87b85dd049e4b72621c3e70a1e158c62190dd2096197c333892309e6177412e92dc988709741f3850f01c6310c7fd92f298871b242b1865f22a61acc07e82288c5f1b24736862e86e71154229852906e52f1e45f92eb12952dae0fc91ce87bf45bc1ef92a88bcb143c2c3400d989a1794690800d1a5e2f1c5b58c428a6714642994bc7801a2f1c6974b6f8ede1cb4540400d96de003469885e51a42089c6528c430dee1dbc8c14b6f8bca34841c4838716dd329662682270446310c67a8ed91a1d31362f28d21006233b25c5c3ef15f900365c58c43178e34bc0068c42978f33b42f286eb1a412e2e2f28d2119da00c41138d2f16d7088467a85190a66343a2f2cced0782349c1e68d2b079e34c41e88ca51f5e125e04790a516d6155435d84970bc91f26312815d0f912dc60ae8c4c96df310c1138d2e96970f0c340400d879e34841c48d0f02ba088c67a800d19d901b67668ff11f0e01b2570c04720ee410249cd1491ae9214e7b8928112723e0a3c9cdf31be236fc3c98dee8dc70e2427f91928d633edc34c86a88a9b1534195832d0dc62d422a6c6b1065a39dc07d822720764a2c2a6885295b722ac20788828d631ac42088b4a90a70cb4194885310fa2b845b846b1a5fe0cb473b86b1014a42fa429d04d03b20ca40d691be8d631ba405286b1070e16be5b382831715111e13284468873086c8de42e78a1e16bc95e40a19d023d2204dc0a1013604f611381688143026c0b4807b03f2026c0b381691f9618cc78b81dd047246a48c7831114320cac77b82e70da2298c7ec90b30c16124417082f516de04f40a18893014210e443b906306aa124c83a874f9ad60a6c1418cfd070e33fa249ce0b09250b9e04d816900f6026c0fc81671f9618cc78b81dd047246a48c78b6f00de0b9c133423982fa33da0dac8531f2a20f204dc129024e05f419581f900de14f400a874f1ec6026c7d8860f044a467431a409b865605f43a789f5036a07e409381290a7a024c7378fab00de00547b1809b1f7608e4327843d14ba17742f0919d0c611d3e04d81f9065605f409381290a7a06d48ba806f1ce20bac18682390a9a153c3a7874d083908e63198f171e2610f204dc1f9065605f409381290a7a06d404b809b046608e48098fab1d9e2b6c188874f1dee18cc7878b7714811d3e037854d04cd14f63a78b88836b049c0be81b11e0a2f1c29e82eb1afe06bc0d88129024e05f419581f901ae08cc0da8b889aff01bc13342eb82fa4ac41754bc78252049c0be832b03f201bc7d88e711d9e) (ReplayFast.packedGroup 6 0xf3c1e283d701be2a145d88afb03de1dbc3968e9e94d712fc25e90fe86fb1d943b587710f4a02441be8a6b0ca6038a524c4bf097a28fc88e8a4894e329c48804a999d76419252cca93044e287224dc6d30f950df625f84bd093507061be906481bf2c6406f8c23038229641e78bc9078a2ff41eb8a99071234ba0e0c0df184619245e48b191b3e2ff41eb8a9922021dc43b281c09b3f037c1e28c229a5f141c88b40df81be2c62694c02b09fe0d2a60ac4c30982011c1bf835c94e31dc43b28a9081bf29c454c80df17920f341e08c15092e2ff206fca711532037c53890a515313476261908322221e1a538ca7107a22f22538ca71078e2ff2538c4c3097e15541d3903d0f0d1df63be910488b306f47398f3f08b11d2678a8749040a1b4c5389174837305f418681b886770cec76383ec9a33089c71a4d179a3a0e0468f4d038252057c3524c8580f601cc3524c839126078a4abcc83070e255a641cc8307060e046424c839906390a553c6090c611ace04291b88b3b0f441d0451d87463daa263c907059621ba12bc415081e095a16fc25304cd095e16f82570b3a19c468184b50962476436684d70782072c0e68351002646fc2ee8e750bf247ac31a82232331095e2ce905b05be167468191d90d9a103c20084c704ae1b3451086630d6612d41a8800f09e617e418a8b53046a2a9a263c66304522b2c491851d16a50b7e68184b10d9a131c1e7867d0c86191c120801105bd33b667688be898f345c25891d90d9a105c13384c70d424afc12c44c789621b342634d178b3a340c20b84b123b21b3413382530432288476d84450cf9344e689867e9a2b0a0c14e806a8b3b340c20b84b123b21b3420a840f079e19fc33b900304ce0d440088fef257e16725afc59d04cd0a4e1498b5f001a0a3c0354b5f85222d7a688c5011a21344e94c86768b3b16749704d1189fa356267bc22119ed340e2c284b10d9a144c33b86470cfe12d48ec831499ff384c6aa84971c4933de7bc808699e3048c210406580ca34a220dc065083533960328cf6996f019465b4cd380ca49ca29ec0650a79318e0328c628d63019435842e780ca0b9a64dc06525912dee0328b7a93f301944fc4c8b80ca375a421c065108509560328254931301944c44c7780ca3b0a1ecc06507b130ee0328c8a983f019478e437580ca0dd260ec06525692f8e032928e904b01944124bdd80ca489a225c0650895069e03281a697af01949574b6780ca481213fc06504fd1606032858096a701946974b1b80ca4a12588c06520dd2c2e032924e95f301949084af380ca4b3a575c06524e92b9e03292768acb01942b2456980ca15a2572c06524252b8e03291e892570194495414f80ca053a56ec06524612b5e0329224959701946694ac580ca481a559c06524292a7603291f6953701949014a8380ca4582538c0651d2529b603291d094d3019486a40ed80ca03b2531c06516a528460328a10888b0194222400980ca002252fc065163516f603285bc94a7019457545eb80ca17aa522c06515cd29060328ae29463019456b4a2b80ca2b1245ac0651169288e0328a9a944301945314a1b80ca29124fac0651481260e0328a208f2b01943ca496b80ca27d2491c065124516ce03285b2922b019448a489980ca226208bc065022d1cf6032873c8d53019435446a380ca1a8a28dc0650a35138603284e083c701940f148a78e1e48fc453496192c2340460b85ec92c301942fb906f0c562c24531824f0bd9240e6f58d4922863192478c033242d177e0328ea90bbd2306821929c91130a0c14d8cfe910324cc16a886a90370a7400645318a6224b2405c06524ea006444448038dca260a0f6c1ed1f2d1bee0088e888de31bec78286f08f4700d473e46fb8c1e1bec8ad91510e770c7c399c09b062d1bee1118fb08de3292c7d8806f25b10376032909501ba49ca374c24f25e51b8e2a78b328d5701945bd92248d4b01940fc90c88d3b019493345e587620ff22d7c0650a1218ac314854115ae454c908454d9cfa3cb486b4447888e0e0c1bd8c74888f38ac1c48c76884333942108d11065634641e883c1079a326c68984971a2910862108c3b0442111a232c4ff0e661ed2223c4211876111c2328ce5006233c41958d1909fe340c1a5832b1a3213fc3b386e1149911962108c3b070e111e1138d168843450c67243cb80ca4912195cce506560de41e58ea11a210f2e1e5864918750cae1e58c3b0f4634446728ea11a220cac1c38d16879733941e7832b1a2e1bac688432f99ea1792196d0410e761194839432b879e089c1118d11187633c41c48ce50a0e30ec022919302ba340a194c2d112390c862028fec86370a54140829719c1058e039816285d30c841938960851b0de460e8d451d1e48d2121c5b51fa9077e039807b1df1017e1cf805e83b341ec98041d184f63b3400b8c4d1e45019603283cd03be090c0328421041e1a94195869d03a207641948229006e40fc85e867705d20a3418d831703750c6e121806503be108410782290b2a13ac81f832b06520c6a146c32b048601940ef8421041e08a42ca903f0d3a1a9401b90bd0cee13ac196832905190c66047855510050ba61e8806483bf414420b82e900de090c0ef86ab08aa21c2174c32f00ca1434121835107820f3c0098fcd22ae41540e881d905d2)) (q (ReplayFast.packedGroup 6 0xef4287850b03dd0ef648b83bc89fb072406f84c3097e130425e851309fa16dc24883c10f921ddc4e789bb139644bc0bf83bd0b3606dc1b5925e8eef124450c80df071e1ddc1ff89e48eef144c3bb47c989fa286426184bf098207fc0db817f0f3a0e3c2039017204a278a3cec4c3097e1e1e20089b88eef114c2198bfe8b6f07241e685b68ed3210c89f8aac8b6f13f40c5801d158e009c1e08bef0a0b440474a905e89fb00741e083cd09fa16dc240819117de44043bf87730ed214145ec4481898612f4240840f07fe238a2dbc4fd07822afc880877f0ee61da455d8505871e1fba27ec0df09fa416c50f44fd879a0f0406f905b1491120626184bd11ae100446e41c98fde00740e4848101be0df41ca8a3517fa2a04577448181be0df4391877122022ec41f784c3097a103c49d437d871e4bfa0e4c0df098612fc25e81c9175a4bfc1e083cd081e0ffc4f389e51ed61f04875898d12ee09ac5ad434f897e12f40ca8659094107260e4834f08e61dec396837d16322f0a239c3610ed214121bec1c91b990d3e0e4834f03df07bc5e1434f83922efc58c906483df2efc832877b0e5a13d461141c981be0f3c97f83c107320e6c09c87750f0244045fa8a3f17f213d400f87c9170104e68328769149d007606f81ef14b6007453d83cf25fe2a5c1e08379071e0e645428a7f152613f4882401d839229fc1a78a8d06fa0074544813903de296c06f84bf098212f43f78393072a2a4c50e87e70eca1dac3c8879b162e11bc537861d1cee17dc09785a1212a3a5c25a8ee0869f2984018834e803b037c0f78a5b027212fc26084bd206604bc00e80350316298450e850707120d343b2876b0ee21e6c3d2848108de2a3430e849f0ca617da0e4c1c90dba1d941bd847283930dec1b08c1520ca29943bb8a1c8273130c26084bd02a204e453f837b039211c426c91350f2d04e609c8a8d02a2130425e837d08e21e6c3b584738b9629821bec38707122a4c50e89e106f904e609c83870712296209cc4bf098204e454984f908e61e5c3cd87710f221dac2408a89069a0014213448183de296c06f85db09022a1488283d3152d11ce0a884728273054426084bd02721e742384139827229fc0a88787143a009437b839303de296c06f8069008228042db4787827229fc0f78a5b01be4b1c2dbca731886298414a8a76827305441bd8139143a16dc3cb86dd06c241945328777844a2a4a2dbc15106f611ce26084bd08e104e61bd802502723052216c5d3021610b2221c3871e3507be26084bd08e629ec01781ef152613e41c3834d08861dac53f879b08e2055c50e8503872a1fba0f7c503073e0e4c0f74503844e11cc53d811f098212f450e838902ae270c4df9023112d0df606f850b0d262a14530879920ba2a5c2db837c88e7037c26084bd20b6144c50e877702ae29fc1c783c106a22a141e7800f0fde2a5c1c6910515261e0c29090a70f36100c854847288872a64221434f87a60f0c54b8799150907be50e877714fd037e281834f03de1e1c54b80df079a0f04546911315091e1e1e885028eef130425e815707061ddc3b4c4c309823b22281c5030f0e037c59f802516c61fa414e87688fd31e1c59f8503004a1fa40f78b0f18211da606f81ef0ed22e425b1c1ef01be2c1c3b48b12967f037c0f78bc30f0e2ee48898bb1069e0f1c53d45038f0e0d3c0f780df0a0629ec5e18bb922260f1c5d84aa3809e01345cb450395461e1c0f7850318222c1c0188b0f8f3218861e38bee8a0707bc06f85031b4a2c4a281c0df0a0644243b486210f421e9401887710ed644141a3837b161a289457d869315e92a8e3c3834f0fd227860188a608ed3140c3b447e981be140c1a781ef152e2a343b4c7692211024604c809701211f46012802f143d072626184c1097a0dec23887970f361b743b581c88f332c3c8824787869e07bc1ea83c3152e29ec54291050ee21d943cc44fda2321dfa1a7c0df1b4e13f43c3802b220e0d3c538876b0f4a44243e88beb078630023e8c78701be369c3e883c3005613f41a7876f0e5a29c43f447ef898612f44e1840113691fa68068afa8fa300ac27e834f0ed61e9488487651d162c1c1518291174a2d8c3fb8e9d05b642045a3478781be1e1c4f083c10fa2047c55147d181be369c3c389e1079a0f045f791090f4e1fa43d287d10caa2afc97c8bf509ef1fbc27b4aa395f60a9c55f49e18f0e2ec46d381ef01be130c6d88bb90caa44243d287d115462cfc6eb885717160ec44f04dd7a24a0ec488f4db18f0e36c26e6d0a515dd1e1e06f8da70986420c3c187a522121e1c5dc8db7898612fc6d984a51b6b10044ec4db3897a25123c3c3cd0986420c3c187a522121b9c8868c01160e130c84187870e0200a4153905f158e062c1f24db187862ec26d6ca43044e30121b0c4c309820d82535c08f098612fc87d8a6a9b4f07bc58981ef01be369614e8b909b3f0f346084be597ca130c34983ef14aa0e244da4d2f8dba1f0c6ba4c23966e2bba5fec38f07262efa5e4c4c3097a103c1ff89da96331dd43c0885f878a44045d84091967e02445d84505964e089451a41ef83de0f3c1eb80df01d60f4c282850314e22a343108a930b6e0df43ccd05d14c1188626084bd0c420e1c237879910bd141653d91010f0e1cb45778505166d07260e4835c83df) (ReplayFast.packedGroup 6 0x103c0e141c78682071c1e281c8838f00740c9802b097e12f46088c1b038e44e422143418392064c25f84bd078a30440e3849d0f4a1dac3b1837b17c90cae60a8361143e089455241c9803a072419591010ee21d940c4819320ba13f454f432b839206240c9801d097e12f45f78abf032212743d2876b20ba2bea0e4c1c3094a070c26184bf1b69070e25e84bf12a6070c25e88e701be072425583d30786124400e8193005617a4348868d0d1212f488f8a03080627fc60c832b031e196c3fd87dd15f61e6453884f90b510cae0c4801d032600ac55f879915a107260e484c3097a100c49d42fb8a1e199c2bf8a5f09e507260e484c3097a101449d41c98386064c1a280df098212f40e4836b083a0ec41f0850f117e253457982fb090e0cac2ed86711fe6161c30686d514610cae0c4801d173e0cac5358ba485f7062400e818f032a2b1a0e4c1c303260d1434884c3097a24ec4ac8925105a3db41d8843707c215c47d141c78312007456881911821070e0c480df223e100c0e183d3037a449453a8720838712fc25e81c3095a27da0e1d11f07fe06240c9834501be12fc25e8a1907c20fcc1f783b109420ecc4e7845708662754506850b08da255c64288b283131c042db84a9023e064c1a280df0bd21a340e381c30d1212f43a485db1e6a1e842a6840503920ef41f0849103120bd47af8f031f860fd422586d505f6196c3fe87ff0e321d840cb833911a50bee0e38689097a23bc42d8fc5135d06262548193068a0ef41f080df0e021d242ed8f350a9a072417d834103121dec45f43418f8239da17dc7010e9212a40c9834501be176c79a854d03921e8417d81891cee04bc37885f685f71c043a484a903260d141de83e1090a15341fb80df0bb63cd422681e307ea112c2db81c90f4212f43bd850506820bea282c01d032600ac2828b9e877b037c3a487a122bd07262ed84ad02fe0f8428781c91ce60ef22a6c4bd0b6e15323d0c0df0e92176c79a87010952064c1a2864517da12ac0ea83e10a1e199c2bf89d509e6209487a4787950604a406a4749895216dc38087490f0e121c244869f03aa11523c3c70109523e1c2db84bd095a239c3bdc701095612442db811f01be17a434681c703861a2425e877b032e1c643fe865b12b91dee2db8701095a12f425588c28e93130425e89ee8e0316dc89246af9d0a10b22dbc0df098612fc26085b7040a1004357902f13c6451c8bb85f68d5f103c06f85b7040a1abc2ed8f350e023a6c2fb46af895216dc20084a5090e1abc34f8f148e0318343a445b7898612fc20085b7094a27622dbc0df24de16da357c4c30982275a254c4a90786037c93786af1e8204ba357c0df078612a493790168b771fd41aa90948b0349bc2c085f722ea16de80b812e8b0312d47a1812e895312f4254854d898624ea254c0df09520ec481744a987de0f0c25084bf097a1144229869f03aa122c4fb44a1897e130425e89e507622822240d0eb0bba39f42a690d70622026c2fb434f971e39f20e4c5db0b1d064e00e81c90902064c06f83c1079e0d3c82d80df06f24bfc2508abf15a2347454f44a1879a292425484a109fb2c1c5358afa895312a460844a1897e12f468e8a8117de1cac0c887a709390d3e5fa8c1b1a3a2c320c9c4810782037c0e4837909024bfc00e84a103260f341a78ad117f2328c0138504869f0f3c2404193894212040e4801d01be144c1bc92ff079a16042e1822301be2afc5f78b9f165a009c0c9834f0f421ea436e870106c22c7c5e78b450a4232dc2a844a1890240c406f851303920de497f801d097e12f461384fd079a088c2c08abf17de2bec5968191214a1c8c39586dd0f221bfc3d3836121fa2c7c2508bcf17d62d143298521196e415a2c0cd1d153e29ac58344fd8b86037c97f858109fa367a2c0c7210b5e2a3a27ecad1095329ac5fc448183920de400e80df09fa2ee42408bbf0a16170c1118b270b6e2ec488087830efe1e943b98361175a14842a88aef0c5618a42548bc30b0228c486e45b78b862ee406f85bb0b6e35e45e145b78d5e088c5938521175a0d842db877a8d5f170c06f850b06f215443158629044e159451a838309e62d4c5d685db07f61aba2ddcb99078a2f0c1a787a90b6f1cb46e6458181be12fc25e86530ce212840ca8b988903007424087a10f521dc4396885f1b9a2f0a240c1c9071a28d41c08bad258e14bc1bc80df0b6e12042c085bb0f0d16de27e8bb9003a037c5e1834f173216dc4e887c90cc619ac52f45b7803a16dc5e147c981be2ddc4e8448183920e3451a8381175a4b1c029852f06f2037c28783c50eee1e1c3e48ff308f6415c2e384808f93037c02992c70eee143c36a90b901c62bf41fb840504ce088466c478797ba303c31a47778a1e199c2bf865f191513f627e83d3178513f627e801c8b6f12a457744fd95de0f0c254cd1d176112068948b5883932f240e4436b87fe447a0e4c4c3098212f40e489cb080226da0f7c4a902fe07fc0db41c9839213f455b801d03de0dac5dc819109010dae26184bf06d6100425289b886d712f44e141efa21e13f406f84c3097e12f40f785b7139e26ec897817f07de0dac89b83e08b6f072426184bf0b6d07be0e484c3097e07bc2dbc1ff036e05fc3c341ef89fa2eb40e48a19003a037c26184bf097a273c4dd912f02fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7262f886e5038f13b40e2c4b70d6106de0eb92a90ce606da000c0010dd9070e00087bc838319ac33184e083270f1c2b7418f98161b8c83e41898d460f2a0c3d2a31451013e0278fe8827319141dc412d82521a9206fc57f0b06148461d40c9a4c2227204cce231aa60a446e34091938648b44e3405b8d6a2f1c83a405786e60dc200ecf170b7e1b442f882650bde164c2708a270c16438c02b83c70ade025c5aa8ff50039015e368859309c2182c2df8057078e29e202bc5bf0da2025c1ea895b239500765c69162800b05fc85740038a1628842794001800a000c01780010712130425e815708e21e6c3b5834d09fe015c00e83d71625000602b80011449015e000800300ae0a6c5164057800600141c48157031d000602b8227003a000407b800b02a22c340018005005e130425e83872196110a02bc01d078e089c00e80010006001401780f7001605440c7838717ea1e641eb8c1a8003000402d8057147200141c3822717bd016e0008003000a00bc26084bd16fa05641a4847080af000400180050712055c0c78af4800b000400e800500ae000c577829b16f1015e00e805b01bd000e000801d01be000c02b8ab71576016e289838f0075015e001801d0122068c02b80191cc2007202bc01d0346015c06f80c9003a068c0e580570072037c0378161040a36dc096801b0226026497f83c900b504b602b80df06fa015c02e80df0132458c2ed8f3506d20db420e40918006015c00e812d012204e40cd80091f3504e6001812d00de007401c80911126348204cc01d00722ed40c987830dce10b473e8b588123007406f80930132025476787951cee3efc09c83db01222ed43578b588273130c25f84c1097a12244f18401141104b602b80df025a03261be801d007240cc0648bb516b21abc0c9412d80ae007401c80df098612f40d78cd307ee16044ed405b89120d8a02bc001003a00161e88bac8007000400e80df0006176c00280391e6a36cc02b81391446016c0a1844d173606b40964139803a00e408985bb0035016e00e80df0bb63cd401c80010986024c04c8097069e288c2268b5b16860b745e74057840a07fc0964005803a03ec002840f06d600160028a1f0712130c4da8001157600741f78abf07ae2b443be9182800b00141138acc800b0e1c00e80011576002c0a8818f153d000e000801d097e130425e800315862aec0e180570016054402d8acd070e06242388005129e1e5a02dc00115760e542908693072e2a7c55f914700621e645f98ad080af000c56187d1143e0e240c4815d155d002e1ca80531071001e28580068007007407d8002800f14845ca400381be000c28581c100b60e240a88139003a00e400084bf098212f42e587650ed61dc43c8879b0f4a11bc30e800717a614841c980570aa2314c76a8187081a273a003c4c3097e130421384250016040427185c7075e007406f84bf097a07146468f610316194c24f86208007070402d838902a204e4001801d097e130460285cb0eca1e44003405b8272000c00081c900b62f7c6028395038d016e0e480030272070c0e08151073e016a0e4c0030272070c0e081510002293c51c839300b700c4000801d0392293c51c805718a6016a02bc01500ad07260008fe900a6071c5e941c18272000c0e08379071236b40e38031003a0f1c02dc3d7147e1e6452a405780b6015c06041c7803a00e434d8001003a130c25f84c1078e41743b287710f22109c00581010752006c0298bce838304e40c7c4c1097a432c2e54189898212f40c484708273000c00084c1097a2c3457a8b01072614841138a25004a0e240c4847108de054430e813917e61b9c589876b1e11062625f84c10f2e1e6c3c8876b084a13741a6400380020e1c00181890a062bd20c4c03103120e1c27c84c1097a0544865834a8313000c00e8039098a0e1c000801d098212f407b8087072a172c3b5879b08de18945be4003870e007425f84c1097a000c5218a250b961d943b587910f36109c238810102a217fa001c38709f2130425e8025069a1d943b587910f3611c40a880030273007425f84c11602001e21381010bfd000e27c802516de0d32000c001031e0d4c0038957000604e2003c001038206240e380068383001c0e081c786f6000e003801d038e0f1c001418986c2088459a40078002063c5df838120ca1dd43c081928003063c00081930efe1dcc0c44001803a0f1c0e3800106f6000e36e8765000e1dd43c084c3097e000c26d83a6800f2fe427f8346800300741e384c3097e130460a836106f60d741ad8007000213641a587650ee20ea451f82251659071e1eb801c838703ec00e4193803a0f5c1e38bc3220a2ec20c7c3d1003906261b08b27031241942398bbe83130e0c1c08a35044a2efa00ec1c9078607240c48193031e00741c3837b07122b3455d8693143d007600e83410f3a070a00ec189031e07240c9801d038e2b341e28ad11e221d9436e81ef06562aea0f7c0df0312063c0e38acd0a160d040e483ef224e148421791fc838f064c1a083870fdd063e1a081c30de606240c9801d0d22130c2008415038e07bc3f788e11336063c4ee41c7838610542008341038e1bcc0e48193003a1a4426184bf10ae26e44ce89e9077a063e0c7838712cd0ef60c9801d1e221dac3d284bf097a12744578b468683) (ReplayFast.packedGroup 6 0x1044132801d1442258478b8957149629a40078015002e016402a8b552456030479b86b510fe2352194c32910d50c8e132825f17b6321216ec411080615148b1891b2166303c8b1428da29a35b212ed03f0c65090e02683fc847f1d140278fe9009a030211dc1610d5508de2f18973131609ac0354225804626a210ec8c5040f402417f41ef8e8a00cc41c8b410f561cf20e8c3f317b506862018bda82ff0a6c40d414d840a3b3a07fc0971fe903c63a68f2b0d0103b62cd8bda81a70c0c4904083840e177454586730ce205fc0768fc70156034c041817901e21e8c07f8bd10de60cf408a907b02ce22aa07fc0f10bba2a2c103817f01da3f1c05580d3010603fc133808521de4a6a07fc20701da034c078841904422e8404288aa81e317740768fc702fe081c1d080d30ce619ac33887850452085415a82430381020e04183a101fe03c42058009029a078a069c6730cd619c4076878502fe081c2ee8a8b0cc62c5406985dd04f6006478c8fc7034208dc1d041a18bba09ec00c8f191d9a2c540d08be3072a114a0d0caf107c103b610385dd03de17c40bf82070cd617740d0821d15b20c3c07685dd0cd6081c0bf81a1043a198c33885f115b20b840e8830f1d9a2c5483586730822099c042822104b2073c26b907c83a309ec00b8ecd162a41ac1d08a5f09e607447a3856e843b17c410e820683432a2c04183a101fe102c0d0863482ff081c338841302fd08762ee85f90c1e07bc91c42078ce6198c10e82250cd6289c2ee85f10b263c9c11d8e9705ea23ec103830f22a2088c69542078de2183c13382071efe229c4f892390a5e1f8a11dc11d0fee0284292843a844b089410e85dd1d9a2c548359006844b08743398ad90cd60c3c78c80fb05ea3d0445f8907128624844a282c5092a1e3210ec21d1cee089211bc32307c10896146892c843b19cc335821d184a3d04441421d8c3207043e08e970fee19cc2ee811d08763dac1fd836e838f4a0419040ed8b262162069c0ed01a505fe2ee817f04fa004c13c851306a23aac2fc417f82fe004c0e3851308220d420fdc22904be374a0e3c2e10a26198c0e381c1037e0f042b741c78bba0c3c289885882ff0c3c28985dd02fe21642ee827b05c2144c0e083c123d505fe2ee827b0a2619cc33586630b26289c3c2920081a717740bc817f164a09ec3358663061e071c133861725b22d5433981fb1fea442c0198ba101a6181c23b85f10d4e02c467b840f255907ee0bf830f038e099c2ee8179164a09ec96c8b5505c219cc73083c71ed627340fd81ef045107ee940866b0cc6107454e88b10cd6198c30b867309ae398c0e7859922a6220a0f7c54f1f8d071e0e385b50381071e0bc8b250bba09ec0e38619082a104461241c7803a183c529417f8bba05e4592827c82f305e418885dd04fa006413c80130fee43ac07d84b51d5e4ab20bcc4b501f605fc3fb85dd04f24ab42ee817f04fa05e487581f90e2105fe0be86471f7605fc28584e901f612d42ee81ef03f608741108225046608dc13d8ecd002622ac0e38970846f3dec92a889c844b3eec25a85ed047e12bc00c8b9304f508765a48d010452099c45186cb056a16d427041fb822204c42d08035192d07be0fc8f591d9e49aa0bfc0fb1ff5017e0bf86710cde0f5c0de8e7300be19c4287865f0cce19bc2ed8f35104a43d4672405f82fe19c433783d700be03ec73984b508aa309202fc6710cbe199c0bf84e10b7a143c20981ef1e4e176c2ee805e83df187c133405f910e197c333817f09c219c428785bd0dd23ff433783d7037a39bc739805f01f6194c0c582530b3e3e642d08a1704b621f4300879280bf0f5c32f866702fe13842de81c50b3e094c338866f1cde39cc0de812d00de12d4868807500be08a20e2c06f0a2105fe2eb850f0bf203ee2f880fb0cbe05fc2be90e30b7905fe07d865f0d9205fc0dbc9bd09c105fe07d86710cbe19bc2f785f10d923c9c28886a7104a28542ae84b500de07ec05e8c2f20424aec0bf8413007a00d422c81ee81f707142f885ef043a3c9c35380fb0ce6198c36484b5247201942d9854f0a2201bc0fd83f117c20f8497f81b7080a1ab40a5907c843b03ec0e286730cc617c40e086c903120874265860d096a41f210ec6c9144e12d40d2819d043a049c094853d21c645544b58229153608dc1dd856e843b183483e41c9801e005400b853d21290686004914e8327131c7bf40fb838a198c18985ef0be21b2425a80a5035a03ec79381c10312289c306860b003a09740c980330442034c75780611efe27c42638c8f109d064e0e286c90cc617c42f780fb1e4e06240e090e31a02064a07dc1c5034206a433186c901f60624513801d1536144407a822881f7071418985ef0be203ec2c98266838b1b240e284b712b507160e281c9185d07be4ab870e839307142f785f10d92071c0e4806f025207bc33084e11e4e164c28841ef8d6213440398541043a08a20e4c1c7038a2d2436485f10b4208ec25b86990cfa1ac473781c925fe104c20892e283930efc9708320838f12dc7db41c58d9207140d78fb70cfa190c2f785f115ee48e20e2c1c701f62d242f88223003a099c10c81c4838f07245a481c701f617bc2f886c9045218a4529826715ee3c9c32185650add071e0e480f50be2071c25b869922de09642888af70039)) (q (ReplayFast.packedGroup 6 0x12a612d821e8947006404b8c2083131a7c0c48a2883370a7c14e8cea816f02dc75781f90336324c29e4429806603fc2148aa3003512864b982c51329127e06281f30d8a20cc4c987570a5e3b9c8cd8228893b3d3c3098a9489273dc44ab44898d92198c2f88e6c890f1b4c2a486a309910d261a48a7d1896007c65541b78d9206da242d18108e63c5a027c15f009d1206099815f190902d605a851088fb04bc07d8c1688ef021c4b58d03021e04ca23ac4e709de182c91c44738a822d4a238cd13063d11be18f804c87eb496c655802719cd02661fa809888771c7c7fa80331d5e07ba1adc60f1f1907665d081d9180d069e2ef843a822f2f5408b41a398120d6a098c6c10d7a249a05ec1731fc901c628084de80373d1404b819b034603e400d91dd049a146a02cc059090101361cd903f133200dc81f804d02660444733404d809a068c0cd80bd016e1cf47cd823e809b03f401b804d00e60f34268404d809e00dc043804d034e40fc01b835109d639bc5d48071173a04c2038c0712041037e06f8a5688b31084808829b050a34fa226c7951849090e0298242889700444784443883a0ed41fe44399e023c1491a443782d2463c0198eae885f177404185fa8633007c27a831881bf1dbc37b88ba800710bc06f91c10d9e096c2a7854321e227042bf8002885f037c74681cf039a470478086cf0a9e150c4e0842f0d4e28542ed9047115510be96b85610005037e74681cf1e020f4c06f82e78b5e0b9a06fd19101be4682216c37b08fa20242e5442782822c52212c20301821cdc935407580ea01f477c4423839a07747398a4488330064303827c881b04bc9348362881704bc4288362880b0c1c8d588d287eb34546a143f385320a5c00640ed9e4e03b21f8c50d1d050f6e62c8c46879306740d281e2877b0f041d043bb80624ae21dcc02f005a2ce21d7c4ed21d90126153817f0091015e1fb80568753138417288b4874f2bcc3338a2105f50e5e4918a5f07410df604285c086e7099c111859886db20fc408846b10810da606280e91d5a0faa050c0a106d20f44653436986c60e6c81f82a7009102861cd8363207e012415380a0824b0a9c1b140a1879a19246ab83c101420e6c81f8049014a03f46a98f391a9e1954047859509d604945ce843b08ea0eb487c84a2824b0e6c81f80a52062192426588ed11b2095c7a6863b11ce119c47540a1a0b60282083c5010d7502860508221206201241e683c106c6041c1b182a71aa635546998ec51a9d041e1538d5081430d8c82d80490c920a9c6ab4049809231cc1e683631c4602843248e291a2235641e88cc903221aea050c3c11c2d01261b183cd1c46055c050802106d2389c1e8850d1992064402485c3117e0a4c50c8fcf1d9901261b183cd1c460f4466481911c3a041c1e081250092385a1b4c06102d20d8c0ab80a1071a225a050c36306f20e641c78e271c1e011c6ac828f15fe01ac37786dd1592028470e436386d20d8c1e68d0486d70de4750436986d20dac64c8ce31a120f3c68684970782341a1b5c3d106d334141b1cc1919c50d8627384ed087106e60fe81b886bb34bc564435b825e00321a7c1c11eb50d260158025006230a21a0c34102fe30e21a0cc47147630d2195c6c91e9a18c2191c58311d24b647c642ed8cc219a4270414f8d9203ec3e541358c9e3c5a084c0850a9e1acc2e08f17153502d62be85b8813f072c8c64093806a145407a871f1682024c4b54015802a16fc2b1809f01d6161a04fcfff013e02d42df82670ac608f43678135228100562df8563016a092c12780eb0b0e005411480d90656153c08485670682092c00a822901d60cac1c98563224216fc2a780d9246d005607583c50b7e158c2c3824b07a6093c12d8bf7016a089c63180150c8e181c0a78323237a01cc03d8f430036434433a868105da1ddc13a92ec8647053c2df856301d6161c5fb825b049e0f4c1e2822718c600541a486cd06450d2605a90d10d02014c3bb9028829f092c12785bf17ee096c1e980eb078a158c2c3822718c6005430380b5081e4954042807f00ee06047bd814f138219b4191414f8c8e2fdc05a867100be159c799820b19f500562b180eb0b0e02d42118a5100320054207808506822bcc333805f19ea24ac105814e868327041ec88aa802b108c00a856314a203ac05a874512d63d0c86886810cea1ddc4cc432b849e02d42b185bf044e437406f80d9078a1a0486843238c8e093c270856301d624ac8718abd049e03ac32385631256138487183d3016a0c8c33d88831e8219d486843238ac606fa09ac6470b7e02d42b182e1026a099c12784e107a619ec28781be826b0b84323813505bb0f4c33d413585c20d0c0e685630a1e1774222899704b63ffc00c8e748183080c7e5405b891604d45bb864c80b300f42ee8e7d096e3f6202acb4b0839007689f85db1789001602c826300aa0b741e88403082a10442e18cf9003a001406088c5063e346402d40c1816e46a4191400587a20b741ea8403082a10442e18cf90b6a030400e83c704ca08fc3a281ef1fea45cc8cc8b9d08663c5c002900905fe124c68c887e81831b4400e85bf04ca0294115809701fe097c46091b30ad6026c513849311f63f8406287b10e063b9c263921e80b3458c02ac5c30c660f4413182210b6a097c2e185c505ba) (ReplayFast.packedGroup 6 0xd8c8ec82c7063a209c12d88fb120e251c062858d03ca183c5d7892d00c603a438187051dce1c5477e87df03a208ac10789431742316a08bc117027e0d5445f413f928e080c0a78055104e251412d88fb018a04fc0ef8eb100c201ec8d4880709222daa0a7c8bf022f045c0c582030de20abc12d894b029e1204249821f0d662442249c5410c16456a240c7f5027d0cde9078631230206dc7a642af822e47644a5411784061b544a386b70de20abc8ba825b11f61634483882703ce031425284011286045c0ba8639228e3f744a042af928a251c782825b11f60abc0f584990b1a3c1417a8827018a45f477d87bf100e15cc3d687af014e02a47738715024204a2157c65303160b6c18e414f9806153c0a7426b825e22a41b141378a9e482a05ec17305a207a4181813704d60abc19b86830d0a1d4405e43e5856220f21e5c0551cf90ed6829805507c90e2e77c82f086ff38d457e8c7c86cb0c2467842e78c8619045544127824e03ec2a48541096e402a16bc6c9130245fa160c0fb0b8616fc25b91651d810ab609790bb06c5053e3648fc3228e053c3e58c030bb617c4239859b20f2284c3fa816880af1fd44c181330226015a149d0630b822b120d1cb29034505ae36a816a81ff03d407f424f849e4b0c630424f86fe0e2c6ef40038b86142c001824f0fe618a43158af8849f170c1734003879e170c2a78413075620ac0018267044e088c02f83790a160a4c1568a150aba093c2ee927f1e1a04bc0598151165e35246328cb10fda37aa156c5c30a9e20ac33383ca8527170c2a7882b0cce0f2c2e1854f08260eac415800304ce017c50a824f0bba3c340598458850f01545174285878e0ff212ac1e9092a2d5a121c2d7133508de42a881505ae20f20efc05502d103f63af849f0e123f6a043cb9d1fd2326c31f406b810e090c20e400d84aa0f347148d7d02fe09548188e5d050e0e0472889d301fa0e44319800d00aa08dc4b5806b03be390433f8439119908de1fb8eb9224501ae00682552062397414380fd04420e04728804f22d60e440b08d970a3238a41e08e5900a60a1466f8d7d046e00dc4b586ab1b7a0ab42ad87230f72171c1418bf100d50a1e6be828519be09548188e5d13a6088462a8d96850b0f4412ace4d050a0e1c12a42859afa3934018816d06961d9c3708227044238a472e8a4d1b2d00366be8085001909561138e5c801b38a414d800d1a2a01fc86b42378a023e120e4d1cd13e506ee1299070835b14845f941a78a3e2fca0cec1110eb20154099417b867a099a0b8c293050a0a74143416ba1c618d208bc117034d05362e087e5029904a63ef8171048d049e07d86c9096e18b44de8f4c81af015443b40b580aa132a02ec0191ef9015602e825b025202dc02e805503f202d421c808506fa39c411481bb20e20f341d040b581ae01741318b4900aa049c094835503f20674186853d02f602d4738816b0452051c838825509ce0ed41de912282f7049c09481f9033a14f402e826306aa05ec05ac085016905ee02e830d1692035c2fb805503f239c41148fe320e2124c1d082368213127416040d780ba1bc4782819d0daa096c1318055024e04a41aa81f908ea042429e817b016b033c4b5405d824e017402a80b50c6607e407d806f013604a477b831701ae120477185c1039234045c4847506aa097c0d68e79074216741e681ba835b214c22140b583f2015402e8475013618cc8758f53028e01bc05a82ff062e099c11490b3010a40fc60781879a3224b20bdc19d13ea08a205ac0fb0c7602d40c3414793ea313c10f405d80ba131402a812903f201bc0b58ee3099a0e8405b83c1082234ec833412d803e05ea02ec4c503f23b8c0a385f7024e04a40fc84cd09a201747aa812d01aa05041b281ad100a4bc21b2c12d0252049c0fc81410a5a01747e089f506ca3d52268c4c500aa08a2096c127025201740968f5486cb092c1b244cd86aa3092096c0d50259124e1bc8ee3092513161aa80852469051e093812906aa07e40378b03010a01cc0278f9b1a062a845bd809d01aa3eec5f084c5099a30940a384571e7e13bc57e44cd809e1a5c34f86a7153a28ac229861b21a2061a262c073044202140378cf71e9e184c4c4431183f248ea02ac0550a9e07e40428310876b17dc0949067035a2d42188cee306aa48da02ac4cd0b86049c1aa81f900de0c440d8841d0f0e2c6c02a843904cd0c4626681290b86049c1aa81f900de0c448d481e301aa1072188c311099a04a486c85c3024e0d540fc806f098a0f8420e80d5076a320a262c5c30a12474c071856120ce304a188c4cd0252170c093835503f201bc1118227038a035c3ca81c92072131418880f1083913160e2903902520d540378055016e1312266c1d703aa321425ec1f902d5081e17a820688fb0c0c45f43f388fa3f2205ec2fd01790746184878e81df03bc0e841638a023aca09fc13f02c50196305806484ab092c12a42a587e60a921b3c61106cd128e00884a287eb0c4425e4225899a0fd20bcc05f02f103de0188224801703dc00544c98a262ffa262ce731a61130e68a90cc87b3142c4fc43138b0a0f6214fc33f0626465c45a827d0b6213ac74c4287850e0a7c6704285801a01ac14282928983288488d44bf80ea170225ecffd04ca05e492144af8702470a256c15706c5))) (q (q (ReplayFast.packedGroup 6 0x107c6b04485809a31241e8815688eb15c42f486550cfe23b2134c43304d1055e48781bd084201840ab86da88e737d422c8485084111662398d6508ea11641e78e2f18fa3a8223ac47308ea0f447174475868a31f423a4473892633340268e2f1aca141c2394493809a38bc158847506f203ca239cb370e561db423944858536359223acea11ac911ce6b285071522333222ccccd023e359471e8459078230647174459a14a1c9c3e7872b0dfe1c8c3b88501005238dc24b808f0aaa422482f90831d6a15e41d681e702ea162c0cb87171cfd114e1ad8aac803700e400d438b806615ec1c5423b809e08ea228c5c308a2105491a409b81361164039807b1f82098c0fc8055253e049c7e58b2e824f16fc093409b88b201cc03d8fc10806026c12f8452813711640fc80550806021404d8e65216d026e22c807300aa01ec5b584b7078612447e081f9253e02841b1808504c6170c0c584150b7e403c18b8d6f23e6424c04d86bb054e3c0c70b446f97460a2a22cc41106d1049e093873288af020c2fb445383f209948d48a4088a3303c8594369882a22742e18415238a21c211dc035047508fe1d1836881e708fc02a804f01e63fd20cec03d033903f60f980c501f902fe20a80bf1849111e7ca8930817f25d42018edc816f02fc05b40dd8b420372214c89d1556309220bc5170a323652209c4ef043601e2203d12d1ea90c6e8568a5c8517116418d836305420a2c69e40fd81fa20ca1f8c3f100b700f412e81f9231639f47a981610406072c1e69175073211d478b8ef707820f3c28983b500b61fd401e8e7d073208a410f8d0125f615bc8df80b30c5e07c46bb425d84ba21dc203803d04ba035c4c1440784ba02143f243f1a5fe00f41f88632809301241b1425d84ba18cc97f85130b2a05a212ec50d224605a4818825c87b331a41c483da8797003c09541e583ca26520bbc23318ed028e3cf8176804f033c0514021804230fc00f8c9e804300840138c3087674acc2288e9708a618540ea89f482631b14098892885d72c8c30780032039098618682ea80b300f402c411784c2045a07ac0f508510db63268fde866f0f2c86b43218c6e324c28a42ff8a562b8a167d25706a10b363388a62855f01cc0af8161006a01bc1108267030e45dc20e418781b61aac94041338d920cda087c5f701db015478280ed08de00d4099811322b2043c0b08085030d03b6037805502c21bc473b8035130604cc00c810f022645642f785f101da3c1479980b3009a1b240428473090a24b456e8e34830f23145bb8ac5030d063e60b85b9160906261d983fc827b3c040c4854f1e0a03c636a8d7f0c61001e03c873711b5000e285813d0b86000c00385f91f92176c4214003800603c409e929a80070abc09e85c30006142c5e6851f2146063c00380f11422220c7d28bc4831f04f42e1818f082604f42e1822305fe2e841cc80030642062407885e90a5e060c16682cf07fe0db44d5897f09a2283a1b6c18306da0f6442590c487b30db486290c70d1e13144f5436d933e223c4d6896d0d7e124c3ed8a0a859f14bc078813d0b86062419082f5080e3e541b683d907fe17d4167440781e204f42e18321140a14bc078813d0b86062419080030732088c17f8ba1059a060c2f4840706da46bc862868f098a0ffc426440781e2089c297813d0b86062419080030732088c17f8ba1059a12040c185e907fe101c0528801209e0b3c862868f0b12131425188a10e3e12b2203c4cf092203c4297813d0642000c1cc83ff07c20e8c24f902c859f222c23589a0859b0b3c45b88190d860ffc16685f5018e20042488f3109390f6644889b108d626aa17fc2ff0643103c09e85c3031f2b2c508418984b6062419086d7031d0c8617f85c3031204f4003850b094906263678003027a170c003832107b23a340e684570d4e06221ecc13d0b861b3c12d850b15960ffc60e4321a3b20bfe09e80f1115507260de8cec831f170c09e850b0be61fcc2038568827b170c0c7813d0a82089c314862b01e2142c17f8321209e132c88a81c88643096c3798f010ce6100434e42ff8a9e0aba0c7c62b01e2105c0c741c9863e231409781c8855f03c4605413d90de03c62e1850b099a03c42908bcd044e05a402a813d228e1fd46b9413d8a1603c42668521179a089c0b487e500de176c7df8b091dca2c441b940f1827a133403782ff0b8603c41578f9c81e3133417f82230a160c848de8e7701e10c861d786430d4503c617f82270b861704266806f15ee0f645658f43087203c217fc2270b82015426685c304461fcc7d8844705fe0c82223c2230b861fcc7d88e770a8218a431587e50b82015428582030872146c18e864b251a31da17fc6a11cee4bfc18f82ef05fe111c48e8913181a2412190c5c30fe618ac51091d481e33ccc20e80f106411336266854f0a1641247e48bd722f248da26cc055237d134630184c4899b153c2fb44cb8bde3c9c35444c58c4e1fc457444a5a0ae1da2249c58b0925127e063849d8b163b7c7b943b98772339a249c6bd0b59120624983cd078231b42408c6a8927319c60c8c4689030f441e78c2b18e2125c62342af95ee11cc2cb91a308390796234886e83a30f4c5bf4117827e045c36a818e827f445409f414f881e236209fc11710de2edc8ec894b117e045c4378f01025e) (ReplayFast.packedGroup 6 0x15fc2c280db0b3e014c645405788ea16142bf85bf00d605ec1e9807b00e606840e2866d0ce204cc04f804f078a2b5c02b83f908510f1623a85bf00f6027c0e28e88813f0f4c03586710b0a16fc13392ef08ea01ec039817b0e6e027c56b83d7078a009a23ac06b0b7e19b4332841b0ce240a20d0c5bf07f501ae035857f0b0a089c6318475019310e444e406b8b7e01ac1fd81a103ba1cdc1fb80c8834316fc0758587002a0fec2718439113a16fc74c81a10daa2be2271c26704421662035c0350b7e0f140758e990b7e01ac21c84758442071e2df83fb002a071a168d1f523f50a9e75286250c46396a108c21105a20b1c15340db8b3e036c23a403b8076356a246c60f082f1b54132434b8c1a301a010c7d30f9a1db437085390a2e105c010834a803b1834219853f03aa436c246801c89bb05a41f883a0831313cc2cd8188879313741bd43bb8b7e168c7028da31a964a1c65d43b98792187a158c203010a3b8a143c1f3050d03de1dd80f70771062e158818a824f0ac40934475856211d200dc2b100350e2e158838a84770ac411d44df85622d7a06ec2b101b90846158821089bb0ac48fc413f856204fa11bc2b1046d0ab615882ac810f0ac4043417b856205ea035c2b100d510ee158843a88ef0ac423b44438562110a202c2b10809136e1588bd486e70ac41b944d18562413a079c2b101e507be15881ee82f30ac40bc432385620c8a267c2b12341013e158804e85bf0ac416f44cd8562202a0adc2b102b5132e15892d8836b0ac40da44c585623fa2260c2b110b90e461588390842f0ac410b41838562060a066c2b1019912de15889c089570ac45b344a58562478a24fc2b11649126e1588d0e89270ac45aa44858562476a238c2b12175117615891aa888f0ac479d442f85622d0220ec2b10af5099e158826687f70ac420e420b8562082a1fac2b1104d0e16158882c86f70ac44064377856220c21b8c2b110410d161588822866b0ac442443118562207217dc2b1106d0bde158883a85830ac441442a7856220d2143c2b1103d09a66a582a71c0d099600186348487277c121889e84ab121424d424fa5fe028211ecd1706f60e1c6914201805e14ca0d0d0e3181e06220c5c3711d1e1072020c143009a0ac4239804106f238d41c391df009e0a0c8b5818a808300d402681a10b7e143c0208df11bd6361c2e587650ece2bcc36e87910dc210ac8d68ded0c3a014c932882b1be6199c52f82011b7e177487591f116e5080681b8acf087e37bc1bb83fb0981010601a804d0506010401880810a663602040c035066d010628785bf09f638b46c78dcf149a39dc2ee90eb0f860aac3978731010238ac0208ef90cae2bcc17d41a1809a38c46c880310a6637da0c5ce771b9d05961e990b08287044c01a82872065016e037814308e61084026829b1ab600bc299805a82873524210806f009a37ac23991df0b961dbc396802d156a0832037c06f18ea050c1e78c7e828701bc63a83c118f20594616814318f6125c624414380de0f3463a406f989205940a1847300de1cac3b68ad318590596624816502860f4463e416587a23a8463a414380063204624829d18c902460488946824f099c0dc904280df13ec5408b37185900ae297834518fa3a84624852f068a31f40a88ea109ea464c0228d350a5e05441a28c7d1d4200ac694876f0dee42646a484f5232601043b386e10eca1cbc745806f1aba09a429d852d043e168c76892d8800b104420a8004817f093c6ed8dd9070a3172002c0052469024612f84150316049c048842f066202fc1328165108e2114235878b10261174248805503f2050c05a913b14460684573416591f60994048842f066202fc09382f502ca1d7c38485fd00c2062c2e18311080622540f98492831710bc09382f5082a111c093841504ca02442178331017e0bd40b2875f0f6616fc24885c5063e0c542388083040224c445f8255125d049e217818b024d059619a833303e6211a093c165014a02442178265104624cc09388f682cb02442178331017e16fc2d18165031632e46a48df7250e36820c5c3310b7e1ad445e82f707ea244a0b2c56d02ca10bc19888bd012202fc2df85a3197235246fb8ef11bdd05962b68091085e0cc405f85bf03160b0411e922302ca16fc7e492208583062c2b68091085e0cc405f85bf07ea059635a8cb91a9237dc0838dee824f1b045604091882a0244605826300aa07e4093809b02ca3f9a048c415058210bc1318091119e111a048c09105830b04217c26312390b0616088d904c60b04217849f12623f447ca449f858222f2249c591066627ec3af820f0e1208a403087f8885f16fc12f86d10fb2191425585f1249610bc1008314890b000c94144838daa1d0223ac5bf08024682211c0030451107e26383bd9dae21ba0dec5cd0ba2070a0abc51b0eb1016e1108d34807700ec1e78d668077016c0268c490076108401e92ff21b211cc1c683cd1ad215c420f8d628077016c01d8d69023e0f341e88d63037a243c23a403b877a144c01d811f009a31242488156883f19fc32843bd879a358a02dc3cd00b509a612287c5210a34e41258d3480b7013462483d107320e3c6ae80471ac615c4242803d077a103c6af841f1ad2120c33f8655140e016c2118268883f32a4047804d1892007c02c8d3f076a)) (q (ReplayFast.packedGroup 6 0x318c03580b3079e02640308085044249fc43e8d490082016a04cca6300ae000c2df83a1074e0b7c114406b8a1e298c02b80030afe318c2df82670cbe19c433380171ea20bbc1198567030213cc7dc9255072d015e2df8a630ce2005c1e7865f0cce017c287857f0836318c02b80b300d6099c7238e3514be0e9c2cf837e80d716fc531865f0cce106c338805f002e015c0598473079e477c46a40578afe3d444c882ef039645dc0038d00802f16fc06d801704f6491c02b806b01b6005c13d84ef0d9a0454247820504a6051a02bc06b01b6005c13d84eb09e213bc73a82770b7e026402b82df042e29b411182210232063a04cc5bf03a2491a02bc0db002e39d413d806b044618cc0038119023605a407180990072015a04cc0db002e39d413d85bf00d6088c31981190236001c0b480550bc209dc16f821701322b8c5b9411980d6036c00b827b0bc213ac27782771d9a16fc740845520e206ec0ea8b610496157c33686d880d7036c00b827b09d613c42778e750b7e01ac9078a6c80d7046403580db002e09ec2778e7504ee16fc92383d316fe099c0a684b705ea0b8494081c4829b001c5f98228823301ac06d801704f616fc923811581b6005c13d8e750bc2407420784eb09e23b348bb86cd039a2ef4441406b81b6005c13d806b040a45dc071c5bf248d01ae06d801704f613c4277806b000e08a45f9890d21b901ae06d801704ee39d4042918b097e1f9400a80db002e39d413d85bf248e0f4c13b8b7f04ce13ac27785710abe096417a8589165e251c4c38920802f038c00b82190222045406d806b029a05a400c80131d9a16fc129811909e213ac923891514da333c366811a8233038c00b8219023216142bf84f28233036c13c801701c60944585825b023204442df81c703fe0c7c32b850f1331071e06d8279002e038c1288b0b04b6094c00c909b02220454035814d02d23b3410581c71ee2115462686970d3e3fcc6938ae700ad071e2df84ce802f036c07180170b7e071a035c0170b7e01ac0e3c267043e424427781c7217101ae20782210446044443b80170032004c10c825304b60944585820b03ae09e4035836707ba3c820ebc11110ee103c07580192136046400b8ecd04ea157c1ff82f5031e31340e2c5bf0ae2251c4468feb0791063e1e78f2082cf1d3426840e381c6004c85e8111022a038c0a68169002e036c7668229031e3a040b384bb081a21c488a888282cf0f5c0b3418f835a41ac81c416782220454071814d02d2036c211841f23fe015a0a6c0071e962eaa071c5bf01c6462c0018af31dee06dc0c740e3822221dc0a6840f0b7e15c425b82f501c622341e48a0507fe3faa071c5bf096e0cf4585825b07fe136a06dc5bf01b6059c0e2825b03ae086c13980e300260064137835b1f1a17dc34b84b7067a0ffc26642738b7e071411182b522a203ac3a18af9067e12da071c0eb03ae036c2078167043609f40719199038a407a071c5bf01c642e40ea82b70abe0cfc57c421b8b0a15fc279821b132e073408a8be883af036c0b3825b0b7e491c13982710d9e0ffc57541c787a611145bf41c5810a3b420b3c0db0b7e132c13381c7038a021443b85c11ef2050425e836101d60424309816723e2157a0e3c5bf04ce132c28785dd08463c9c03f8419065e0c8c22941c58b7e103c2658ba10343462c4554167862a0c7c13886470b0a15fc474866d156213ca0a6c50f1ff5036e06d81c503422c8c26a84011dba220c0a6835502821e8c0b341c583422c8c1e984011e823b7444141a185d62fcc1b081ad1d02220a0c2c5bf22ee474a06dc3d700ae001c28780030bba036c23d9151026716fc265822881b7111411440578b7e015c3198117013f088c0e340998ac63d6400385bf04ce3404851807911b605a41054057802a001c2df8057013239c404f826721de046a04fc0570b7e2d24923809f23622a5204fc5bf1692491c0fe83d312a9026602b80070b7e02645a4825b2172491c5f9908f0451026602b85bf04ce0264284822315661f1c12c92b107bd026602b80070b7e08a416f806b1f76491c58a84bd205101ae2df8fe304f217ac923866d185d015e00385bf00ae491c85186410bc20f4c114806b01320b7c57190290b8205a41788fe28133096c5bf909080d7001c2df8057214608a42f384cb1d2e3b4408d405780ae01ac21c809f07a64b6c04c92e6813f001c035825b00ae10e42df90b917e608a4847809904fa42d40f883d31a35026683d811a80d7015c00385bf04ce01ac85c8bf304522664265807880d716141e992db1e4e332c5904057800e16fc5458ab30452015c260831509960c7c16f84df0c8e19b418991ec80af0cf419f825b183e086c15a8a3101d613ca003c5bf00ae491c11380071756088403586330132061413d406b800e2cec0358057013e0c7c12d8fff067e0c745d585bf2172089c923850f07562b9474c9151181e09ec32581d7099d027e03585bf00ae491c2c7806b000e08845d58099053e071a04cc00700d6021c0b84007800e01540fc816723520f4c05a4007800e0f4c0358057063a06847b681f0800f0f4c03585bf00ae42e49238227063e0c7400383ab067a02642138a8b02ce078c39e8035019e03e2003c33d0b7e18cc78b91510a1e0f9c21e800719aa055202bc5bf07f6015c03586650cda) (ReplayFast.packedGroup 6 0x10244a34021822e060400b80410d9219f404182f501f6007402b85f109c2438c2a9860d0c161a8c51385ef0bd20084031811f1e6a1fd403e8075134a06141f288d11d7a25a44d189a702ea0aa438987151c3e371c7108e19170e04ec22d898500021ebc27a8995097e43a40628efb017a07ec11a896280eb17c40c080170d92138430580fb022e183400e80410cfa008403185ef1e6a1fd403e82f500ea1e344a240bd9aa602f41f88e00817b174c1c385cb085a1d9470487b91da6362a03ec48b06da00d42e0407581f6018c3fa811703021b2400b84e10c1a0074020867d0106008430586a3017a01f44a283f11e4205940b0807502be43a424d8d9c80fb47841ba92ff1c15018e07d811703021b2400b84e10c1a0074020867d0106008430586a30be205a41b18063086a01f41478dc71b8a02f42208dc300a639e205ec9ef13da1254472407d82d218343058d53017a003c03e8037089e382c8f040bd82d221dc8f0835120c6382a031c1810d92005c27085ef0be2063a010c12f24b20d8c091886e803b060400b86c909c218343518a2701f600742589175025e131c1b1840f04ae10049348a1b1c1500760c086c9002e289c08b80fb2346107c2054017822e17bc2f886c90b363c9c47d8017092200748ba802107ca21bc06280630e061e240678353017a265423192c5134502f6207801c80c7045c1f281ed081e2652010c11701f6005c248801d22ea056c2f885ef0b36001c0c086c90cfa020c17a8f270b26251c47d86a70d8a0ce43ab8ee700420c4419a837b1d463eb4107822b09ae072c0e690e905860bdc05e82fa8043045c07d8017092200748ba815b025e17c42f7800703021b2433e82f50b263c9c03188fb128e1b1419c87571dce16243ef820f1dfa03143af87090922187432982571196264c81585fd0a5e13d4052819100c20e741f082f918820082031c01d0be217bc2cd800703021b2400b84910cfa0bd42c9894701f62384417814e803b17c42f7800703021b2400b84910cfa0bd408b8f270b26251c47d85890d4e03ec3298057128a1b0c00e80630672232c4c983110ebe1d5c27a80c520561c2477380e9025a091a031c2f512ce14bc91c401d8bde17c42c98947128a005c24881171e4e23ec2cd800701f6194c1f28ebd13361c2c77983ed07460d4c9608fc3003a079200bc1170bde17c47938593128e23ec2cd858901f61874329801700c6015c4a28f95036a1c2c38e87e10b56266c77983ed09ea15548398f930af1018e0cf8017022e17bc2f88f270b26251c47d859b02420f944cd81e7018a018c07381990e0605cc0ba8789130a269477984a70a39018e2f785f1022e04841f2859b1336067c0f38f2711f6001c05291a310de12c42078257132a0f84031823e8243067c00b85ef0be23c9c2c9894711f6166c07d81e91ed21d7c3ab87191dce048419a8fad0456468c09784710842065c3db808302de43a417b4121833e005c2f785f10b26251c08b8f2711f60ba42cd85890bd224dc7b487571dce3bf43ef80c503d21d7c38c81210eaa1c243b086c508c243043fc8ef307da259c2ab80a9014e0c6457081290c0a18f413681bd0ba9067e00b81170bde17c42c989470b3603ec18888d111c22a1c417814f11cd005e08b80fb002e11f446840178bde17c42c98303002d063e3068bbb21c506164d389a50ab2234208bc263022d060634f86c904c9059622f845b087e07dc363816506721d6c3a38f9509220cc400386c90cfa020c0c28f53030225cc2508f07131506160038f9509221b2433e81f70d8e0ce43af87550bde03ec4308495114a2f041d183b1076e227c24483eb11f5060600381651f2a1244364867d010610fc0fb86c706721d6c3a380fb1ea6063c24a8181131e06144bd41818bde06045e0418f9192231c0c2c2c51e0d060636485f1076e438c64384e082cb03ec45c414d810a1142098c5a3026104ce02a8436823746a407f40ef83a225ba02ec57118bd004e009805c813b0274077400d801a325208cc35f02e104560888d4681d7170c1b940e3806a11da06ed29507b5036630c81d8819f23ec7c5899a813f033c221406b83d6079c1c2405b8c6607c4153894880af117418382870809005e08b8920802b0cfc1d44007800e01ac02d8057002e0e7c00a918b1cce05c423f805f01330ac491b400780d6016c28485bf000e02643e381ad034e133c0ee87e5169d026604c85bf022d026602d809f00d7016c02b85090b7e103c11191ff04ce089c03587c7075e061406c917080d7460490784870ac616640e7816480b7015c00b8e6700b601ac00b8099002e015c035805b0b7e02140b8807f02f60ffc06e4099879e0ffc1d08407045101ae02d80570c66005c2df8e6702e201ac133822902f647fc19f806701323ef406d90b90a4e0bfa06dc21f079627d204cc5bf0b823b4454d9167028d01ae02d85bf000e47fc133405b80ae005c02d806b000e399c0b8808700aa47fc18f91ef1e8501ae02d8057002e0f3c1148d0104b60854035828d1a2a0f62035c229041e015c31980171cce39a40b8819f00bf170426c405b80b60f3c1d083ff04b603ac02b80171a0208a40998f550376399c2df83130635016e20780570c66021423f4057859a298c00b828b0082470493e40418a1e005c2b88a6300be19c402b857f0006)))) (q (q (q (ReplayFast.packedGroup 6 0xe340024087800a0e342c880591f1e083c8b140598806097c1318005123e23d41f28415124a07d41c6805911f101ae1f281f500b20e343fc40598e061e241c08f8a80530c7c462806e800b104420180290b46024400285c300b2458c2a28cad07a22eca02cc5a3012200142e18369195a05341e88d6a8053168c04880050b8602940149163013610541b488bf029a35ac1e6806b127100a62a282210b46024400285c3017100162e185bf00b2001466d85a3011600a48b18087082202442df838323ce393a014c4110b8601642df8029082a389414d8d2d00d74bfc319923480531054002808b013622fc0358061011216fc02c85c31b76156c66d808f00520e8c4e483e11c922e1459b849108223a8439183691d161dc40a6823120c23f4c727835706b21fe406580a30e05022e04585c30b7e0164712841106d201cc12f8403094a08ec14d8d2c8117170c02c85bf1922458c2d18403082202442a280d080b3170c2d180891de21404045829b05060a7475a87d50e5a40340028cdd194232d402c8cd0811715542808eb514661f54396900d009502262e1808908e60274050808b0b86022423985a3252e0a5466292871b5102861e385c3011211cc04ec2951c25022e2e1808908e616fc2e182951c4902262e185bf011239541e085c3011216fc60c8e488113170c2d1808907820f1c04581630aae1f542ba872d201a3342045d2970b8630646d740898b86384c044829b1a4902262e180891ca606c42d183d519ae429439387cf0aee194c8eb40898b7e1244044800507c102262e180891a4a170c2d1841107a24bfc66b8ebf1cad02262e1829b1c25021e2e185bf0b4632449438c5680e30074462405d9c063a846aa404b8096089c240404b801a352c2408e03156a001c702808700e237f404e8cbb00ba08846c4808b06c602840168b69048a1c8c0448ad51d16012c3da8dfb1b46002c126811b1909022e02e80f301ea02146d1843107aa022a050cab506c62da439187710112026c13381fd07aa049c0dc82a11b4637ac7e9833f07c61332044c7270f9e1c8c3b883d5117e2ae4700808901a502760388481001a001c7028dfd0aaa021c6a58ab51c06088459b81070aea3a9c6c4872303ce1464397877121061a2c3fc80ad1f221ae2038c087001a12040038e051a962ad470183c7197600a40388da30aae028404e8221166e36241dd87230e4e14641338e8b0dfa02b47928deb1bf60b6c19f817b258e0e541f7836f04fd02b60148221166e3624391804b03c23a2c39781050426171c79281010556421a050c0071c0a155c1e38cbb011a352c1228817045d01c600683c71976021c8508deb078638040ca8070810f003424080ad078e32ec05087230e5e380c02e8dc1000e38146a58ab505120a3c6f58363028637fc2e987b90892154c6d18f5916622fec2b6896b1b12091404386b9072a37ea050c00701423812056c00d1b8212046a58ab51bfa02b465d80c71b46033c106802d06c60a240498dea819f033c39140d3948e0eb2067c00d1c0612040038e0500ba15546a58ab51d161ee41368f0a818f37046a580f5015f0a3c1b140ad801a001c7028dfd0aaa37046a58ab51c062dd4014808f01421c8c39587270ee21bfc3e79083197a02bc8448eb50af2031c31c81e701d2169c2d2868b0e06070c28b85cf0f7102868528d4a80bb146402e408b9bd6381470086591a9637f415085c91d6e0d8c16d85c721d625e2038c00d000e381432c8d4b00522ad47018b37015a1cac39487270dfe1d4c3e780af0f76022c2d3854706160a84800828905b60d8c8758dc080bb08846c4400d87821204818839b049e088405083cd001a01746aa8d591aa634cc6a78519074a0ed46a8405d89020e6c05083cd001a0f44818824f0c66088401b805d05a233146578cc9197e330c28c8655074a33040268113010e281c167813902a90176240864907360f340069031049e017485287230e4a1dc437080d31c3e0a9c70880711aea041c75380cf2105034e85287270f9e1ca43eb849719fe385c32a84f6801b1204324800d07823852006c4810c92355c05083d1198e0e6c1e68e2125fe003402790311c4a13ec01b822113a6363428c80d302c201cc073838105222cdc35d8ea71b961c8c392818d01f21dc43708b7b0a6a36ac3458fd281cf00a47d440d3a062192471282211b1a1464050839b25fe274c6ab83d1198e00a41c88e0d07023ea2067c1e70d1502fe14180be817b0a4c29085290c6901f62a0860b0c6901d6279827124fd018e00b832a8083005c00386c9230219dc02084910f96007417a91a3128a2a1c22d89a28083005c3649181241e1f2c1bc8871002e1b2425881b70ced008600b8632803b005c36482d705ce0b7200bc0fb022e005c23e80d311a1005e0108673003a0604364801709c2045c306860b0d46289c07d804109223cf2020c41f079a018c3fa804109420214790404186f20102031c41f02d221dc03984a100830dd471a4021803a17c40c086c9002e138408b80410c1a182c3518a270bde03ec33e82f50106008420f806302d221dc03984a106ea16543a74063883e047c79a87f500fa018c75e82c503b5018e03182c512fa25ec57688c680c7015c1f288d112d2268c4d389a5030a0c9409d845b02ea1c4c38a899500021ebc0638efb1336) (ReplayFast.packedGroup 6 0x46640668227004218cc73b805501da0c7439d803500e6096c07180f5182e3d5a035c061024a01ac060811680d704b40778139084a01ac11380b9018904e6077806b044e088408b813385362cbc723916d047904b60bf811681df01ac113822101de0cfc08b8bab11020a6c164823d174245a41f483a9057903be5f3811680d7018403580c113320d8c0258003054211cc8ef8ea080d7089400380ef044e35bc106872b0eda04b403581058daa109431a8117020a0a0c14d92a6825b03bc11380210e7503be11380ef0daa033c094cd7f0c6903be1138633002e0c5c18f80ef0802302a093c3371a290496006903f02fd048e030804b052a0a0c6e7411780c2306402540c1852a0302062c8891a1501ae030817f00d63c2402540a984b60262053c25b11f5027e04c808e808b0fd4490833b126d000624c80010602011204cc06910dd000636180c5064e12647d080450e3a134c3d681730152029c000871a80d3027c04c40458b1a03148be871d0f7e3bec2b9801f0f5a3b9c1248247008a3c945a680688133103c04c409f8a9e1bc404282d309b9018e1cc8f1f2062000c09183cd0782045c00390311e3e000c4cc816910d6218c43c918100c62d7404f4117a0623c7c0018169079a1bcc2008117024621aa08bc99905ea05a408b812380862caa08bc0cb10d2045c1bd412182ba12b208bc82f10d9027e113800302d2266417a8945022e24847ca84691159022e0908003241e0de4113808b013e0a140ee87e524c1027e001920f06f2089c04f84bb163a001c0b682230692048c10687231d023a2c14e8c3310e212ec08f8b1d053a0de4045920f000e2e0c7d887e503be04547f183fd0bca1b2416d82e103e20f0c8408db8824705a401f834b10e104861bc8003241e089c1e0808b07fa0774219808b07fa1f94438411f823e0a5414c8d710712314208fc06f071200ec14e8e32820702ac037829505023112070c3371ccd02fe05f91a480930624045404382fe0122000c0e10002054c08180428237020c86f40bb8176120208cc1a502ad044e0bb823521c5041e63484c31a810416607874f1c1503fe00c808a81df022c0ff84b3212d030614d842080d701ac6ab81251c51025600c80cf0bed01b627384ed0a46149c295816b069d016e768812e80830024848401b835249aa004c009061a0c3c24f849300361b5402d8c8d026a01b404a82f3008239d4775409581fe258408c406d8daa075477c82e304b628dc0198dd3084605c202dc01b0daa002418686f10406127c2258135090a10748dd82f3087a39d4553401b8012006c186849f0c6d006e00d81690036041c004830d0926127c187910b02e2089c81380c100da0f5402d401b80120c341878104801302540be91970d2a0bc404b813304b617b4278856d0d2e3c045b281fd01de06bc00d8f7500124972077c09504b605f48cb869505e217b45b280ef155a266204ac113228a1be404a82f10d2a0d0c10182b88227096c24f89990006044c36a8343039646d48a88e7482272664083c5f701df1b3c1878647000e3bfc33c80ef02f23ff2077c647061e03bc24980030716096c74681cb236a3cbc74385ed05da08a427684b8820b17dc0d14101803217da07dcf1700064602066d095098902ae0178480808312345b640198962001c0668f8104b6010433f86cd0cfa19047db801d0156339428987851f661a6425a8401077e200c00880190df64b7c59781c8819b010425a8fb3093e39842374041800e1b347a08401081e476402082f50196018c4e28237048620bc490404185ea12d48ec840f0802056c09782ad019a102c206836306661b1402087eb113611b444f40bf817e2eca05dc3891c0500be0808061009602ec1b1802f000e0de46ab84ff069a1d943b386dd0dc2021411082271a66355428c8f290c3a0e546a68ecb087e2b6a05dc10100c2012c07d84ff010a0de41108227068e34cc6aa87650ece14641ca840f0dba1b847948d4d21e602ea080c06106d6012a07dc085006a0184025800706f2355c2e587650dba08848198d8d1c3610ac1ca8e0c81eb3be417940e9896a077c0d040e78522370a069c245011d02de20b8630816b02dc05a4005800a062a013c005004d034600282ae819f001409f40cd800a09aa065c005128d027e002809e818f001416f40b9800a14c2056c0050995028e00284c081430014851409d800a427a04dc005110902460028bca811f0014133408b800a0fea044c47d117e24a417e8309123225bc4af408782920aea038d2ff076a00841f88c170bf6103c2d081bf02d64b2c15f819280d705fc0cd8d7c80b30bd40384057849a2972002c5a3000a104404840058806097c131800506f20164030841501360da40a68057117e021c48f88f500d62492043c379010e23e4383875d14ce48cc0208fc309c9021e1c2845b05823f0c233837680b3100c12f800500b20dc419a9163041e3a8c257873e80b3001402c838d090101661bc840322c6151412f808700b2170c044808b10ca118c16588fd11e64a0c920408b81120de420191630a8a097c0438fc311fa116c20a88fe8113097c04380050c4a2402043c05903e6100c12f8263000a0334043808911f21c1c3ae808b22c6083c7c786870672023c312893c811f100c1318041060a24fa045d189236e24fc020893c8113)) (q (ReplayFast.packedGroup 6 0xc4013803f9cce000c01f40278062009c0058005011e010400184231a0202b40228b2f01760172026c00b02e2000c0624031804e002c002852f09f600c4003804315020e340118723048a3404745804d052a0a0c5b88dd5167a366a026c04d05122352026c04d0087001403782950901008e002802305120a0c481402380460014297822915021c8c36e872b0dea13ec39286e1065a1ca43a5804311f6002c02682950c4a057429d8dd51ba22e9c2d380fd20e20aac16c404d8016450c6e04031800a14bc11484fb004e002c0188007011e02b41228d0100be145453e908b0e461cac745876d008a2cbc6378ca5009a01467768480809b368c3e28e04808b008478b8a5c8087002c002837900ce02fa020c00b01c500c6002852f045213ec013800b01ee00c4845872b0eda00cc056838d02d2048443488671dda0b146e040338062002c0028481053630da013c00b00c600cc013803f88e60a541448dc8806b002c68a927080670014031822900160f3c013828b1cce4bfc0818a810e463a2c04780ad048a3404019828905060f446fb8cb90f8a3682019c00b0516399c289803d00c600cc00e8f1700e208746df403380160f3c2fb8b2f0ca6372c29b8d98804f0014031800b004e00f404780a31a02017c0958119237d00b654087250dc21cac37a87230dba008c27d800b1a2a0cb401680e71c1d00c614180ae805b0e3c0334027801605c400280630452023c0638d01005a175c2ec81c114b9002e01385dd001600b67ec80171f71009e005819d0085006e00c847e802b054401f808e802300e419b400b8022000c00580308023006c0058005045208540088e77002a3a84016401b804e002c002808f0c3e2d940fe8b490d2a006c02a8033084643ac73b8aad05663fe440740339e0200b41b5889c804f009c00580331cee00d4018c223006100fe04f8438806b00cc002822920e2009c73b800b011e3c043198957074210e49264031805a00c4003816d000a08343958035052a0a8c4b28e3a806b1db437a806f14ae0e246c98ed91bf100ce013800500b6023a016d00125ee38ca013c00b003726640018011800a03042408363054237ac3758472801f454423f400d813221aa005c00b000a003400d8223066e003c008802d004e096c01980791fc6098404e8069025d00ce005800517423b447af86f31155009e0058337002200b4002832114fa006c1118003001a009c0478167048a001c0b68005165e083406584810e4601148a1872f0d723622016c2e125fa0902013c01b004e152c2a182231742000c297800d000e023c0b380cb026200b4172827100ea3c9c2cc856f01860e8c24e8936805b001418b80e90629009e00d822317420034005800501422a5417084d111061f9405886a72009006e006845700160014114802700a20e84209833700360cfc12d84a91da2111c15983b9025d006e0138379001a006c5978e3b1b0a0172013c00d08ae0054496401b800a02b41144015800a322414e8c6e801b00342a7892d001604440068003241e0054247833f1fc60b8476685410a9e006c0b3814a8037002c00680150222000c907848f0da60cdc007854f2072022a00ac54f04462e841758fb110e100360058005045218cc73b91510159002e005800500060034114801b04b601048a88456801b003419f833d000a00fc005800302d21774545842304b6307c8a882b3056a3fec0f18015023a136c8cf8026802b005406a8090804f0ecc441400d8016020c2fb800b000a108c001800d0bba0e8429680511e4202b446f400d8016046c2ee8a8b010617dc0028423007e000c0b485dd004e21ac0028ea10019009e4ab8f7122064a0c46f802701b1006e002842301060c7c05180ad0035003677a848102b230f2005c005068205fc1b1914304d10026264801721850016002806101560024060804d06f202047508122801300141cd8005010a002c01a8009000a01840558221001a020468a809500c202ac80f82c8801b21f419b85a1010d002e0028085000a0184055817f0006002414d828306f20884005825b01320b5422b80c519fa33bc0188fa68017001403080ab17ce0026002854f0012024c77b802101f6187403080ab0442002c36a9151022a0a0c00283791d420032005c077006a023c18f83170c0e495407c8057113100260028085000a153c3198ef700420184055829b05060a541bc822100fe002c016800922a22b64953402d814a023c18f81b30946406c1ad81830422026c07287070eba3d9c1de400b800a153c30e806101560a6c1bc800a801b376c6598c551b05002e7508c9d1a3e3154679400580c200340798125001a03cc1108061044e00b4060828b13320d8c02585dd054211cc0e98ded0016014c8b6800507ee109c73a8c85093d00b600680f3005a07bc0198737085e01ac1019027089901ae006843b012e07bc0798737005a089c1108061011e04cc66c804b1c163a82016c00d01e6088430e806b018226641b18003005a0a842398d8723be3e9a035c00d01e607bc11386330042041439d400d80c201ac01a8073001a4bfc093407380d600d4110804f019a058403980b90872023c0c380d101fe043a068c03501c102e605c806b019a03440768095246903b60358035066e038e60c810681a30154068831e817301ac110804f01f6) (ReplayFast.packedGroup 5 0x5a401083f1009a0022011c221246a007e002863300421bc439d810f004e0a2c39b805903f249aa004c91d12623e2449a4005800a088c01e854f0006018c0698be70045001600480071a8a00440698be7005e00c4114800b015a0014080847e800b001c15280051cce4ac40444009800e034c31980211dee03ec0048011003e107c01780310016081c462401f81a602b48c2919908461774029807f0291002630e8007003e00cc01684f518161b4c941807d001219741c3803b0a2e11e200fcef70c66034c194841f015a46148cc80670846046c02781451676007a011c0ab006a008c0158a570eca1cbc35c8393007500f66a28c0b04aa401a01bc11f00d1003e3f2820513050026369807d0c3a00d4025806300c218cc32e8009001d007e030806b0c660a2c0138e75052e0d6c00f8037070e00f2035c033070e012a034c481071200d2013c069006100961bc80ab006a4a84015401b80de006c00a80df004d0036012800c80d3108423980150402009a033d1a711f5017e122809880bb091404f405b822623ea02bc24501b50156122814680a7106447d4005800a35ea028c24509550136002828c808f00146b54045848a374a021c0051655010612c88fa807f08d447d403d800a339a01dc0051a9900d60028d4a806700146aa4031800a3522016c0051aad00ae0028d32804f001469a4023800a356200fc00519d1006e0028d68802b001401d4013800a116401d8d67005632a2008c011011e0214110807f0026103c0178021062e3bdc303835b072a0d2c0c94013802202145f3802e8023004c008802100350046114808f042a004c0108b2f1a02194c0a8816900be004400283790902355c69b8ca70aae007c0468adf1a960e3c01e83b51a9a0cdc6a880471a7a042c36f4013811e08a41228d01042a001418b82db01460c7c17a81df002604d43198045047239dc76681ab03fe2cac51e887510d221ec4d98872802700141bc887d090235546ab8d3709ea155c11687390e6a1de43b686e1002601446a54013800a35541c78d4d20e62b246bd80091aa1003e00284811aaa35341ae8d50801b00146b38d3908ca357a005cd0111f50016005800d007e0034026802704b6001419e800f0082000c0198422801f009c19e800d009a096c005800500c608a40188034801b009c12d800b000a14bc114800d1e020a2c021800700460054007875920fa41c4009400d800a14bc114802704b60cf4016800d008200ce04a806d001e051c06d400f9da2003a016c33d001600140068031005a0372018c51325fe01b404c81510eb2036c1f9810c801b00140198169071a048400640278016))) (q (q (ReplayFast.packedGroup 4 0x1c0064001800a001c00080c8800f0014000813d0daa002c5998b65117e3c14053805f06ca1c3407d9151008a001c114400b800a000409e8f050daa04a2000c00500160004006c0a700be054423f400ba46a0006000800b02a202a4002400b800a00042a7833f166603ec8a88065000a0cf4053805f000e08a402b8042800f00bc163890b08be2422000c005067e03ec032800709060cf405e825d0de2054406580a700aa00240018423008e018449881f50e3a000424880b5117d0026002833f01f60194241833d017a18cc31882270a9218243f28048800f001419f8129000a000c2a780f0800b001400483550032231418f80070006089c111801b0061001e002800906aa0064462831f000e002c0b480130072003a005c00500120d5400c88c5063e11cc04282210062005400f83871c8d0026003800502a2034c00580630006089c111816d02d21f94004854b0a9e00945978141132e042401f80ea801348d4002800b044e1f940ef82230006034c2a4920f0082002400e86c900b60c52004c0050016089c0ef88bf0006018c39d80370011002e0038023000a035c1be8011010a034c114800b015a00345978031118a3cbc059400d800a0214069800b10ee035c0088379004201640148013002a0f1c00640238046001491a81df117e) (ReplayFast.packedGroup 2 0xe00286d500fa00041c2834508d20dec101848304ba3c14149804700060022000c005000200340034001800a001c053805f0002153c09b802112ba117c4a84007a46a00140008007003a3c144fe4007800a1b54000833d000e18346bf80bd04ba00240018017008e24d2003c0050daa02da000c0050002)) (q (ReplayFast.packedGroup 1 0x33c053803d06aa39147728e8f00f610040284001800a00041c280a700060ddc235805d08ce0d12001c005014e00041c28003000a017c09b845f0581) (ReplayFast.packedGroup 0 0x1840f0001000e00280010412))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27001 : (runProg 6 (evenMask 217) (s27001,get4 s27001 0) p27001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h42 h44 h82 h84 h86 h88 h90 h92 h102 h104 h106
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4285 u22 22) u42 42) u86 86) u106 106)
  have u81 := (R (R (R (R Z4286 u22 22) u42 42) u86 86) u106 106)
  have u33 := (R (R (R (R Z4287 u22 22) u42 42) u86 86) u106 106)
  have u97 := (R (R (R (R Z4288 u22 22) u42 42) u86 86) u106 106)
  have u26 := (R (R (R (R (R Z5333 u22 22) u42 42) u86 86) u90 90) u106 106)
  have good : Claims4 f s27001 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z789 79),(R (R Z5848 u42 42) u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6659,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z3024 63),(R Z7648 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u84 Z184 84),Z4983,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u26 Z1289 26),Z6068,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2326,Z6838,Z2326,Z2326⟩,Z3229⟩,⟨⟨Z406,(R (R Z5325 u22 22) u86 86),Z406,Z406⟩,⟨Z1510,(R Z6211 u82 82),Z1510,Z1510⟩,⟨(R u49 Z2548 49),Z7106,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3380⟩,⟨⟨(R u79 Z656 79),Z5648,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u44 Z1826 44),(R Z6463 u92 92),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2790,Z7321,Z2790,Z2790⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4784 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5960,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2099,Z6708,Z2099,Z2099⟩,⟨(R u44 Z3085 44),(R Z7683 u92 92),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z239 65),Z5034,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1305 26),(R Z6104 u82 82),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2372 u38 38),Z6898,(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u26 Z465 26),(R (R (R (R Z5366 u22 22) u42 42) u86 86) u106 106),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6244,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z7136,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3467⟩,⟨⟨Z705,Z5730,Z705,Z705⟩,⟨(R Z1868 u108 108),Z6504,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2855,(R Z7423 u92 92),Z2855,Z2855⟩,Z3742⟩⟩,⟨⟨⟨Z88,Z4857,Z88,Z88⟩,⟨(R (R Z1074 u81 81) u86 86),Z6000,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u44 Z2191 44),Z6745,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3151 127),Z7732,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z5083 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1392 u92 92),Z6140,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6976 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z544 79),(R (R (R (R Z5397 u22 22) u42 42) u86 86) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u88 Z1652 88),Z6312,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u84 Z2682 84),(R Z7217 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3543⟩,⟨⟨(R u15 Z728 15),(R (R Z5769 u42 42) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6560,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u88 Z2903 88),(R Z7568 u92 92),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3774⟩⟩,⟨⟨⟨Z141,(R (R Z4914 u42 42) u106 106),Z141,Z141⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z6035 u82 82),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u44 Z2250 44),Z6815,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3209⟩,⟨⟨Z354,(R (R Z5165 u42 42) u106 106),Z354,Z354⟩,⟨Z1478,(R Z6182 u82 82),Z1478,Z1478⟩,⟨(R u49 Z2515 49),(R Z7040 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3320⟩,⟨⟨Z602,(R (R Z5457 u42 42) u106 106),Z602,Z602⟩,⟨(R Z1791 u33 33),Z6428,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2732 113),(R Z7242 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3619⟩,⟨⟨(R u79 Z753 79),(R (R Z5822 u42 42) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1975 102),Z6592,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2953 113),Z7604,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z794 79),Z5853,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2062 104),Z6668,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3045 127),(R Z7656 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z194,Z5002,Z194,Z194⟩,⟨(R u26 Z1293 26),Z6079,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2343,Z6847,Z2343,Z2343⟩,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z424 1),(R (R Z5346 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1519 26),(R Z6220 u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2568 113),(R Z7114 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3397⟩,⟨⟨(R u79 Z660 79),Z5661,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u44 Z1833 44),(R Z6480 u92 92),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2806,(R Z7333 u92 92),Z2806,Z2806⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4793 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z5968,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z6714 u82 82),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨Z3099,(R Z7687 u92 92),Z3099,Z3099⟩⟩,⟨⟨Z258,(R (R Z5039 u42 42) u106 106),Z258,Z258⟩,⟨(R u26 Z1311 26),Z6112,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2378,(R Z6906 u82 82),Z2378,Z2378⟩,(R u127 Z3258 127)⟩,⟨⟨Z496,(R (R Z5371 u22 22) u86 86),Z496,Z496⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6256,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),Z7168,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3493⟩,⟨⟨Z711,(R (R Z5736 u42 42) u106 106),Z711,Z711⟩,⟨(R (R Z1893 u33 33) u38 38),Z6532,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R Z2880 u40 40),(R Z7431 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4876 u42 42) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1154 u24 24),Z6015,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2204,(R Z6753 u82 82),Z2204,Z2204⟩,⟨(R u127 Z3162 127),Z7766,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z5131 u42 42) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1398 26),Z6156,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6981 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z555 79),(R (R (R (R Z5401 u22 22) u42 42) u86 86) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1734 u33 33) u38 38) u42 42),Z6336,(R (R (R Z1734 u33 33) u38 38) u42 42),(R (R (R Z1734 u33 33) u38 38) u42 42)⟩,⟨(R u84 Z2688 84),(R (R Z7227 u82 82) u92 92),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3579⟩,⟨⟨(R u15 Z741 15),Z5774,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1957 102),Z6567,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2920 49),(R Z7575 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3799⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4941 u22 22) u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1235,Z6042,Z1235,Z1235⟩,⟨(R u44 Z2260 44),(R Z6820 u92 92),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3215⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5175 u42 42) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1482,(R Z6190 u82 82),Z1482,Z1482⟩,⟨(R u113 Z2526 113),(R Z7050 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3325⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z5601 u42 42) u106 106),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1800,Z6440,Z1800,Z1800⟩,⟨(R u113 Z2743 113),(R Z7247 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3635⟩,⟨⟨(R u15 Z761 15),Z5829,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1999 u40 40),Z6600,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2965,Z7632,Z2965,Z2965⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4740,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z940 u17 17) u20 20),Z5882,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6695,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u127 Z3056 127),(R Z7663 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z213 1),Z5009,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1297 26),Z6090,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2348,Z6881,Z2348,Z2348⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z440 65),(R (R Z5352 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1536,(R Z6226 u82 82),Z1536,Z1536⟩,⟨(R u113 Z2573 113),Z7118,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3420⟩,⟨⟨Z689,Z5704,Z689,Z689⟩,⟨Z1848,(R Z6487 u92 92),Z1848,Z1848⟩,⟨(R u63 Z2826 63),Z7351,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4797 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5986,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2125,Z6722,Z2125,Z2125⟩,⟨(R (R Z3120 u92 92) u108 108),Z7695,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5045,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1366,(R Z6124 u92 92),Z1366,Z1366⟩,⟨(R u102 Z2388 102),Z6938,(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u127 Z3262 127)⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5378 u22 22) u86 86),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1606,Z6272,Z1606,Z1606⟩,⟨Z2664,Z7172,Z2664,Z2664⟩,Z3505⟩,⟨⟨Z716,Z5750,Z716,Z716⟩,⟨(R u102 Z1899 102),Z6539,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u88 Z2889 88),Z7453,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4884 u42 42) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1161 88),Z6020,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2236 u108 108),(R Z6763 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),Z7796,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5141 u42 42) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1406 26),Z6163,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u44 Z2467 44),Z6998,(R u44 Z2467 44),(R u44 Z2467 44)⟩,(R u127 Z3295 127)⟩,⟨⟨Z565,(R (R Z5407 u22 22) u86 86),Z565,Z565⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z6402 u92 92),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2694,(R (R Z7232 u82 82) u92 92),Z2694,Z2694⟩,Z3593⟩,⟨⟨(R u79 Z745 79),Z5781,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6572,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2929 49),Z7579,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3814⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4946 u22 22) u86 86),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1274,(R Z6054 u92 92),Z1274,Z1274⟩,⟨(R u44 (R Z2264 u42 42) 44),(R Z6827 u92 92),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,Z3221⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z5192,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1497,(R Z6196 u82 82),Z1497,Z1497⟩,⟨(R u113 Z2534 113),Z7057,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3352⟩,⟨⟨(R u15 Z619 15),Z5606,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1813 u97 97),(R Z6450 u92 92),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2753,(R Z7256 u82 82),Z2753,Z2753⟩,Z3642⟩,⟨⟨(R u15 Z765 15),(R (R Z5840 u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2006 104),Z6616,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3002,(R Z7637 u92 92),Z3002,Z3002⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4749,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z950 84),Z5942,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2073 104),Z6702,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3063 127),(R Z7674 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z227 65),Z5015,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1301 26),Z6099,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2364,(R Z6889 u92 92),Z2364,Z2364⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5361 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1549 u90 90),(R Z6231 u82 82),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2598 49),Z7126,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3456⟩,⟨⟨Z695,Z5716,Z695,Z695⟩,⟨(R u104 Z1856 104),Z6495,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2847 127),(R Z7411 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4836,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1069,Z5995,Z1069,Z1069⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6736 u92 92),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u63 Z3127 63),Z7728,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z284,(R (R Z5076 u22 22) u86 86),Z284,Z284⟩,⟨Z1387,Z6132,Z1387,Z1387⟩,⟨(R Z2397 u106 106),(R Z6971 u92 92),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z524 15),(R (R Z5391 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1630 u24 24),Z6288,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2671 u20 20),(R Z7191 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3524⟩,⟨⟨Z720,Z5763,Z720,Z720⟩,⟨(R u102 Z1906 102),Z6555,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u88 Z2898 88),Z7485,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4899,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,Z6027,Z1181,Z1181⟩,⟨Z2241,(R Z6806 u92 92),Z2241,Z2241⟩,⟨Z3197,Z7817,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5150 u42 42) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1419 u20 20),(R Z6170 u82 82),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u49 Z2509 49),Z7032,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3316⟩,⟨⟨(R u44 Z581 44),(R (R Z5412 u22 22) u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1772,Z6411,Z1772,Z1772⟩,⟨(R u49 Z2717 49),(R (R Z7237 u82 82) u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3615⟩,⟨⟨(R u79 Z749 79),(R (R Z5818 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1967 102),Z6587,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2943 113),Z7588,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4950 u22 22) u86 86),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6062,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2302,Z6831,Z2302,Z2302⟩,Z3225⟩,⟨⟨(R u88 Z393 88),(R (R Z5319 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1503,(R Z6202 u82 82),Z1503,Z1503⟩,⟨(R u49 Z2544 49),(R Z7095 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3372⟩,⟨⟨(R u79 Z645 79),Z5630,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1818,(R Z6455 u92 92),Z1818,Z1818⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7290 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3649⟩,⟨⟨(R u79 Z785 79),(R (R Z5844 u42 42) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2013 104),Z6623,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7642 u92 92),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z790 79),(R (R Z5849 u42 42) u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6660,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z3025 63),(R Z7649 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u84 Z186 84),Z4987,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u26 Z1290 26),Z6070,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2327,Z6839,Z2327,Z2327⟩,(R u63 Z3232 63)⟩,⟨⟨(R u1 Z408 1),(R (R Z5341 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1512 26),(R Z6212 u82 82),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2549 49),(R Z7107 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3392⟩,⟨⟨(R u79 Z657 79),Z5650,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u44 Z1827 44),(R Z6464 u92 92),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u102 Z2793 102),Z7322,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4789 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5962 u82 82),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2102,Z6711,Z2102,Z2102⟩,⟨(R u44 Z3087 44),(R Z7684 u92 92),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z244,(R (R Z5036 u42 42) u106 106),Z244,Z244⟩,⟨(R u26 Z1306 26),Z6106,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6899,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u26 Z471 26),(R (R Z5367 u22 22) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6246 u92 92),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z7142,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3488⟩,⟨⟨Z708,(R (R Z5732 u42 42) u106 106),Z708,Z708⟩,⟨Z1871,Z6512,Z1871,Z1871⟩,⟨Z2859,(R Z7424 u92 92),Z2859,Z2859⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4862,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1075 u81 81),Z6007,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u44 Z2192 44),Z6747,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3152 127),Z7738,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z300,(R (R Z5084 u22 22) u86 86),Z300,Z300⟩,⟨Z1393,Z6147,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6978 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z545 79),(R (R (R (R Z5398 u22 22) u42 42) u86 86) u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1655 u92 92),Z6315,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u84 Z2683 84),(R Z7223 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3566⟩,⟨⟨(R u15 Z730 15),(R (R Z5770 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6563,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7569 u92 92),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3793⟩⟩,⟨⟨⟨Z159,Z4917,Z159,Z159⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z6036 u82 82),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u44 Z2251 44),Z6817,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3210⟩,⟨⟨Z364,Z5168,Z364,Z364⟩,⟨Z1479,(R Z6184 u82 82),Z1479,Z1479⟩,⟨(R u49 Z2518 49),(R (R Z7041 u82 82) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3321⟩,⟨⟨(R Z612 u92 92),Z5461,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1796,Z6435,Z1796,Z1796⟩,⟨(R u113 Z2733 113),(R Z7244 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3620⟩,⟨⟨(R u79 Z757 79),Z5823,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,Z6594,Z1977,Z1977⟩,⟨(R u113 Z2955 113),Z7611,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4733,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z810,Z5858,Z810,Z810⟩,⟨(R u104 Z2063 104),Z6672,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3049 127),(R Z7657 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z195 1),Z5004,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1294 26),Z6080,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2344,Z6853,Z2344,Z2344⟩,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z5348 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1524 u22 22),(R Z6222 u82 82),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2569 113),(R Z7115 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3399⟩,⟨⟨Z671,(R (R Z5665 u42 42) u106 106),Z671,Z671⟩,⟨Z1834,(R Z6482 u92 92),Z1834,Z1834⟩,⟨(R u63 Z2814 63),(R Z7339 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4794 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z5982 u92 92),Z1023,Z1023⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z6719 u92 92),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨Z3108,Z7688,Z3108,Z3108⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5040 u42 42) u106 106),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1341,Z6120,Z1341,Z1341⟩,⟨(R u102 Z2382 102),(R Z6907 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z506 u90 90),(R (R Z5372 u22 22) u86 86),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6260,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z7169,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3495⟩,⟨⟨Z713,Z5747,Z713,Z713⟩,⟨(R (R Z1894 u33 33) u38 38),Z6534,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7432 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1156 88),Z6016,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2229,(R Z6754 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3163 127),Z7767,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z318 15),Z5134,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1400,Z6158,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6982,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z556 79),(R (R (R (R Z5402 u22 22) u42 42) u86 86) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1735 u33 33) u38 38),Z6338,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u84 Z2689 84),(R (R Z7228 u82 82) u92 92),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3585⟩,⟨⟨(R u79 Z742 79),Z5775,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1960 102),Z6568,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2921 49),(R Z7576 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3810⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4942 u22 22) u86 86),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u26 Z1236 26),Z6043,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u44 Z2261 44),(R Z6821 u92 92),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3216⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5176 u42 42) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1494,(R Z6192 u82 82),Z1494,Z1494⟩,⟨(R u113 Z2527 113),(R Z7051 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3326⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z5603,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1808,Z6444,Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R Z7248 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3637⟩,⟨⟨(R u15 Z762 15),Z5833,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2001 u40 40),Z6607,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u26 Z2978 26),(R Z7633 u92 92),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4741,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z941 u17 17) u20 20),Z5890,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6696,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u127 Z3057 127),(R Z7664 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z221 65),Z5010,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1298 26),Z6091,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2351,Z6882,Z2351,Z2351⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z5353 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1542,(R Z6227 u82 82),Z1542,Z1542⟩,⟨(R u113 Z2575 113),Z7120,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3451⟩,⟨⟨Z690,Z5707,Z690,Z690⟩,⟨(R u104 Z1850 104),(R Z6488 u92 92),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2834 127),Z7352,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4798 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1063,Z5990,Z1063,Z1063⟩,⟨Z2128,Z6730,Z2128,Z2128⟩,⟨(R (R Z3121 u92 92) u108 108),Z7696,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z275,Z5047,Z275,Z275⟩,⟨Z1381,Z6128,Z1381,Z1381⟩,⟨(R u102 Z2389 102),Z6961,(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5380 u22 22) u86 86),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1627 u24 24),Z6280,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2668,(R (R Z7176 u82 82) u92 92),Z2668,Z2668⟩,Z3517⟩,⟨⟨Z717,Z5752,Z717,Z717⟩,⟨(R u102 Z1900 102),Z6540,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u88 Z2892 88),Z7465,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4885 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1162 88),Z6022,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2237 u108 108),(R Z6781 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3177,Z7812,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z340 79),Z5144,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1407 26),Z6164,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2478 u40 40),Z7000,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3296 127)⟩,⟨⟨Z567,(R (R Z5408 u22 22) u86 86),Z567,Z567⟩,⟨Z1765,(R Z6404 u92 92),Z1765,Z1765⟩,⟨Z2700,(R (R Z7234 u82 82) u92 92),Z2700,Z2700⟩,Z3602⟩,⟨⟨(R u79 Z746 79),Z5784,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6579,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2932 49),Z7584,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4947 u22 22) u86 86),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1277,(R Z6055 u92 92),Z1277,Z1277⟩,⟨(R u44 (R Z2265 u42 42) 44),(R Z6828 u92 92),(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,Z3222⟩,⟨⟨Z390,(R (R Z5314 u22 22) u86 86),Z390,Z390⟩,⟨Z1499,(R Z6198 u82 82),Z1499,Z1499⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7058,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3353⟩,⟨⟨(R u15 Z621 15),(R (R Z5610 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1814 u97 97),(R Z6452 u92 92),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2755,(R Z7262 u82 82),Z2755,Z2755⟩,Z3644⟩,⟨⟨(R u15 Z766 15),(R (R Z5841 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2007 104),Z6618,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3012 u106 106),(R Z7639 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4757,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z952 84),Z5954,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2074 104),Z6703,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3068,(R Z7676 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z232 65),Z5017,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1302 26),Z6100,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6890,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5362 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1550 u86 86),(R Z6232 u82 82),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2610 49),Z7127,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3458⟩,⟨⟨Z702,(R (R Z5725 u42 42) u106 106),Z702,Z702⟩,⟨(R u104 Z1857 104),Z6499,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2849 127),Z7412,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4842 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5996,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z2134 u97 97) u106 106),Z6737,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u63 Z3136 63),Z7729,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z5077 u22 22) u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1388 u92 92),Z6135,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2401,(R Z6972 u92 92),Z2401,Z2401⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z5393 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1631 u24 24),Z6290,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2673 u20 20),(R Z7194 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3536⟩,⟨⟨Z721,Z5764,Z721,Z721⟩,⟨(R u102 Z1907 102),Z6556,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u104 Z2899 104),Z7486,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4900,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z6031,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u44 Z2247 44),Z6807,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3200,Z7850,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z346 79),Z5152,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1447,(R Z6172 u82 82),Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z7034,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3317⟩,⟨⟨Z582,(R (R Z5413 u22 22) u86 86),Z582,Z582⟩,⟨(R Z1786 u33 33),Z6415,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2719 49),(R Z7238 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3616⟩,⟨⟨(R u79 Z750 79),(R (R Z5819 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1968 102),Z6588,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2946 113),Z7594,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4951 u22 22) u86 86),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6063,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2312,Z6835,Z2312,Z2312⟩,Z3226⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R (R (R Z5320 u22 22) u42 42) u86 86) u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1504,(R Z6203 u82 82),Z1504,Z1504⟩,⟨(R u49 Z2545 49),Z7096,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3373⟩,⟨⟨(R u79 Z646 79),(R (R Z5633 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u44 Z1820 44),(R Z6456 u92 92),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7291 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3651⟩,⟨⟨(R u79 Z786 79),(R (R Z5845 u42 42) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2015,Z6624,Z2015,Z2015⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7643 u92 92),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z791 79),(R (R Z5850 u42 42) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6663,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z3030 63),(R Z7650 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u84 Z187 84),Z4988,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u26 Z1291 26),Z6071,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2328,Z6845,Z2328,Z2328⟩,(R u63 Z3233 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z5342 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1513 26),(R Z6218 u82 82),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2550 49),(R Z7108 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3393⟩,⟨⟨(R u79 Z658 79),(R (R Z5656 u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1828,(R Z6472 u92 92),Z1828,Z1828⟩,⟨(R u102 Z2796 102),Z7331,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4791 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1006 84),(R Z5963 u82 82),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z2104 u33 33) u42 42),Z6712,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u44 Z3091 44),(R Z7685 u92 92),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z247,(R (R Z5037 u42 42) u106 106),Z247,Z247⟩,⟨(R u26 Z1307 26),Z6107,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u102 Z2376 102),Z6900,(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z481 u42 42),(R (R Z5369 u22 22) u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6248 u92 92),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z7149,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3489⟩,⟨⟨Z709,(R (R Z5733 u42 42) u106 106),Z709,Z709⟩,⟨Z1885,Z6519,Z1885,Z1885⟩,⟨Z2860,(R Z7425 u92 92),Z2860,Z2860⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4864,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,Z6008,Z1129,Z1129⟩,⟨(R u44 Z2193 44),(R Z6751 u82 82),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3153 127),Z7739,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5087 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1395 26),Z6148,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6979 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z5399 u22 22) u42 42) u86 86) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1712,Z6319,Z1712,Z1712⟩,⟨Z2684,(R Z7224 u82 82),Z2684,Z2684⟩,Z3572⟩,⟨⟨(R u15 Z731 15),(R (R Z5772 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6564,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7572 u92 92),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3794⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4937 u22 22) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z6039,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u44 Z2252 44),(R Z6818 u92 92),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3212⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5172 u42 42) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1480,(R (R Z6186 u82 82) u92 92),Z1480,Z1480⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7042 u82 82),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3323⟩,⟨⟨(R Z613 u108 108),Z5598,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1798,Z6436,Z1798,Z1798⟩,⟨(R u113 Z2738 113),(R Z7245 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3632⟩,⟨⟨(R u15 Z759 15),Z5824,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1989,Z6595,Z1989,Z1989⟩,⟨(R u113 Z2956 113),Z7629,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4735 u22 22) u86 86),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),Z5864,(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨(R u104 Z2064 104),Z6690,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3050 127),(R Z7658 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z5005 u42 42) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1295 26),Z6087,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2345,Z6854,Z2345,Z2345⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z5349 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1529,(R Z6223 u82 82),Z1529,Z1529⟩,⟨(R u113 Z2570 113),(R Z7116 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3412⟩,⟨⟨Z686,Z5683,Z686,Z686⟩,⟨(R u44 Z1838 44),(R Z6484 u92 92),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u63 Z2815 63),(R Z7341 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4795 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z5983 u92 92),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R Z2109 u33 33),Z6720,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R Z3118 u108 108),Z7691,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5041 u42 42) u106 106),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1343,(R Z6122 u92 92),Z1343,Z1343⟩,⟨(R u102 Z2383 102),(R Z6914 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z507 u106 106),(R (R (R (R Z5375 u22 22) u42 42) u86 86) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6263,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z7170,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3496⟩,⟨⟨Z714,Z5748,Z714,Z714⟩,⟨(R (R Z1896 u33 33) u38 38),Z6535,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7445,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1158 88),Z6018,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2230,(R Z6755 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3164 127),Z7768,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),Z5136,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1401,Z6159,Z1401,Z1401⟩,⟨Z2454,Z6989,Z2454,Z2454⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5404 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1736 u33 33) u42 42),Z6340,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R u84 Z2691 84),(R (R Z7229 u82 82) u92 92),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3589⟩,⟨⟨(R u79 Z743 79),Z5777,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6570,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2926 49),(R Z7577 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3811⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4944 u22 22) u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u26 Z1242 26),Z6050,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u44 Z2262 44),(R Z6825 u92 92),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3218⟩,⟨⟨(R u88 Z382 88),(R (R Z5177 u42 42) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1495,(R Z6194 u82 82),Z1495,Z1495⟩,⟨(R u113 Z2530 113),(R Z7052 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3327⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z5604,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1809,Z6446,Z1809,Z1809⟩,⟨(R u113 Z2745 113),(R Z7254 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3639⟩,⟨⟨(R u15 Z763 15),(R (R Z5838 u42 42) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2002 u40 40),Z6608,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2986 u42 42),(R Z7634 u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4744 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z948 84),Z5918,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6699,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z3061 127),(R Z7665 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z225 65),Z5013,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1299 26),Z6092,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2352,Z6883,Z2352,Z2352⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5356 u22 22) u42 42) u86 86) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6228 u82 82),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2594,Z7124,Z2594,Z2594⟩,Z3452⟩,⟨⟨Z691,(R (R Z5710 u42 42) u106 106),Z691,Z691⟩,⟨(R u104 Z1851 104),(R Z6490 u92 92),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2837 127),Z7353,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4827,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1064,Z5991,Z1064,Z1064⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z6731 u82 82),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R (R Z3122 u92 92) u108 108),Z7702,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u102 Z277 102),Z5052,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1382,Z6130,Z1382,Z1382⟩,⟨Z2390,Z6968,Z2390,Z2390⟩,Z3264⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z5381 u22 22) u86 86),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1628 u24 24),Z6283,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2669 u20 20),(R Z7177 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3519⟩,⟨⟨Z718,(R (R Z5761 u42 42) u106 106),Z718,Z718⟩,⟨(R u102 Z1901 102),Z6547,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7466,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4887 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z6023,Z1167,Z1167⟩,⟨(R Z2238 u108 108),Z6785,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3194,Z7815,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z341 79),Z5146,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1410 26),Z6166,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u104 Z2500 104),Z7008,(R u104 Z2500 104),(R u104 Z2500 104)⟩,(R u127 Z3297 127)⟩,⟨⟨Z579,(R (R Z5410 u22 22) u86 86),Z579,Z579⟩,⟨Z1770,Z6408,Z1770,Z1770⟩,⟨(R u49 Z2706 49),(R (R Z7235 u82 82) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3613⟩,⟨⟨(R u79 Z747 79),Z5785,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6580,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2935,Z7586,Z2935,Z2935⟩,Z3817⟩⟩,⟨⟨⟨Z176,(R (R Z4948 u22 22) u86 86),Z176,Z176⟩,⟨Z1280,(R Z6056 u92 92),Z1280,Z1280⟩,⟨Z2295,Z6829,Z2295,Z2295⟩,Z3223⟩,⟨⟨(R u88 Z391 88),(R (R Z5316 u22 22) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1500,(R Z6199 u82 82),Z1500,Z1500⟩,⟨(R u49 Z2542 49),Z7067,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3357⟩,⟨⟨(R u15 Z622 15),Z5615,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1815 u97 97),(R Z6453 u92 92),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7287 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3645⟩,⟨⟨(R u15 Z767 15),(R (R Z5842 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2009 104),Z6619,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3013 u90 90),(R Z7640 u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4761 u42 42) u106 106),Z35,Z35⟩,⟨(R u84 Z953 84),Z5955,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u104 Z2081 104),Z6704,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3071,(R Z7677 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z233 65),Z5019,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1303 26),(R Z6102 u82 82),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6891,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5363 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6236,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2621 113),Z7128,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3460⟩,⟨⟨Z703,Z5727,Z703,Z703⟩,⟨Z1860,Z6500,Z1860,Z1860⟩,⟨(R u127 Z2850 127),Z7415,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4852 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5998,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2135 u97 97),Z6738,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3137 63),Z7730,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z5078 u22 22) u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1389 u92 92),Z6136,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6973 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z539 79),(R (R Z5395 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u88 Z1646 88),Z6292,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2678,(R (R Z7215 u82 82) u92 92),Z2678,Z2678⟩,Z3538⟩,⟨⟨Z722,Z5766,Z722,Z722⟩,⟨Z1911,Z6558,Z1911,Z1911⟩,⟨(R u88 Z2900 88),Z7488,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4903,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z6032,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 Z2248 44),Z6808,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3201,Z7852,Z3201,Z3201⟩⟩,⟨⟨Z349,Z5153,Z349,Z349⟩,⟨Z1452,(R Z6174 u82 82),Z1452,Z1452⟩,⟨(R u49 Z2511 49),Z7035,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3318⟩,⟨⟨(R u44 Z585 44),(R (R Z5414 u22 22) u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1787 u33 33),Z6416,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2727 113),(R Z7239 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3617⟩,⟨⟨(R u79 Z751 79),(R (R Z5820 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1969 102),Z6590,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2947 113),Z7596,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3829⟩⟩,⟨⟨⟨Z182,Z4980,Z182,Z182⟩,⟨(R (R Z1286 u81 81) u90 90),Z6066,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2313,Z6836,Z2313,Z2313⟩,Z3227⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5321 u22 22) u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u26 Z1506 26),(R Z6204 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2546 49),Z7097,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3375⟩,⟨⟨(R u79 Z647 79),(R (R Z5634 u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1821,(R Z6459 u92 92),Z1821,Z1821⟩,⟨Z2781,(R Z7292 u82 82),Z2781,Z2781⟩,Z3661⟩,⟨⟨(R u79 Z787 79),(R (R Z5846 u42 42) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2029,Z6627,Z2029,Z2029⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7644 u92 92),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R (R Z5852 u42 42) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2061 104),Z6664,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3037 63),(R Z7651 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z189,Z4989,Z189,Z189⟩,⟨(R u26 Z1292 26),Z6072,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2342,Z6846,Z2342,Z2342⟩,(R u63 Z3234 63)⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5345 u22 22) u42 42) u86 86) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1516,(R Z6219 u82 82),Z1516,Z1516⟩,⟨(R u49 Z2551 49),(R Z7110 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3395⟩,⟨⟨(R u79 Z659 79),Z5659,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u44 Z1832 44),(R Z6477 u92 92),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2801 u86 86),(R Z7332 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4792 u22 22) u42 42) u86 86) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5964 u82 82),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R Z2105 u33 33) u42 42),Z6713,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨Z3093,(R Z7686 u92 92),Z3093,Z3093⟩⟩,⟨⟨Z249,(R (R Z5038 u42 42) u106 106),Z249,Z249⟩,⟨(R u26 Z1308 26),Z6108,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2377,(R (R Z6905 u82 82) u92 92),Z2377,Z2377⟩,(R u127 Z3257 127)⟩,⟨⟨Z486,(R (R Z5370 u22 22) u86 86),Z486,Z486⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6255,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z7151,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3491⟩,⟨⟨Z710,(R (R Z5734 u42 42) u106 106),Z710,Z710⟩,⟨(R (R Z1892 u33 33) u38 38),Z6524,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2870,(R Z7426 u92 92),Z2870,Z2870⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),Z6014,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2203,(R (R Z6752 u82 82) u92 92),Z2203,Z2203⟩,⟨(R u127 Z3154 127),Z7740,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5120 u42 42) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1397 26),Z6155,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6980 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z551 79),(R (R (R (R Z5400 u22 22) u42 42) u86 86) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1733 u33 33) u38 38) u42 42),Z6335,(R (R (R Z1733 u33 33) u38 38) u42 42),(R (R (R Z1733 u33 33) u38 38) u42 42)⟩,⟨Z2687,(R Z7226 u82 82),Z2687,Z2687⟩,Z3575⟩,⟨⟨(R u15 Z734 15),(R (R Z5773 u42 42) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6566,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2912,(R Z7574 u92 92),Z2912,Z2912⟩,Z3795⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4939 u22 22) u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z6040,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u44 Z2259 44),(R Z6819 u92 92),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3214⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5174 u42 42) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1481,(R (R Z6188 u82 82) u92 92),Z1481,Z1481⟩,⟨(R u113 Z2525 113),(R Z7043 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3324⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z5600,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1799,Z6438,Z1799,Z1799⟩,⟨(R u113 Z2739 113),(R Z7246 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3633⟩,⟨⟨(R u15 Z760 15),Z5828,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1990,Z6596,Z1990,Z1990⟩,⟨(R u113 Z2958 113),Z7631,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4738,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z5869,Z917,Z917⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6692,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u127 Z3051 127),(R Z7659 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z201 1),Z5008,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1296 26),Z6088,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2347,Z6855,Z2347,Z2347⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z5350 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1530,(R Z6224 u82 82),Z1530,Z1530⟩,⟨(R u113 Z2572 113),(R Z7117 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3417⟩,⟨⟨Z688,(R (R Z5688 u42 42) u106 106),Z688,Z688⟩,⟨(R u104 Z1845 104),(R Z6486 u92 92),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2821 63),Z7343,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4796 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5984 u92 92),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2121,Z6721,Z2121,Z2121⟩,⟨(R Z3119 u92 92),Z7694,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5043,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1364,(R Z6123 u92 92),Z1364,Z1364⟩,⟨Z2384,(R Z6920 u92 92),Z2384,Z2384⟩,(R u127 Z3261 127)⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z5377 u22 22) u86 86),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6264,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,Z7171,Z2647,Z2647⟩,Z3498⟩,⟨⟨Z715,Z5749,Z715,Z715⟩,⟨(R Z1897 u33 33),Z6536,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2886,Z7450,Z2886,Z2886⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4883 u42 42) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1159 88),Z6019,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2235,(R Z6761 u82 82),Z2235,Z2235⟩,⟨(R u127 Z3165 127),Z7794,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z328 79),Z5138,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1404,Z6160,Z1404,Z1404⟩,⟨(R u44 Z2466 44),Z6990,(R u44 Z2466 44),(R u44 Z2466 44)⟩,(R u127 Z3294 127)⟩,⟨⟨Z562,(R (R Z5406 u22 22) u86 86),Z562,Z562⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),Z6344,(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,⟨(R u84 Z2693 84),(R (R Z7230 u82 82) u92 92),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3591⟩,⟨⟨(R u79 Z744 79),Z5779,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6571,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2927 49),Z7578,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3813⟩⟩,⟨⟨⟨Z172,(R (R (R (R Z4945 u22 22) u42 42) u86 86) u106 106),Z172,Z172⟩,⟨Z1273,Z6051,Z1273,Z1273⟩,⟨(R u44 (R Z2263 u42 42) 44),(R Z6826 u92 92),(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,Z3220⟩,⟨⟨(R u104 Z386 104),Z5189,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1496,(R Z6195 u82 82),Z1496,Z1496⟩,⟨(R u113 Z2531 113),Z7055,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3351⟩,⟨⟨Z618,Z5605,Z618,Z618⟩,⟨(R Z1812 u97 97),Z6448,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2750,(R Z7255 u82 82),Z2750,Z2750⟩,Z3641⟩,⟨⟨(R u15 Z764 15),(R (R Z5839 u42 42) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2004 104),Z6615,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2992,(R Z7635 u92 92),Z2992,Z2992⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4747,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z949 84),Z5922,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6700,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z3062 127),(R Z7666 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5014 u42 42) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1300 26),Z6095,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2358,(R Z6884 u82 82),Z2358,Z2358⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5359 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6230 u82 82),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2597 49),Z7125,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3455⟩,⟨⟨Z694,Z5715,Z694,Z694⟩,⟨Z1854,(R Z6492 u92 92),Z1854,Z1854⟩,⟨(R u127 Z2846 127),Z7397,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4831 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1065,Z5994,Z1065,Z1065⟩,⟨(R (R Z2131 u97 97) u106 106),Z6735,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R (R Z3123 u92 92) u108 108),Z7709,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u102 Z282 102),Z5054,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1383,Z6131,Z1383,Z1383⟩,⟨(R u102 Z2394 102),Z6970,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z518 15),(R (R (R (R Z5390 u22 22) u42 42) u86 86) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1629,Z6284,Z1629,Z1629⟩,⟨(R Z2670 u20 20),(R (R Z7190 u82 82) u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3521⟩,⟨⟨Z719,Z5762,Z719,Z719⟩,⟨(R u102 Z1905 102),Z6548,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u104 Z2897 104),Z7467,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4896,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,Z6024,Z1168,Z1168⟩,⟨(R Z2240 u108 108),Z6790,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3195,Z7816,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z343 79),Z5149,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1413,Z6168,Z1413,Z1413⟩,⟨(R Z2503 u108 108),Z7013,(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u44 Z580 44),(R (R Z5411 u22 22) u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1771,Z6410,Z1771,Z1771⟩,⟨(R u49 Z2707 49),(R (R Z7236 u82 82) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3614⟩,⟨⟨(R u79 Z748 79),(R (R Z5817 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6586,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2940 113),Z7587,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4949 u22 22) u86 86),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6059,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2300,Z6830,Z2300,Z2300⟩,Z3224⟩,⟨⟨(R u104 Z392 104),(R (R Z5317 u22 22) u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u26 Z1501 26),(R Z6200 u82 82),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2543 49),Z7074,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3359⟩,⟨⟨(R u15 Z634 15),Z5628,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1817 u97 97),(R Z6454 u92 92),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7289 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3647⟩,⟨⟨(R u15 Z768 15),(R (R Z5843 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2010 104),Z6620,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7641 u92 92),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u81 81),Z5959,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2096,Z6706,Z2096,Z2096⟩,⟨Z3082,(R Z7682 u92 92),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5029 u42 42) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1304 26),(R Z6103 u82 82),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2371 u42 42),Z6892,(R Z2371 u42 42),(R Z2371 u42 42)⟩,(R u127 Z3253 127)⟩,⟨⟨Z459,(R (R Z5365 u22 22) u86 86),Z459,Z459⟩,⟨(R (R Z1552 u86 86) u90 90),Z6242,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2622 113),Z7134,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3465⟩,⟨⟨Z704,Z5728,Z704,Z704⟩,⟨(R u104 Z1863 104),Z6503,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2852 127),Z7422,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3733⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4855,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5999,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2189,Z6739,Z2189,Z2189⟩,⟨(R u63 Z3140 63),Z7731,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R (R Z5081 u22 22) u42 42) u86 86) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1390 u92 92),Z6139,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6974 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z543 79),(R (R Z5396 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u88 Z1647 88),Z6311,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2681,(R Z7216 u82 82),Z2681,Z2681⟩,Z3542⟩,⟨⟨Z723,(R (R Z5768 u42 42) u106 106),Z723,Z723⟩,⟨(R Z1923 u97 97),Z6559,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7567 u92 92),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3773⟩⟩,⟨⟨⟨Z139,Z4910,Z139,Z139⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z6034 u82 82),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u44 Z2249 44),Z6809,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3208⟩,⟨⟨Z353,Z5156,Z353,Z353⟩,⟨Z1470,(R Z6176 u82 82),Z1470,Z1470⟩,⟨(R u49 Z2514 49),Z7036,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3319⟩,⟨⟨Z593,(R (R Z5417 u22 22) u86 86),Z593,Z593⟩,⟨(R Z1789 u33 33),Z6420,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2731 113),(R Z7240 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3618⟩,⟨⟨(R u79 Z752 79),(R (R Z5821 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1970 102),Z6591,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2952 113),Z7602,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4981,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1287 u81 81),Z6067,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2318,Z6837,Z2318,Z2318⟩,Z3228⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5323 u22 22) u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u26 Z1507 26),(R Z6210 u82 82),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2547 49),Z7104,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3378⟩,⟨⟨(R u79 Z648 79),Z5647,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1822,(R Z6460 u92 92),Z1822,Z1822⟩,⟨(R u102 Z2787 102),Z7299,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3663⟩,⟨⟨(R u79 Z788 79),(R (R Z5847 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6628,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u63 Z3019 63),(R Z7646 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27001 ok27001)
