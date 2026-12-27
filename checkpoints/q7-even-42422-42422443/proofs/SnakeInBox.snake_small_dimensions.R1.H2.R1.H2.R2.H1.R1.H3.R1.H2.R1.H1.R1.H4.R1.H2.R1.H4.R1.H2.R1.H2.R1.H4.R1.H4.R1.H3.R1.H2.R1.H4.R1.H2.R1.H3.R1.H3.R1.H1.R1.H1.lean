import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s36970 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 103361072824358) (lf 57349)) (node (lf 864779649611399312) (lf 112160387203096) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 99740291233316286277107722) (lf 136353267253326) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 12818743400) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720901) (lf 3277173) (lf 945853785262669874) (lf 86321394720901)) (node (lf 133602945179827) (lf 12080021548) (lf 133602945179827) (lf 133602945179827)) (node (lf 12470512451469747699730) (lf 105015978065980) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445950812216) (lf 945859281344233480) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86321931657363) (lf 13087719478) (lf 909830484996472892) (lf 86321931657363)) (node (lf 138001394393267) (lf 131953073193006) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357961242) (lf 122610042732582) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958079) (lf 846774595876257842) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 117657408552976) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 7527172404258653405242) (lf 581699) (lf 581699)) (node (lf 66527500755017) (lf 891820484734795844) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473695) (lf 81371645394964) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1204363) (lf 3277139) (lf 7305712387385840779306) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 10469343260) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 14965792806) (lf 1679437) (lf 1679437)) (node (lf 1974509) (lf 118756651761672) (lf 1974509) (lf 1974509))) (node (node (lf 5301985295) (lf 3539325) (lf 1062952873400696888) (lf 5301985295)) (node (lf 64324987412501) (lf 900825483422728236) (lf 64324987412501) (lf 64324987412501)) (node (lf 14094467220) (lf 12818939996) (lf 14094467220) (lf 14094467220)) (node (lf 16980598971) (lf 108858631045128) (lf 16980598971) (lf 16980598971))) (node (node (lf 6641530511650192507012) (lf 963883583041880142) (lf 7453376426261984362564) (lf 6641530511650192507012)) (node (lf 68723570860085) (lf 105565196386356) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492372788972978204) (lf 105015306289202) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3162371) (lf 129751768203320) (lf 3162371) (lf 3162371))) (node (node (lf 88521223348365) (lf 8855139800492854706200) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490495621) (lf 7527172407557188288576) (lf 13490495621) (lf 13490495621)) (node (lf 8255266859) (lf 1004413780866187334) (lf 8255266859) (lf 8255266859)) (node (lf 3506477) (lf 1062930883168108564) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617319431) (lf 3178845) (lf 8707746001783609655338) (lf 2617319431)) (node (lf 1351139265865949226) (lf 7379535384781250838556) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1062962225558880396) (lf 107764957872136) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727597867061) (lf 103358119854088) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956877) (lf 981891930814890000) (lf 111056849027128) (lf 9731956877)) (node (lf 65424633258023) (lf 14362001452) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 1004400583371014164) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658288700) (lf 81373256155156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 7084234350616960499728) (lf 107759924904004) (lf 1253401)) (node (lf 139101174472891) (lf 136351522422836) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892581) (lf 122608700391480) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 107761535713348) (lf 3178761) (lf 3178761))) (node (node (lf 188431) (lf 6715425574329711493144) (lf 188431) (lf 188431)) (node (lf 8486466157489772093634) (lf 138551351017536) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930661) (lf 1062972121162809418) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359031) (lf 891794097059708948) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2885804043) (lf 3342697) (lf 7305757427780161077298) (lf 2885804043)) (node (lf 1974465) (lf 117658213859356) (lf 1974465) (lf 1974465)) (node (lf 16174932169) (lf 12818743304) (lf 16174932169) (lf 16174932169)) (node (lf 16577880279) (lf 97862709297160) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 119859854393388) (lf 7785480248) (lf 12013707411)) (node (lf 66524279119897) (lf 7084387489496965791790) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711885015) (lf 1062930883168428052) (lf 16711885015) (lf 16711885015)) (node (lf 974959) (lf 108861046964262) (lf 974959) (lf 974959))) (node (node (lf 118757524684948) (lf 100065222246416) (lf 115455700992082) (lf 118757524684948)) (node (lf 516143) (lf 112162400469046) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 14966227000) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 1062968268711362648) (lf 3326229) (lf 3326229))) (node (node (lf 1564815) (lf 8855256894083166552088) (lf 1564815) (lf 1564815)) (node (lf 12101532535098123534404) (lf 9298276015816687157320) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1135037413930598604) (lf 118754235899992) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3473729) (lf 93465468026918) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548869) (lf 3260747) (lf 107758314094630) (lf 548869)) (node (lf 1482885) (lf 117657945423896) (lf 1482885) (lf 1482885)) (node (lf 113813212455051) (lf 131955757547606) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974385) (lf 129750157590623) (lf 1974385) (lf 1974385))) (node (node (lf 7526974222789667537028) (lf 3408249) (lf 97863514947634) (lf 7526974222789667537028)) (node (lf 133603213631667) (lf 900819985864507436) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134419) (lf 107761535541316) (lf 14430134419) (lf 14430134419)) (node (lf 140754200477912) (lf 1062952873400696840) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10537312403) (lf 927848738104918074) (lf 945859282820808764) (lf 10537312403)) (node (lf 7010609527555859234970) (lf 7084369478396991160372) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1126021967331868874) (lf 12818743334) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8658067569) (lf 97865930866738) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237069845) (lf 138548129792016) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630403) (lf 9298059835337991585850) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 945863680263340100) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 765693307493105684) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3424599) (lf 846770192461004842) (lf 1089541)) (node (lf 102816082649227) (lf 95667980976156) (lf 102816082649227) (lf 102816082649227)) (node (lf 59929625468997) (lf 9396019208) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679251) (lf 9396191240) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 3441023) (lf 945863679390810168) (lf 13892722831)) (node (lf 64325524299797) (lf 1135012667535654956) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215151174) (lf 9396093023) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846250171) (lf 111057654333448) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838675991) (lf 1080977173353726030) (lf 8707755023276515573828) (lf 5838675991)) (node (lf 35738221977645) (lf 7527172400960118521908) (lf 35738221977645) (lf 35738221977645)) (node (lf 778327) (lf 1004410480989077554) (lf 778327) (lf 778327)) (node (lf 3252619) (lf 945859285236727868) (lf 3252619) (lf 3252619))) (node (node (lf 6936696433977169445004) (lf 819738698689380376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630279) (lf 7896125303430559924288) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 108858631249990) (lf 15906726091) (lf 15906726091)) (node (lf 3440943) (lf 7453331363877431509012) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 972870984175124522) (lf 4765048839)) (node (lf 61026049810471) (lf 7379562406379015110684) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920488879339945998) (lf 111057050353672) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724918087124272316468) (lf 882798990016725000) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10805715085) (lf 900827138058944536) (lf 972892974139195448) (lf 10805715085)) (node (lf 104465887019158) (lf 16643981356) (lf 104465887019158) (lf 104465887019158)) (node (lf 9076798002144061472918) (lf 1004406080929234964) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754468946156) (lf 909808497985142804) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 31337759285257) (lf 9297861653864642740240) (lf 909835983359918150) (lf 31337759285257)) (node (lf 106115557138589) (lf 9150422830154240180278) (lf 106115557138589) (lf 106115557138589)) (node (lf 1925351) (lf 115461539381304) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 1062958373106712646) (lf 3326217) (lf 3326217))) (node (node (lf 1319067) (lf 7527082313574408159256) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 8855355999663247949896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792233005) (lf 122609640112210) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178809) (lf 8707836061681529323540) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9597722763) (lf 3309933) (lf 846774594265645106) (lf 9597722763)) (node (lf 1466419) (lf 136349911810076) (lf 1466419) (lf 1466419)) (node (lf 13758963857) (lf 81373256474644) (lf 13758963857) (lf 13758963857)) (node (lf 16577650871) (lf 107756703383560) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 878301994572759086) (lf 7748515319844572790844) (lf 12013756563)) (node (lf 11511308765289750364184) (lf 7527172397661583638574) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16711885001) (lf 105014769303590) (lf 16711885001) (lf 16711885001)) (node (lf 2105591) (lf 9395994662) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 7379562399781945344016) (lf 118755041181784) (lf 3959660571)) (node (lf 1564847) (lf 117659958689846) (lf 1564847) (lf 1564847)) (node (lf 1876165) (lf 945860937725395004) (lf 1876165) (lf 1876165)) (node (lf 3473689) (lf 9396191324) (lf 3473689) (lf 3473689))) (node (node (lf 2214830105) (lf 9150422813661565763608) (lf 2214830105) (lf 2214830105)) (node (lf 14564270279) (lf 117661435084876) (lf 14564270279) (lf 14564270279)) (node (lf 7584211047) (lf 1062972122102333528) (lf 7584211047) (lf 7584211047)) (node (lf 3178821) (lf 97864319909926) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 1062968266563715110) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 138548666662936) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314800843) (lf 136354072559706) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 93467883945992) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 918820095555379332) (lf 3539321) (lf 1062947376379822130) (lf 918820095555379332)) (node (lf 1089973376486105234) (lf 1116992771199516716) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 8929206034056095482002) (lf 111060070424650) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 107758314094600) (lf 2056315) (lf 2056315))) (node (node (lf 10537345173) (lf 12885450816) (lf 8707836083671761879100) (lf 10537345173)) (node (lf 9224227823600260169882) (lf 9150404814656219037748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 882810541734133802) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 103363488743480) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164982626875818004) (lf 702645107706527768) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 55530505183301) (lf 9298086856935755857978) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196222757368004680) (lf 107759119622212) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162411) (lf 801722105317441556) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3211609) (lf 93464662835242) (lf 10000375941)) (node (lf 128655344124075) (lf 7527082315773431414812) (lf 128655344124075) (lf 128655344124075)) (node (lf 13758980237) (lf 12818104328) (lf 13758980237) (lf 13758980237)) (node (lf 7718199347) (lf 882786895388639240) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 878287698908119056) (lf 1062957271447273528) (lf 13892706439)) (node (lf 103915996995733) (lf 13422362668) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748167) (lf 129757338501228) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732084845) (lf 118755041148936) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282175639) (lf 14631329882) (lf 909834883848290372) (lf 12282175639)) (node (lf 68723839311917) (lf 112162266251316) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827023) (lf 105015306682418) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 1062952875548573756) (lf 3318163) (lf 3318163))) (node (node (lf 846763051944411276) (lf 927825091356885016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217785703672605851654) (lf 9298077853035035983936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250187) (lf 108859436556358) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 8707709960891962720276) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13745036271623) (lf 3260771) (lf 846774590507515954) (lf 13745036271623)) (node (lf 11745452175) (lf 9298023790048298139676) (lf 11745452175) (lf 11745452175)) (node (lf 13893197967) (lf 6376095752) (lf 13893197967) (lf 13893197967)) (node (lf 8121147507) (lf 93465468026888) (lf 8121147507) (lf 8121147507))) (node (node (lf 1543675923) (lf 900827138327379996) (lf 118753430536248) (lf 1543675923)) (node (lf 35737953558581) (lf 7379508373079091216430) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106505241) (lf 972882532805312532) (lf 48934106505241) (lf 48934106505241)) (node (lf 139105000063164) (lf 81373256548372) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 48932092846089) (lf 9664036880) (lf 1062958370959196230) (lf 48932092846089)) (node (lf 864795044787683484) (lf 7600923349557583544374) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1925315) (lf 12818546744) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 111060070498378) (lf 3457297) (lf 3457297))) (node (node (lf 1826977) (lf 9150395792063801491480) (lf 1826977) (lf 1826977)) (node (lf 40136939708425) (lf 117661166649416) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091627) (lf 1062964973599031378) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440955) (lf 81371645837332) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11476787339) (lf 3408241) (lf 882803389674061874) (lf 11476787339)) (node (lf 63225878454323) (lf 819750793317302316) (lf 63225878454323) (lf 63225878454323)) (node (lf 113263389507728) (lf 93467884380202) (lf 113263389507728) (lf 113263389507728)) (node (lf 70926621122649) (lf 118753161838600) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1220629) (lf 1080971124630487086) (lf 8707746011679214305340) (lf 1220629)) (node (lf 33539064487979) (lf 7896125293534955274286) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117012018962432152) (lf 14965735462) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2056439) (lf 801734201555959850) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 7527172381168909221904) (lf 129749620686940) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 138550679928886) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 122608163717180) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 801722100888158228) (lf 3391773) (lf 3391773))) (node (node (lf 4362346521) (lf 7600923333064909127704) (lf 4362346521) (lf 4362346521)) (node (lf 50033081294923) (lf 136353133035596) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960495) (lf 6980100188) (lf 7449960495) (lf 7449960495)) (node (lf 3293509) (lf 118753161838630) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 129750157590566) (lf 1597573)) (node (lf 32438747504683) (lf 810733698323677212) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043708269824413548682) (lf 138554572243056) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657395039200706664) (lf 107761535320072) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3154255887) (lf 3416479) (lf 945859281344233528) (lf 3154255887)) (node (lf 31339638579221) (lf 918836583665713196) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564237461) (lf 122609640505426) (lf 14564237461) (lf 14564237461)) (node (lf 8255135803) (lf 909835981346619400) (lf 8255135803) (lf 8255135803))) (node (node (lf 99516339626117) (lf 981894683016511560) (lf 103361878392892) (lf 99516339626117)) (node (lf 35738222026781) (lf 102266661453876) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718491165) (lf 105014769811498) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249018097) (lf 115458116829240) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478164998020239958036) (lf 7084252369413516525592) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 11953940559313576148996) (lf 131953878499386) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449976939) (lf 1062972120760156228) (lf 7449976939) (lf 7449976939)) (node (lf 3375405) (lf 909808493555810324) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 7305793452179133595690) (lf 13221666949)) (node (lf 59927477723179) (lf 100066027552796) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906480325) (lf 122607492284424) (lf 15906480325) (lf 15906480325)) (node (lf 16846315699) (lf 1062930883167813640) (lf 16846315699) (lf 16846315699))) (node (node (lf 149534722342920) (lf 878304191582781456) (lf 108858631045176) (lf 149534722342920)) (node (lf 1499191) (lf 13690830892) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 105013292875796) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366077) (lf 7785480200) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159239) (lf 16913031292) (lf 972885278631592004) (lf 12282159239)) (node (lf 68723570810909) (lf 117659824472116) (lf 68723570810909) (lf 68723570810909)) (node (lf 876647) (lf 122608163455032) (lf 876647) (lf 876647)) (node (lf 3449251) (lf 972885281047511108) (lf 3449251) (lf 3449251))) (node (node (lf 270351) (lf 6715398552731947221016) (lf 270351) (lf 270351)) (node (lf 127008023060679) (lf 119859653066816) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 122609103241290) (lf 1941613) (lf 1941613)) (node (lf 3309875) (lf 882786896999645204) (lf 3309875) (lf 3309875)))) (node (node (node (lf 40133852274697) (lf 3211625) (lf 97862709346354) (lf 40133852274697)) (node (lf 1433745) (lf 112160655638556) (lf 1433745) (lf 1433745)) (node (lf 8781650092016033906830) (lf 14966128648) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 846774590507466760) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422773267) (lf 107214463729708) (lf 6980075576) (lf 3422773267)) (node (lf 66524816023607) (lf 6863008546213539004462) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549287205854838808) (lf 105013293416468) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1056879) (lf 97865930522662) (lf 1056879) (lf 1056879))) (node (node (lf 119307817394325) (lf 7379508356586416799760) (lf 111057654480970) (lf 119307817394325)) (node (lf 1135012671898681500) (lf 9298023804341949300790) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 7315726437) (lf 129755190755384) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 115458117009490) (lf 3195157) (lf 3195157))) (node (node (lf 1826971) (lf 7379517368183718068248) (lf 1826971) (lf 1826971)) (node (lf 57730333745221) (lf 136352864600136) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127590605) (lf 118760074346584) (lf 139104127590605) (lf 139104127590605)) (node (lf 3350935) (lf 93462246801446) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7453250302387237781643) (lf 3506545) (lf 891810589734125618) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 837768490630152236) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131955087179920) (lf 9395757112) (lf 131955087179920) (lf 131955087179920)) (node (lf 70926620893241) (lf 7785086984) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 10182836931263069331474) (lf 13087703092) (lf 891816086486958140) (lf 10182836931263069331474)) (node (lf 94905178124558541550665754) (lf 113261375242286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626206978123) (lf 108858027065382) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023663) (lf 93467884453930) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 112159850332176) (lf 12550627475) (lf 12550627475)) (node (lf 17248559293) (lf 7527136375461634375738) (lf 17248559293) (lf 17248559293)) (node (lf 16040911047) (lf 1062954528037240892) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 891794094777745428) (lf 3522845) (lf 3522845))) (node (node (lf 12953329821) (lf 9298023787849274884120) (lf 12953329821) (lf 12953329821)) (node (lf 58829979607051) (lf 117661569302606) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175194343) (lf 14966227036) (lf 16175194343) (lf 16175194343)) (node (lf 3227975) (lf 882808885621522470) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 1062952873400696870) (lf 90117)) (node (lf 319523) (lf 9150503878454858579992) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 138552290541646) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 7785480287) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479126669) (lf 3309941) (lf 8707809056576439468082) (lf 112710479126669)) (node (lf 102816485367955) (lf 1080962874132037676) (lf 102816485367955) (lf 102816485367955)) (node (lf 12470512453668770955282) (lf 103363489030204) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445145505848) (lf 972880879511109640) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 99516071190675) (lf 1080971125167358006) (lf 909830485801779260) (lf 99516071190675)) (node (lf 103916399583387) (lf 136351119769646) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 14966030374) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445859000902036996286) (lf 882803392895287346) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 119856431841296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 7896107285733515526202) (lf 614467) (lf 614467)) (node (lf 66528037642341) (lf 909834883244310596) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 765693304271880212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3293523) (lf 7748434245155675324458) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 1116978477548273692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688581) (lf 14966030399) (lf 51132458688581) (lf 51132458688581)) (node (lf 2105585) (lf 9395994632) (lf 2105585) (lf 2105585))) (node (node (lf 9731956875) (lf 3359103) (lf 103361878130744) (lf 9731956875)) (node (lf 33538930286613) (lf 918839882200645676) (lf 33538930286613) (lf 33538930286613)) (node (lf 14497120404) (lf 9396019292) (lf 14497120404) (lf 14497120404)) (node (lf 16846315739) (lf 1062958370958917640) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 13825064995) (lf 7969885260326791331908) (lf 1237015)) (node (lf 33539064438813) (lf 8855301945472603127860) (lf 33539064438813) (lf 33539064438813)) (node (lf 1567320846287601692) (lf 122607492333618) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 3187075) (lf 9396191288) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638229) (lf 9150287705672744402968) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369609413) (lf 109964048269376) (lf 15369609413) (lf 15369609413)) (node (lf 7181262891) (lf 945864779774967878) (lf 7181262891) (lf 7181262891)) (node (lf 3522861) (lf 81371645542420) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4764803079) (lf 3244381) (lf 882798993238163498) (lf 4764803079)) (node (lf 164933992415277) (lf 102265050841116) (lf 164933992415277) (lf 164933992415277)) (node (lf 1695823) (lf 107758515421192) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 6174326792) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956877) (lf 9663963152) (lf 111057654333496) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 14630469676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 105013293023252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672121417788) (lf 846758103201841172) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13745439023113) (lf 83572547584016) (lf 1062957271447568452) (lf 13745439023113)) (node (lf 103916399665309) (lf 138550545711156) (lf 103916399665309) (lf 103916399665309)) (node (lf 1925349) (lf 108864469516344) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 972886380559138886) (lf 3211529) (lf 3211529))) (node (node (lf 516111) (lf 6862999526919656341528) (lf 516111) (lf 516111)) (node (lf 7896134315035445444742) (lf 9150666030031676768320) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930637) (lf 111058459811914) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424567) (lf 8707754996888236507156) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2885902347) (lf 3178861) (lf 846774592655032370) (lf 2885902347)) (node (lf 1974417) (lf 119857237147676) (lf 1974417) (lf 1974417)) (node (lf 13893181585) (lf 7785406472) (lf 13893181585) (lf 13893181585)) (node (lf 16577880247) (lf 97863514603528) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 548908) (lf 129750157590584) (lf 14161191059)) (node (lf 66524816023577) (lf 102266258800686) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564384921) (lf 1062972117538930708) (lf 14564384921) (lf 14564384921)) (node (lf 909407) (lf 111060070252582) (lf 909407) (lf 909407))) (node (node (lf 118757994471574) (lf 9150404794865009737744) (lf 1062964968028962898) (lf 118757994471574)) (node (lf 1581247) (lf 9150503894947532996662) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 882810542942093372) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 118756651991128) (lf 3375385) (lf 3375385))) (node (node (lf 1826959) (lf 9150404799263056248856) (lf 1826959) (lf 1826959)) (node (lf 12101460469257547055112) (lf 113263388508236) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1135039063399366860) (lf 122610042863704) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3506497) (lf 93466273333286) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155655) (lf 3293515) (lf 107759119400998) (lf 155655)) (node (lf 1876149) (lf 119856968712216) (lf 1876149) (lf 1876149)) (node (lf 129207314784459) (lf 136353804124246) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856946281) (lf 129757338304620) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918813498284261508) (lf 3424633) (lf 97864320254002) (lf 918813498284261508)) (node (lf 837769598330101906) (lf 918834384642424876) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16309248211) (lf 122608700981316) (lf 16309248211) (lf 16309248211)) (node (lf 16712122584) (lf 103361878130696) (lf 16712122584) (lf 16712122584))) (node (node (lf 12147925139) (lf 963877535123947578) (lf 8707809062073997606972) (lf 12147925139)) (node (lf 9224227824150620029098) (lf 7379517383576880857140) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 999919527894007962) (lf 14966226982) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8658067521) (lf 97865930965042) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129505521685) (lf 9150666003643397701648) (lf 51129505521685) (lf 51129505521685)) (node (lf 1663171) (lf 112162668904506) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820872) (lf 107758515617860) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260711) (lf 801722101290909716) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 882798990016839722) (lf 1409359877)) (node (lf 129205167055019) (lf 6862999529118679597084) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495254455082893380) (lf 14966423560) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7852679219) (lf 801722100888010760) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 3473791) (lf 972885277557686328) (lf 11745222795)) (node (lf 11363716799950966136882) (lf 918844280247222316) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 103366625961301253300994070) (lf 14966423656) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846119099) (lf 115454895603720) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 1135020368882270286) (lf 891820486144081988) (lf 5838921751)) (node (lf 35738221977629) (lf 109963242962996) (lf 35738221977629) (lf 35738221977629)) (node (lf 778319) (lf 972882534818578482) (lf 778319) (lf 778319)) (node (lf 3260675) (lf 972880883000999996) (lf 3260675) (lf 3260675))) (node (node (lf 720662262378037388) (lf 837753097467297816) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 47834058006599) (lf 112163071557696) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 122608834904134) (lf 15906726059) (lf 15906726059)) (node (lf 3457327) (lf 7969840197942238478356) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 972870984980430890) (lf 13355835527)) (node (lf 61026049777679) (lf 7527136358968959959068) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339913230) (lf 122609103093768) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936101522781798452) (lf 891806189405683720) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1187981) (lf 10200834072) (lf 115454895603768) (lf 1187981)) (node (lf 135252682399922) (lf 16912449580) (lf 135252682399922) (lf 135252682399922)) (node (lf 9076798001593970114710) (lf 882810540257738772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606910140) (lf 945837295004172308) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 48929945329673) (lf 864770297587662864) (lf 972886378143219782) (lf 48929945329673)) (node (lf 139101174472885) (lf 9297996782744185028662) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990887) (lf 122609640030264) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 108861047341126) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 7600869289869380583448) (lf 1319063) (lf 1319063)) (node (lf 1646665) (lf 9150503904843137646664) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623630630988) (lf 115461539561554) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3211577) (lf 972858891157831700) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10403029131) (lf 3211631) (lf 7305793456577180106802) (lf 10403029131)) (node (lf 32439284441139) (lf 138548935098396) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174915729) (lf 122605479755796) (lf 16174915729) (lf 16174915729)) (node (lf 9150697582724241866934) (lf 108856349229064) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 900827139535339566) (lf 7969876248729490063420) (lf 14161240211)) (node (lf 11511308769138242404376) (lf 109962840309806) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 14564270233) (lf 105015306240038) (lf 14564270233) (lf 14564270233)) (node (lf 2105583) (lf 9396092966) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 105562780467216) (lf 1062968266563846232) (lf 6107144219)) (node (lf 1581121) (lf 9298140897932261146678) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1004418178241675324) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 129751768203368) (lf 3490073) (lf 3490073))) (node (node (lf 2214830097) (lf 9297996766251510611992) (lf 2214830097) (lf 2214830097)) (node (lf 14564270277) (lf 9150548943038434689100) (lf 14564270277) (lf 14564270277)) (node (lf 7584211023) (lf 118760074543192) (lf 7584211023) (lf 7584211023)) (node (lf 3195205) (lf 103358120001574) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 118755041148966) (lf 1106053)) (node (lf 10847144907794593103878) (lf 9150666008041444212760) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439435) (lf 138553095848026) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657386792662171752) (lf 97865930522632) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1171471) (lf 3187075) (lf 882808885621522488) (lf 1171471)) (node (lf 1089973376620322962) (lf 1135007169977434156) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14564352197) (lf 122609103634506) (lf 14564352197) (lf 14564352197)) (node (lf 8389615707) (lf 107759119400968) (lf 8389615707) (lf 8389615707))) (node (node (lf 99516071190661) (lf 13087801408) (lf 972880881390387260) (lf 99516071190661)) (node (lf 1548349) (lf 9297978767246163886132) (lf 1548349) (lf 1548349)) (node (lf 68725718605901) (lf 945860936517435434) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050873) (lf 107761535320120) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736280084) (lf 6420169582758764707864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940561512800755778) (lf 117660227125306) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13282196226605860044872) (lf 122608700686404) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3195179) (lf 846758097833099284) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1155205) (lf 3277145) (lf 93465468141610) (lf 1155205)) (node (lf 128654538793098) (lf 98966515908636) (lf 128654538793098) (lf 128654538793098)) (node (lf 130305886871749) (lf 14965587976) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880275) (lf 891794094777597960) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 107212047745040) (lf 107759924707384) (lf 13892968591)) (node (lf 12148170901) (lf 1080973869248479276) (lf 12148170901) (lf 12148170901)) (node (lf 135804250415315) (lf 12818940020) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732019261) (lf 6980075528) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429659287) (lf 16107724912) (lf 909834884653596740) (lf 14429659287)) (node (lf 68723839311901) (lf 8855355988668131672116) (lf 68723839311901) (lf 68723839311901)) (node (lf 843877) (lf 122607492726834) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 103363489202236) (lf 3326211) (lf 3326211))) (node (node (lf 846764701413179532) (lf 10200907800) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 98531217821732469624815622) (lf 113262583201856) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846250155) (lf 972888576562495562) (lf 16846250155) (lf 16846250155)) (node (lf 3195187) (lf 846758101591228436) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13745036271621) (lf 3309923) (lf 882803388063350834) (lf 13745036271621)) (node (lf 16040452267) (lf 109961632350236) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 14966030344) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 1062942977795899400) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 10469269532) (lf 118754235842616) (lf 1812111379)) (node (lf 31339772813337) (lf 7527082325669036064814) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426882073) (lf 1004421474092253204) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754468831420) (lf 1062930885316018196) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 84628054252200188107210772) (lf 95667175669776) (lf 108859436630086) (lf 84628054252200188107210772)) (node (lf 1135012671898730676) (lf 105565330604086) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1990851) (lf 14966030392) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 1062960572129968202) (lf 3490065) (lf 3490065))) (node (node (lf 1269911) (lf 9297969744653746339864) (lf 1269911) (lf 1269911)) (node (lf 57730333745223) (lf 9150548940839411433544) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127639757) (lf 1062964968028889170) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473723) (lf 1062930883168501780) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11476885643) (lf 3441009) (lf 882803390479368242) (lf 11476885643)) (node (lf 63225878437907) (lf 900815587817930796) (lf 63225878437907) (lf 63225878437907)) (node (lf 1080977173958426768) (lf 105015306977330) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 66528306077785) (lf 6174474248) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 29139004497941) (lf 878304193998700596) (lf 882808888842813500) (lf 29139004497941)) (node (lf 32439015923739) (lf 112161863598126) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 105015977410598) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 93467884060714) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 109960827043856) (lf 7785480284) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 9150666024534118629430) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449927719) (lf 103361072848956) (lf 7449927719) (lf 7449927719)) (node (lf 3440925) (lf 81367618863124) (lf 3440925) (lf 3440925))) (node (node (lf 4362346513) (lf 105563317338136) (lf 4362346513) (lf 4362346513)) (node (lf 58829174317131) (lf 138552156323916) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449731119) (lf 14966128732) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 6174474278) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 801734195918815274) (lf 1138823)) (node (lf 25841543503883) (lf 837755296490553372) (lf 25841543503883) (lf 25841543503883)) (node (lf 8634004080183119200394) (lf 138555109113976) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194349) (lf 108861046964232) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301739535) (lf 3441021) (lf 972880879511109688) (lf 5301739535)) (node (lf 64325255864371) (lf 12482723884) (lf 64325255864371) (lf 64325255864371)) (node (lf 14497235140) (lf 118760074739800) (lf 14497235140) (lf 14497235140)) (node (lf 16980599027) (lf 945864778902454280) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312389) (lf 13423370312) (lf 1062952873401057340) (lf 10537312389)) (node (lf 68723839311931) (lf 9297996781644673400884) (lf 68723839311931) (lf 68723839311931)) (node (lf 1567320846287716428) (lf 93465468461098) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 17249018049) (lf 118756651761720) (lf 17249018049) (lf 17249018049))) (node (node (lf 86322065875085) (lf 7526974227183351070744) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940561512599404548) (lf 136351925076026) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315742795) (lf 107764958265412) (lf 7315742795) (lf 7315742795)) (node (lf 3391789) (lf 972858889278521364) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1613957) (lf 3440987) (lf 7453367404769078444074) (lf 1613957)) (node (lf 164930771066922) (lf 9150404801462079504412) (lf 164930771066922) (lf 164930771066922)) (node (lf 13758931085) (lf 12818251784) (lf 13758931085) (lf 13758931085)) (node (lf 16309182643) (lf 81371645247496) (lf 16309182643) (lf 16309182643))) (node (node (lf 149535729000462) (lf 900827137522073616) (lf 1062958370958917688) (lf 149535729000462)) (node (lf 31339772796967) (lf 1117004865827602476) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 122605478920212) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329235005) (lf 129750157590536) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 1135039060579942512) (lf 8707836088069808390212) (lf 14429642887)) (node (lf 68723570745373) (lf 119858847760436) (lf 68723570745373) (lf 68723570745373)) (node (lf 942183) (lf 107756703440952) (lf 942183) (lf 942183)) (node (lf 3482023) (lf 107761535516740) (lf 3482023) (lf 3482023))) (node (node (lf 778273) (lf 6862972505321892069400) (lf 778273) (lf 778273)) (node (lf 118210990497927) (lf 9298140903429819285568) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930667) (lf 111057654505546) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326259) (lf 882786897804951572) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740205138888510980100) (lf 3228009) (lf 97863514652722) (lf 9740205138888510980100)) (node (lf 1974447) (lf 9298077833243826683932) (lf 1974447) (lf 1974447)) (node (lf 13893214409) (lf 129755190755336) (lf 13893214409) (lf 13893214409)) (node (lf 16712130791) (lf 882803388063301640) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 107214597963820) (lf 129749620588600) (lf 5570453523)) (node (lf 66524279136281) (lf 7084369475098456277038) (lf 66524279136281) (lf 66524279136281)) (node (lf 12691900403601495359512) (lf 81370840555540) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1056863) (lf 9395699750) (lf 1056863) (lf 1056863))) (node (node (lf 87971199107220) (lf 98965710602256) (lf 1062960569982451786) (lf 87971199107220)) (node (lf 532543) (lf 7527172402059630149686) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 129757338239032) (lf 7852597349) (lf 7852597349)) (node (lf 3227925) (lf 115458117107794) (lf 3227925) (lf 3227925))) (node (node (lf 1237135) (lf 7527091320773662916632) (lf 1237135) (lf 1237135)) (node (lf 48933166948361) (lf 138551887888456) (lf 48933166948361) (lf 48933166948361)) (node (lf 1135039063399416036) (lf 118753631895640) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375425) (lf 882798990016725030) (lf 3375425) (lf 3375425)))) (node (node (node (lf 86321394720907) (lf 3539313) (lf 7748542335944778924082) (lf 86321394720907)) (node (lf 92487031319405306755432466) (lf 864790088797028396) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728595) (lf 12818939960) (lf 1728595) (lf 1728595)) (node (lf 66527500640313) (lf 882808885621522440) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182836929063844724740) (lf 878304194132918326) (lf 891816087292264508) (lf 10182836929063844724740)) (node (lf 94905178124558541550600218) (lf 9150512897748741242926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398212635) (lf 122608834625574) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023647) (lf 1062942979943923754) (lf 2023647) (lf 2023647))) (node (node (lf 14698111123) (lf 9150503874056812068880) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231151776) (lf 105565599039546) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781959) (lf 1062972120223285308) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 972858889278373908) (lf 3359007) (lf 3359007))) (node (node (lf 10805780625) (lf 7527172385566955733016) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233317385855918146) (lf 9150548944137946316878) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194319) (lf 129755190755432) (lf 16175194319) (lf 16175194319)) (node (lf 3260743) (lf 891816085010481190) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 909834881834975270) (lf 155653)) (node (lf 352291) (lf 113259898847256) (lf 352291) (lf 352291)) (node (lf 120410416455883) (lf 119861129461846) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040714415) (lf 14966227048) (lf 16040714415) (lf 16040714415))) (node (node (lf 112710479093893) (lf 3342709) (lf 972875382221635634) (lf 112710479093893)) (node (lf 133603213615283) (lf 1135006070465789996) (lf 133603213615283) (lf 133603213615283)) (node (lf 14698602707) (lf 122608164110396) (lf 14698602707) (lf 14698602707)) (node (lf 140754200477912) (lf 103360267517960) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10268876947) (lf 1135014320695902262) (lf 8707773033276978577468) (lf 10268876947)) (node (lf 138001394393259) (lf 138550143057966) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825607806998102042) (lf 12818645030) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105473) (lf 945853787678588978) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 131951059927056) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 109963645616186) (lf 680003) (lf 680003)) (node (lf 62129454227529) (lf 1004413780731969604) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522847) (lf 7231889370199221420052) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3342675) (lf 801734199140040746) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 1134992876326191132) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928551710789) (lf 14966128703) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990771) (lf 9396092936) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 3383707) (lf 891820483057057848) (lf 9731956871)) (node (lf 64325524332597) (lf 12885426220) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761367) (lf 14966423644) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 108859436351496) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677910023) (lf 13825065027) (lf 891820484533469252) (lf 1677910023)) (node (lf 68723570860077) (lf 9150449850652492824628) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 860290894866645042) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 882808890453426236) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638221) (lf 9297861658262689251352) (lf 103914654638221) (lf 103914654638221)) (node (lf 13758931077) (lf 9150485886046581620800) (lf 13758931077) (lf 13758931077)) (node (lf 16040960235) (lf 108858027245638) (lf 16040960235) (lf 16040960235)) (node (lf 3359023) (lf 7231970434992514236436) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3277149) (lf 891806191687614506) (lf 2617368583)) (node (lf 1433647) (lf 9150422815860589019164) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 122608700391432) (lf 43435743043599) (lf 43435743043599)) (node (lf 112434676557187077582389300) (lf 801734195516096520) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1187983) (lf 13087408144) (lf 1062960569982206008) (lf 1187983)) (node (lf 93696104730989123407757334) (lf 1135026961187029036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 122605479067668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067180221) (lf 882786900220870676) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31337759301641) (lf 9150269686876188377104) (lf 107759925002308) (lf 31337759301641)) (node (lf 139100906021045) (lf 9298239976024551850036) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990885) (lf 111063492804664) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 108861047144518) (lf 3260681) (lf 3260681))) (node (node (lf 778255) (lf 7084360455804573614104) (lf 778255) (lf 778255)) (node (lf 8486430125394151096454) (lf 9298276011418640646208) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930605) (lf 122609103437898) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506487) (lf 7969903248337021779988) (lf 3506487) (lf 3506487)))) (node (node (node (lf 5033385995) (lf 3244397) (lf 846774593460338738) (lf 5033385995)) (node (lf 16174817425) (lf 9298140883638609985564) (lf 16174817425) (lf 16174817425)) (node (lf 16174932113) (lf 14966226952) (lf 16174932113) (lf 16174932113)) (node (lf 16577781975) (lf 97864319909896) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 1597484) (lf 7305793462074738245692) (lf 12013723795)) (node (lf 11511056563710617616408) (lf 105564793733166) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 136903762043081) (lf 105013293514772) (lf 136903762043081) (lf 136903762043081)) (node (lf 115457138689183988937637950) (lf 115458116829222) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 118757994471572) (lf 7379535378184181071888) (lf 118754235875416) (lf 118757994471572)) (node (lf 1564859) (lf 113261912113206) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 909832140706365500) (lf 15906676933) (lf 15906676933)) (node (lf 3408153) (lf 9396093020) (lf 3408153) (lf 3408153))) (node (node (lf 8191210140627507527822) (lf 9297978751853001097240) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13490512069) (lf 8855365009061525962828) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 1062968272133914712) (lf 1957999) (lf 1957999)) (node (lf 3522881) (lf 97860293378086) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 1062957271447273510) (lf 155659)) (node (lf 15302295684) (lf 131951596797976) (lf 15302295684) (lf 15302295684)) (node (lf 120410282221707) (lf 138552827412566) (lf 120410282221707) (lf 120410282221707)) (node (lf 70926084186217) (lf 81373255860232) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 918820095555379338) (lf 3449251) (lf 1062947375842918450) (lf 918820095555379338)) (node (lf 1089973376620331187) (lf 963870381587218476) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14698569875) (lf 108861047169094) (lf 14698569875) (lf 14698569875)) (node (lf 140754200477912) (lf 891820483057057800) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 86321931657349) (lf 13087752250) (lf 972880879779774524) (lf 86321931657349)) (node (lf 9224227824150620029082) (lf 7527091336166825705524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126021967331868826) (lf 105014769418282) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658034801) (lf 1062947377990434866) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569877) (lf 9298239956233342550032) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 9298077849736501100602) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 122608700588100) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309863) (lf 6936777493816350752788) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3539287) (lf 909820588183715882) (lf 4630585349)) (node (lf 129204361715851) (lf 7084360458003596869660) (lf 129204361715851) (lf 129204361715851)) (node (lf 13758980293) (lf 105013292728328) (lf 13758980293) (lf 13758980293)) (node (lf 7986896947) (lf 81367618715656) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706443) (lf 3506559) (lf 107758314094648) (lf 13892706443)) (node (lf 11363716799950966136852) (lf 963880277192015916) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 103367511432038939215151126) (lf 129755191017580) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298289549712696230074) (lf 118754235842568) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893331) (lf 14362894422) (lf 7748542345840383574084) (lf 10268893331)) (node (lf 68723839311925) (lf 8855337974269622157364) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827035) (lf 1004421476105519154) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 103363489005628) (lf 3285391) (lf 3285391))) (node (node (lf 846764701413228692) (lf 864774695634173976) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 98531217821735768226848834) (lf 8855355995265201438784) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943819) (lf 1062958370959122502) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 846758099980615700) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 1062942977796407338) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 105563585773596) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13893198023) (lf 118760074313736) (lf 13893198023) (lf 13893198023)) (node (lf 13724936103172250566708) (lf 945849385739436040) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1319057) (lf 10201096216) (lf 1062964968028782648) (lf 1319057)) (node (lf 1107989974220161174) (lf 1117024657037197356) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777753) (lf 1004413777510744084) (lf 1777753) (lf 1777753)) (node (lf 140754468946108) (lf 972858892768444436) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 48932092846101) (lf 900799095143497744) (lf 8707836089169320017990) (lf 48932092846101)) (node (lf 139101174472861) (lf 7379562420672666271798) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892547) (lf 118760074313784) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 972888579582394442) (lf 3408145) (lf 3408145))) (node (node (lf 1319055) (lf 98966247473176) (lf 1319055) (lf 1319055)) (node (lf 48933166964805) (lf 9298077857433082495048) (lf 48933166964805) (lf 48933166964805)) (node (lf 110016382146554406048989228) (lf 115455701016658) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359035) (lf 81370840530964) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11476770955) (lf 3285391) (lf 7453367409167124955186) (lf 11476770955)) (node (lf 63225610018867) (lf 9298239962830412316700) (lf 63225610018867) (lf 63225610018867)) (node (lf 16174882961) (lf 12818939942) (lf 16174882961) (lf 16174882961)) (node (lf 2039929) (lf 111055640920072) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 927848737299611694) (lf 882808887232200764) (lf 14161436819)) (node (lf 11511308769138242387992) (lf 9150485876150976970798) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 16711884953) (lf 122607492284454) (lf 16711884953) (lf 16711884953)) (node (lf 2105567) (lf 129751768203302) (lf 2105567) (lf 2105567))) (node (node (lf 3959644179) (lf 8855301925681393827856) (lf 118755041280088) (lf 3959644179)) (node (lf 11806208975238779568160) (lf 131953610063926) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449944167) (lf 972882535489667132) (lf 7449944167) (lf 7449944167)) (node (lf 3522841) (lf 9396191336) (lf 3522841) (lf 3522841))) (node (node (lf 4362346525) (lf 7379562404179991855128) (lf 4362346525) (lf 4362346525)) (node (lf 118760746303684) (lf 119860458373196) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584210991) (lf 118755041206360) (lf 7584210991) (lf 7584210991)) (node (lf 3227973) (lf 107756703383590) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 6980075558) (lf 1138821)) (node (lf 10847144912192639614982) (lf 9298239960631389061144) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314768011) (lf 9298276025712291807322) (lf 129207314768011) (lf 129207314768011)) (node (lf 1657395039200723052) (lf 9395699720) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1140973579) (lf 3219847) (lf 891816085010481208) (lf 1140973579)) (node (lf 1482805) (lf 864793387331960876) (lf 1482805) (lf 1482805)) (node (lf 14564352149) (lf 115461539856466) (lf 14564352149) (lf 14564352149)) (node (lf 8389615675) (lf 1062957271447273480) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268876933) (lf 927851487487967304) (lf 103361073086524) (lf 10268876933)) (node (lf 35738222026805) (lf 7084387492795500675124) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398229021) (lf 972882534281707562) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050865) (lf 108861046964280) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164998020239958042) (lf 6641530511643681980440) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11953832472922519257092) (lf 9298122885732774887482) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13282196226605860028488) (lf 1062957277017636932) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3244331) (lf 882786895388934164) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3293529) (lf 93466273447978) (lf 13221601413)) (node (lf 128655344099466) (lf 9297969746852769595420) (lf 128655344099466) (lf 128655344099466)) (node (lf 112713566560397) (lf 105014769303560) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880243) (lf 81370034634760) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 878297594512916496) (lf 972886377069330488) (lf 7600842263877932630150)) (node (lf 12685058197) (lf 1117002666804314156) (lf 12685058197) (lf 12685058197)) (node (lf 119311441748119) (lf 9396191327) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926889558125) (lf 7785381896) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159251) (lf 16644595832) (lf 945863680062013508) (lf 12282159251)) (node (lf 33538661785629) (lf 9298077846437966217268) (lf 33538661785629) (lf 33538661785629)) (node (lf 876645) (lf 1062954527366152242) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 891820487754694724) (lf 3350935) (lf 3350935))) (node (node (lf 270363) (lf 1116976278525018136) (lf 270363) (lf 270363)) (node (lf 118211393167559) (lf 9150512907644345892928) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 1004421477716131914) (lf 15772246187) (lf 15772246187)) (node (lf 3227955) (lf 7305793440084505690132) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40133315338245) (lf 3342691) (lf 945853783786061874) (lf 40133315338245)) (node (lf 1071961176664260750) (lf 9150485866255372320796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13893165199) (lf 12818645000) (lf 13893165199) (lf 13893165199)) (node (lf 8121147447) (lf 93466273333256) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 10469531676) (lf 1062968266563715128) (lf 3422724115)) (node (lf 66524279136309) (lf 98967723868206) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426767385) (lf 81370236551188) (lf 66526426767385) (lf 66526426767385)) (node (lf 1056891) (lf 81373256646676) (lf 1056891) (lf 1056891))) (node (node (lf 84628054252200188107210760) (lf 6715425569931664982032) (lf 945866979402203210) (lf 84628054252200188107210760)) (node (lf 1135012671898730652) (lf 8855301946572114755638) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1089999768121016514) (lf 12818645048) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3522833) (lf 111060070596682) (lf 3522833) (lf 3522833))) (node (node (lf 1269903) (lf 6863008534118911098904) (lf 1269903) (lf 1269903)) (node (lf 48933166964745) (lf 119860189937736) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104396091621) (lf 115461539659858) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506491) (lf 81371645935636) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13624369291) (lf 3457393) (lf 8707746006181656166450) (lf 13624369291)) (node (lf 92484965266054652776169490) (lf 11677319212) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131955221430416) (lf 97865930891314) (lf 131955221430416) (lf 131955221430416)) (node (lf 66528306077753) (lf 6979780616) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83417800140907063963435012) (lf 900827139937992756) (lf 7453376421863937851452) (lf 83417800140907063963435012)) (node (lf 67623924949035) (lf 8855355985369596788782) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398278219) (lf 107764957872166) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 882798994848776234) (lf 2056415) (lf 2056415))) (node (node (lf 12550643867) (lf 9150485859658302554128) (lf 129750157590632) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 9298276005921082507318) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986798631) (lf 105015977771068) (lf 7986798631) (lf 7986798631)) (node (lf 3473693) (lf 846758097832951828) (lf 3473693) (lf 3473693))) (node (node (lf 10805813401) (lf 8855301930079440338968) (lf 10805813401) (lf 10805813401)) (node (lf 43435877294091) (lf 9150666036628746534988) (lf 43435877294091) (lf 43435877294091)) (node (lf 110620845065368920025317422) (lf 129749620613212) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3162439) (lf 129749620293670) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3195219) (lf 6936777505910978658346) (lf 1204359)) (node (lf 58827831877675) (lf 864776894657429532) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058123378647646346) (lf 9298276037806919712880) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974511) (lf 111060070252552) (lf 1974511) (lf 1974511))) (node (node (lf 5301723147) (lf 3473789) (lf 103360267518008) (lf 5301723147)) (node (lf 33538661834773) (lf 1116994970222805036) (lf 33538661834773) (lf 33538661834773)) (node (lf 14497235092) (lf 118756651819096) (lf 14497235092) (lf 14497235092)) (node (lf 16980599019) (lf 972886377069330440) (lf 16980599019) (lf 16980599019))) (node (node (lf 12147990677) (lf 1080973874818842696) (lf 103361878491196) (lf 12147990677)) (node (lf 33539064504365) (lf 7379562419573154644020) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567303803656044572) (lf 122606955855914) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 17248952513) (lf 9395994680) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914386186389) (lf 7600761203478323494936) (lf 103914386186389) (lf 103914386186389)) (node (lf 13758963909) (lf 138550948364346) (lf 13758963909) (lf 13758963909)) (node (lf 7315742763) (lf 107759924928580) (lf 7315742763) (lf 7315742763)) (node (lf 3440941) (lf 81370034929684) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1105927) (lf 3490139) (lf 7969876238833885413418) (lf 1105927)) (node (lf 1351139265865949226) (lf 9297978754052024352796) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 15906480269) (lf 14965735432) (lf 15906480269) (lf 15906480269)) (node (lf 1126035163082014898) (lf 93461307244552) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1224996691971784712) (lf 927848735286345744) (lf 108859436351544) (lf 1224996691971784712)) (node (lf 65424767508519) (lf 1135019264605519916) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 860280997248581652) (lf 135804116164807) (lf 135804116164807)) (node (lf 68726792364093) (lf 81373256007700) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 6641512492847125954576) (lf 972885279436898372) (lf 14429905047)) (node (lf 106115557187765) (lf 9298140896832749518900) (lf 106115557187765) (lf 106115557187765)) (node (lf 942187) (lf 107764957872184) (lf 942187) (lf 942187)) (node (lf 3514795) (lf 107761535615044) (lf 3514795) (lf 3514795))) (node (node (lf 221207) (lf 95667712540696) (lf 221207) (lf 221207)) (node (lf 127008023109831) (lf 131954281152576) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722712141) (lf 122609103339594) (lf 62129722712141) (lf 62129722712141)) (node (lf 3375413) (lf 8707745989688981749780) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205143286557491204) (lf 3260777) (lf 1062947375842525234) (lf 9740205143286557491204)) (node (lf 16174669969) (lf 113260167282716) (lf 16174669969) (lf 16174669969)) (node (lf 16174932173) (lf 129749620613128) (lf 16174932173) (lf 16174932173)) (node (lf 16712130775) (lf 891810587452260360) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 109964249595948) (lf 7785381944) (lf 10134659219)) (node (lf 35737953542169) (lf 100067235512366) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549304248486395928) (lf 122605479460884) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1007735) (lf 103363488743462) (lf 1007735) (lf 1007735))) (node (node (lf 972865490711134356) (lf 7084369458605781860368) (lf 111058459885642) (lf 972865490711134356)) (node (lf 516155) (lf 109963377180726) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 12818743352) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 118756651794520) (lf 3277077) (lf 3277077))) (node (node (lf 1564823) (lf 7600878297068635340824) (lf 1564823) (lf 1564823)) (node (lf 57729259970569) (lf 9150666034429723279432) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080994218402152652) (lf 122610042765400) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3408193) (lf 891806189405683750) (lf 3408193) (lf 3408193)))) (node (node (node (lf 112709673787531) (lf 3178869) (lf 909824989048946738) (lf 112709673787531)) (node (lf 102816619602099) (lf 900818886352863276) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618214931) (lf 9396019256) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955258445950943320) (lf 891816085010481160) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10182836931262867980292) (lf 900827140072210486) (lf 8707755018878469062716) (lf 10182836931262867980292)) (node (lf 103916399648939) (lf 117659421818926) (lf 103916399648939) (lf 103916399648939)) (node (lf 50033349713947) (lf 122609103093798) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023615) (lf 93467884552234) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 113259361976336) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 9150449853951027707962) (lf 1597507) (lf 1597507)) (node (lf 135255904018630) (lf 105015977869372) (lf 135255904018630) (lf 135255904018630)) (node (lf 3408159) (lf 81370840088596) (lf 3408159) (lf 3408159))) (node (node (lf 12953329817) (lf 109961363914776) (lf 12953329817) (lf 12953329817)) (node (lf 99739700883462732043010058) (lf 119860592590926) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 129749620686943) (lf 16040943823) (lf 16040943823)) (node (lf 3293511) (lf 945859281344233510) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 972885277557686310) (lf 286725)) (node (lf 417827) (lf 9150512885654113337368) (lf 417827) (lf 417827)) (node (lf 129206509478091) (lf 9150566962934502342742) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855513644349823500462) (lf 129755190820972) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 3252619) (lf 972875383026942002) (lf 702640716170477700)) (node (lf 102816619585683) (lf 864791188308672556) (lf 102816619585683) (lf 102816619585683)) (node (lf 16309215443) (lf 107764958462020) (lf 16309215443) (lf 16309215443)) (node (lf 17181909238) (lf 103361072824328) (lf 17181909238) (lf 17181909238))) (node (node (lf 99516339626131) (lf 900827140340645946) (lf 945859282015502396) (lf 99516339626131)) (node (lf 102816351084699) (lf 9298276001523035996206) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407790235) (lf 129755190755366) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067577) (lf 972875385442861106) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537051025429) (lf 136349106503696) (lf 33537051025429) (lf 33537051025429)) (node (lf 1614019) (lf 9150485882748046737466) (lf 1614019) (lf 1614019)) (node (lf 66527500738633) (lf 945863686705791044) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162407) (lf 7305676346494193844244) (lf 3162407) (lf 3162407)))) (node (node (node (lf 873778601320824964) (lf 3359063) (lf 801734199945347114) (lf 873778601320824964)) (node (lf 90068884532267569981440010) (lf 7600842270470639566876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59929625469003) (lf 12818939912) (lf 59929625469003) (lf 59929625469003)) (node (lf 7986913395) (lf 129751768203272) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745239183) (lf 3408255) (lf 909834881834975288) (lf 11745239183)) (node (lf 64325255864341) (lf 1116998268757737516) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 12818940008) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250203) (lf 111056849027080) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691192343) (lf 13826023502) (lf 891820485338775620) (lf 3691192343)) (node (lf 68723570860061) (lf 9298023803242437673012) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 882810542271004722) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 909830488217698364) (lf 3219847) (lf 3219847))) (node (node (lf 103914386137229) (lf 810731499300421656) (lf 103914386137229) (lf 103914386137229)) (node (lf 8412634141899923931268) (lf 9298059838636526469184) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846266603) (lf 122608834805830) (lf 16846266603) (lf 16846266603)) (node (lf 3408175) (lf 7305757411287486660628) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 945849387216158762) (lf 4764852231)) (node (lf 25841409253391) (lf 9297996768450533867548) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556239) (lf 108858027065352) (lf 61028197556239) (lf 61028197556239)) (node (lf 13724936103172250681396) (lf 93462246801416) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10805715085) (lf 1080971122617221136) (lf 111058459639864) (lf 10805715085)) (node (lf 135801968418967) (lf 16107044908) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 860290892853379092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224653501) (lf 891794099475628052) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 18143619751945) (lf 85771570872336) (lf 1062957271984472132) (lf 18143619751945)) (node (lf 139100906021021) (lf 7084387493895012302902) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876163) (lf 122609103093816) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 108861047242822) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614215221262) (lf 7379508360984463310872) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466154191170060422) (lf 112163608428616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722466349) (lf 115455097012306) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522871) (lf 909808495569223700) (lf 3522871) (lf 3522871)))) (node (node (node (lf 5033517067) (lf 3260781) (lf 8707709977384637136946) (lf 5033517067)) (node (lf 131954281660560) (lf 131951865233436) (lf 131954281660560) (lf 131954281660560)) (node (lf 16174915785) (lf 105013293711380) (lf 16174915785) (lf 16174915785)) (node (lf 16577781943) (lf 103358120001544) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 878300895061114926) (lf 7453367414664683094076) (lf 14161207443)) (node (lf 11511308769138242404404) (lf 9298023799943902789678) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 119311441666201) (lf 122605479559188) (lf 119311441666201) (lf 119311441666201)) (node (lf 2105595) (lf 118756651761702) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 102264245534736) (lf 1062968266563747928) (lf 1269787)) (node (lf 1564855) (lf 9150512902146787754038) (lf 1564855) (lf 1564855)) (node (lf 1941733) (lf 1004413780195098684) (lf 1941733) (lf 1941733)) (node (lf 3424537) (lf 129751768203356) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 102264782405656) (lf 1318945) (lf 1318945)) (node (lf 119310502125765) (lf 8043744298613848326220) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211051) (lf 1062968266563772504) (lf 7584211051) (lf 7584211051)) (node (lf 3547567) (lf 882803388063301670) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 107759924707366) (lf 286739)) (node (lf 56628540203047) (lf 136349643374616) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206375243915) (lf 131956025983066) (lf 129206375243915) (lf 129206375243915)) (node (lf 13577380161132323242088) (lf 9395552264) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 918820095354028164) (lf 3506553) (lf 97864320352306) (lf 918820095354028164)) (node (lf 1089971177462849682) (lf 12214255660) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 133605092909203) (lf 122608835199046) (lf 133605092909203) (lf 133605092909203)) (node (lf 17181909208) (lf 972885277557686280) (lf 17181909208) (lf 17181909208))) (node (node (lf 99516339658901) (lf 1080971125435793466) (lf 972880880585080892) (lf 99516339658901)) (node (lf 9224227824150619963546) (lf 100067638165556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126021967331803290) (lf 122606955462698) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8658034753) (lf 97865931063346) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478020867438799962132) (lf 9298275985030361579536) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1613893) (lf 113262180548666) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 107764958167108) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326247) (lf 7231925398996240449556) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3178841) (lf 972870983906426922) (lf 4630683653)) (node (lf 102266259726474) (lf 7379508363183486566428) (lf 102266259726474) (lf 102266259726474)) (node (lf 15906480331) (lf 81370235961352) (lf 15906480331) (lf 15906480331)) (node (lf 8255332403) (lf 846758097832804360) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222791) (lf 3539327) (lf 107759119401016) (lf 11745222791)) (node (lf 12685058227) (lf 981894675969933356) (lf 12685058227) (lf 12685058227)) (node (lf 103367511432038939215052822) (lf 129751768203359) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 1062968266563715080) (lf 2072701) (lf 2072701))) (node (node (lf 10268893319) (lf 1080981571400237142) (lf 7969903274725300846660) (lf 10268893319)) (node (lf 35738221912093) (lf 9298059832039456702516) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827031) (lf 122607492628530) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 103363489103932) (lf 3293443) (lf 3293443))) (node (node (lf 846764701413228684) (lf 900803493190008856) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 98530627489893313900199942) (lf 9150503900445091135552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943787) (lf 1062972120894373958) (lf 16040943787) (lf 16040943787)) (node (lf 3522863) (lf 846758100785922068) (lf 3522863) (lf 3522863)))) (node (node (node (lf 108861718642823) (lf 3228003) (lf 93466273841194) (lf 108861718642823)) (node (lf 11142328850567594819598) (lf 9150449837458353291292) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040714443) (lf 122610042732552) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 972870983906312200) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 13087473688) (lf 115456506216504) (lf 1204243)) (node (lf 135252682399894) (lf 1135043453861691436) (lf 135252682399894) (lf 135252682399894)) (node (lf 66526426882121) (lf 945860935041040404) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153060609606910140) (lf 81373256450068) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 31338296188937) (lf 927820693310373904) (lf 108858631225414) (lf 31338296188937)) (node (lf 139100905971869) (lf 7527136373262611120182) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990891) (lf 122610042732600) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 111060070400074) (lf 3440913) (lf 3440913))) (node (node (lf 1564833) (lf 8855247886883911794712) (lf 1564833) (lf 1564833)) (node (lf 57729259987013) (lf 113263120072776) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824868412175078228012) (lf 122609640210514) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3391803) (lf 1062930883168403476) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624254603) (lf 3375473) (lf 7969876243231931924530) (lf 13624254603)) (node (lf 32439150206995) (lf 9298275991627431346204) (lf 32439150206995) (lf 32439150206995)) (node (lf 131955221430472) (lf 14966423590) (lf 131955221430472) (lf 131955221430472)) (node (lf 70926621122665) (lf 115454224302088) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7748434236364146507923) (lf 13087653934) (lf 882808888037507132) (lf 7748434236364146507923)) (node (lf 1531963) (lf 7600977388355065577518) (lf 1531963) (lf 1531963)) (node (lf 136903761928345) (lf 12818251814) (lf 136903761928345) (lf 136903761928345)) (node (lf 2105535) (lf 9396191270) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 9150449830861283524624) (lf 1062968267100749912) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 136351656640566) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 105015977672764) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 129751768268908) (lf 3375389) (lf 3375389))) (node (node (lf 2214797329) (lf 7527136356769936703512) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 131955086458956) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 122610042962008) (lf 7449960527) (lf 7449960527)) (node (lf 3260741) (lf 108856349229094) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 7785381926) (lf 1204357)) (node (lf 1400875) (lf 9298275989428408090648) (lf 1400875) (lf 1400875)) (node (lf 8634058124478226456770) (lf 136355548954736) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657395039200723048) (lf 103363488743432) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140973575) (lf 3391869) (lf 909830483788398648) (lf 1140973575)) (node (lf 33538930286643) (lf 900822184887795756) (lf 33538930286643) (lf 33538930286643)) (node (lf 14161584277) (lf 115458116935762) (lf 14161584277) (lf 14161584277)) (node (lf 8255332411) (lf 107759924707336) (lf 8255332411) (lf 8255332411))) (node (node (lf 12147957909) (lf 963880284506996808) (lf 1062952873400959036) (lf 12147957909)) (node (lf 35738222026797) (lf 7379535397975390371892) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718605853) (lf 972870984376451114) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050817) (lf 111060070252600) (lf 17249050817) (lf 17249050817))) (node (node (lf 10478164998020038606868) (lf 6715317487938654404632) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926681079912863791333380) (lf 119859250413626) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925227) (lf 1062957271447494724) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 891794094777892884) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1220741) (lf 3359067) (lf 7969840210036866383914) (lf 1220741)) (node (lf 1053944579064422538) (lf 7084369465202851627036) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 130305886871693) (lf 105015306240008) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315731) (lf 81370839941128) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 878301992559493136) (lf 108857825738808) (lf 1187857)) (node (lf 103366241173652) (lf 1135017065582231596) (lf 103366241173652) (lf 103366241173652)) (node (lf 135804250415303) (lf 14966423668) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366109) (lf 129749620686856) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 16912449603) (lf 972885277826285636) (lf 14429642899)) (node (lf 68723570810925) (lf 113261777895476) (lf 68723570810925) (lf 68723570810925)) (node (lf 942181) (lf 105015977410616) (lf 942181) (lf 942181)) (node (lf 3416479) (lf 909834886264209476) (lf 3416479) (lf 3416479))) (node (node (lf 270359) (lf 1134990677302935576) (lf 270359) (lf 270359)) (node (lf 113812943986823) (lf 117660629778496) (lf 113812943986823) (lf 113812943986823)) (node (lf 9224444023324234301610) (lf 111057050501194) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277107) (lf 7453367392674450538516) (lf 3277107) (lf 3277107)))) (node (node (node (lf 40133852209157) (lf 3178857) (lf 972875381952938034) (lf 40133852209157)) (node (lf 1581231) (lf 9298059818845317169180) (lf 1581231) (lf 1581231)) (node (lf 16040714383) (lf 6980100104) (lf 16040714383) (lf 16040714383)) (node (lf 7986667575) (lf 97860293378056) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 13087506460) (lf 118755041148984) (lf 5570207763)) (node (lf 35737953558553) (lf 9297969756748374245422) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549304248486510664) (lf 122605479362580) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1056887) (lf 93467883946022) (lf 1056887) (lf 1056887))) (node (node (lf 119307280507029) (lf 7084360451406527102992) (lf 972888577166475338) (lf 119307280507029)) (node (lf 1135011022429913244) (lf 9150449851752004452406) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876069) (lf 14966128696) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 115458116911186) (lf 3178773) (lf 3178773))) (node (node (lf 1564827) (lf 7084369463003828371480) (lf 1564827) (lf 1564827)) (node (lf 57729259986953) (lf 131954818023496) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091597) (lf 122609640308818) (lf 139104396091597) (lf 139104396091597)) (node (lf 3522875) (lf 1062930883705405460) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13624500363) (lf 3482023) (lf 882803391284674610) (lf 13624500363)) (node (lf 92487031319406406334308386) (lf 819754091852234796) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131955221397648) (lf 122607493021746) (lf 131955221397648) (lf 131955221397648)) (node (lf 66528305946681) (lf 129749620293640) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182728842672787832836) (lf 12080144436) (lf 7748524327043827548220) (lf 10182728842672787832836)) (node (lf 94902964506261946789871642) (lf 9150503890549486485550) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398278171) (lf 122608700391462) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056383) (lf 972870987396349994) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 7896125277042280857616) (lf 14698127515) (lf 14698127515)) (node (lf 12953559201) (lf 7379562422871689527354) (lf 12953559201) (lf 12953559201)) (node (lf 6912794663) (lf 122608163815484) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 882786895388786708) (lf 3490077) (lf 3490077))) (node (node (lf 10805813393) (lf 9150449835259330035736) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 9298276018015710412876) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 129757338239068) (lf 16175194347) (lf 16175194347)) (node (lf 3211591) (lf 7785087014) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3227987) (lf 7231925411090868355114) (lf 1597575)) (node (lf 58827831894059) (lf 900805692213264412) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478159274122) (lf 14966423615) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952557) (lf 115458116829192) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301723143) (lf 3506557) (lf 103361072824376) (lf 5301723143)) (node (lf 64325524299827) (lf 1135009369000722476) (lf 64325524299827) (lf 64325524299827)) (node (lf 118761350267028) (lf 122610043158616) (lf 118761350267028) (lf 118761350267028)) (node (lf 16980599003) (lf 108857825738760) (lf 16980599003) (lf 16980599003))) (node (node (lf 12147925125) (lf 13691805772) (lf 1062952873937961020) (lf 12147925125)) (node (lf 33539064504349) (lf 7527136372163099492404) (lf 33539064504349) (lf 33539064504349)) (node (lf 1567320846287716380) (lf 1062942977796333610) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1157563659344281792) (lf 9396092984) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 103914386186381) (lf 85772107743256) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369576645) (lf 9298276008120105762874) (lf 15369576645) (lf 15369576645)) (node (lf 7449960491) (lf 909835982755938374) (lf 7449960491) (lf 7449960491)) (node (lf 3457325) (lf 81370840236052) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006706695) (lf 3539291) (lf 882798992432857130) (lf 1006706695)) (node (lf 164933992292394) (lf 7084387479601361141788) (lf 164933992292394) (lf 164933992292394)) (node (lf 130305886822541) (lf 105015977410568) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727597867123) (lf 3758407688) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 149535729000456) (lf 963877532305375248) (lf 972888576092618808) (lf 149535729000456)) (node (lf 30239992635415) (lf 13825065004) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 1004396185324437524) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419772) (lf 801722106928054292) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7896026202252887867526) (lf 6715299469142098378768) (lf 107759119597636) (lf 7896026202252887867526)) (node (lf 106115557187741) (lf 131953475846196) (lf 106115557187741) (lf 106115557187741)) (node (lf 106994141370981130044981282) (lf 107758515421240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 1062957273595084868) (lf 3383707) (lf 3383707))) (node (node (lf 221199) (lf 9150368770466037219352) (lf 221199) (lf 221199)) (node (lf 118211393151111) (lf 136352327729216) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722712109) (lf 1062960569982378058) (lf 62129722712109) (lf 62129722712109)) (node (lf 3424565) (lf 882786898610257940) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1138699) (lf 3309929) (lf 97864319959090) (lf 1138699)) (node (lf 1581201) (lf 9298086840443081441308) (lf 1581201) (lf 1581201)) (node (lf 13893214353) (lf 129757338238984) (lf 13893214353) (lf 13893214353)) (node (lf 16712130743) (lf 972875381952888840) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 117660831105068) (lf 129749620686904) (lf 10403094675)) (node (lf 66524816023605) (lf 9297978763947629002798) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564384969) (lf 1062954525352886292) (lf 14564384969) (lf 14564384969)) (node (lf 1007727) (lf 107761535320102) (lf 1007727) (lf 1007727))) (node (node (lf 972865490711134356) (lf 7379517363785671557136) (lf 972892975212986450) (lf 972865490711134356)) (node (lf 516151) (lf 9150485880549023481910) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 7785406520) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 118756651892824) (lf 3293461) (lf 3293461))) (node (node (lf 1826967) (lf 100065759117336) (lf 1826967) (lf 1826967)) (node (lf 57730333745161) (lf 9298239987019668127816) (lf 57730333745161) (lf 57730333745161)) (node (lf 1135039063399416012) (lf 118760074444888) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3440961) (lf 972870983906312230) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112710479093899) (lf 3195253) (lf 945853784457363506) (lf 112710479093899)) (node (lf 100617462112403) (lf 918833285130780716) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470512453668972421186) (lf 14966423608) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955258445950943288) (lf 909830483788398600) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182836931263069331460) (lf 963877534855512118) (lf 7969903270327254335548) (lf 10182836931263069331460)) (node (lf 103916399648923) (lf 119858445107246) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626072629275) (lf 122609640030246) (lf 67626072629275) (lf 67626072629275)) (node (lf 1958111) (lf 97865930571826) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 9150512881256066826256) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 9298023806540972556346) (lf 565315) (lf 565315)) (node (lf 66528037642343) (lf 122608163913788) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440927) (lf 1062930883167961108) (lf 3440927) (lf 3440927))) (node (node (lf 12953329809) (lf 9150485864056349065240) (lf 12953329809) (lf 12953329809)) (node (lf 99740291179273090748661770) (lf 131955220676686) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 129757338239080) (lf 16040943791) (lf 16040943791)) (node (lf 3375433) (lf 103360267517990) (lf 3375433) (lf 3375433)))))))
set_option maxRecDepth 524288 in
private def p36970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c00280010ca2462414a8f1f1eda070e15d862b042209e43c488950f65064604c8055038a070c0df81b9005a00ac00380030002089c138857104261e1c3c487230e4e210442b8793103a088c11085350a7a16742cf85a10b46163c2c8870d0c2a21bc438873f0e6e20dc4518771101a1b940c781910856194c19385728e77224c431427184e2089c0c28099013602dc39d476f9d8a0acc781473b805a00ac01486510122021c037873b0b4644ba39dc0070006088c3cb87311016462a1b9c8950f1109c61138185013202dc0df81b90056001c001800104e2084c3c387890e461c9c3e48793044608842ce82f1031e1dc439b87dd005a0bac178809900a602dc01680290f2a083414a837285d715a42b3914284e3001c00180010a72088c3c987270f12084415d827084db10ec1d34227813201540e281c3037e06e4016802b000e000413682eb0ae2084c3c387890e461c9c42088570f26207442682270a6a14f42ce859f0b42168c2c785910e1a185443788710e7e1cdc41b88a30ee22034372818f032210ac329833b0ae74634282851a844f02640e181bf037200ac00480070006089c191818f0ede1dd439f873b0f9a1e7c17c82430d2e156429f42eb84da026400380010ae6084c3c487270f2621340c28099016e00b40158029000e000c1758323044e168c3288091230e021a328d19123110bae0c28099016e070c0df81b9005a00ac0148009000e000c0c7876f0eea1cfc39d87cd0f3e090c2ce822705f21a5c29f855705d608322b9c26d030a026404d80b7000e000c29c856b0aee15cc19182270f2e1cc4405802d005600a4328918b23233c2c1598ed0a31700a40048003231602422b9c5770ad609b40c280b7005a00ac01485730ca1463e44183ff11131cc44054651a312083404880870a8a151c2b4801b0042363c8938fbb20e604848c0828f0cd204cc1674573816e00b4015802905d70bac048843b21de0ad47dd42eb9e163cbc1588ed084e300b4014879484db026402a81c5038606fc0dc802b0012001c000826d05d609c42b882130f0e1e24391872710ae21348c982f105ea08740c7876f0eea1cfc39d88a30f3e090c2ac853f0b1e1644328860b0c1a1b92138c1850132014c05b81bf037200b40158029000e000413882130f0e1e2439187270f92464c178918e84e3061404c8053016e07140e181bf037200b401580290ae615d413882f105ea063c3b7873f11461b943ca86790ee50bae136809900aa014c0df81b900560024003800105d6084c3c387890e461c9c3e48857109a464c178821d031e46443b887750e6e1cec3ee88890f3e0dcc12185590a7e163c2c886510c561c3434051938f661e4c0038005000609ec29e8226a3230bac0008099000e084c3c387230f9209b40c28053016e06fc0dc802d005600a48c7c18f0ee21cdc3ee879506e7070c0dc82bb0ee60b94387837285d702642b88185013602dc0168029000e000417588050e4e1e2410882bb0f2b3c7c048843b215d0bae2bb85710a7200b4014800900060bac3ca918b8842021c1ff918780de44be21d91308ee7001c00082bb05d21dcc10847b591261e1a3cac02d0052002400182eb08420ffc79e842d1ea11dce3c388930f911ce62b4913085d702448c38f3d070e0e9c7a383e91ebd09c629d8539000e0014001827b044e1ed4443879484db02640df81b90056001c0018001066a063c3ba873b0f3e090c2ce826d04221e243938793044e0bd413882eb0002026400382110f121c9c4268295005200248c780010132001c10887870e4620bc19a802b037e06e40c787730e721efc3b7873f1146015402981c5038615cc2ba86e509ba19e433882ac85d7000404c800704221e24393884d0f0e1c8c4318857066a00ac0df81b9031e1dd439d879f048601548c582eb0ab244b62b8859085d7000404c800704221e1c39188630f121c9c402881d109a1e3439887fd23161f2419a802b037e06e40c787750e761e7c12187730e721efc3b887370fba1dbc39f8827052a061402a8053013602dc0e281c303820024896912f0a7e0ec42af82ad05d646341b986d7095d44be05b809b030a0a548968335005606fc0dc818f0ede1cfc41381c50382002400285750aee12bc240512d805a00ac0148009000646240488087084201bc1ff820d07463edc89784952259462e19a802b037e06e40c787750e761e7c121876f0e7e228c14a80b700520024003918b231f14fc2ab820ca31b00240028480a3170a540c281c5038600b401485330ae215cc2ba86e50e0e1c348c585ca84db0cd401581bf0372063c3ba873b0f3e090c2ce87730e721efc3b8873710e21dbc39f88a3052a0264003800300020b0415d826d04d60ab4113855f0f221e4c391872710c621f43c482130ae215cc8c6918f0b96185c3868642a31f07140e186b50d621b928c6c185016e00b4014918b884202448c4c20d230f15a479e475190ee1d422f1c1370276009a2efc5e30a86177a8c2c139026a009a8c1c12f025a009a5abc0990179278e1ad837293af278c5ab82e105aa275a5abc9e316ae0b4c4fb49e385be0b4416e89e2a3030f1c22d83c8a2ff072c0e981aea2fb156c33a8642a2f707340ea81aea2f33cc42148f2c9d3b0f3c1ee83d91d3945de37786e702ea0c321cac37f07293d767b084291eb9) (ReplayFast.packedGroup 6 0x244045806d005215a41068029070e04741d383e5000218842ef834f05c900067bf80011f85070e016802b05da070c138843d1f7909c6016802904e2083414a82b3087a0baa138c02d04e10bb60e18029005a022c036809100560bb46658fbd0ace188410685df0bba0d3c2d2825504ce1c5c0fc837a85db00a4045806d0122069c176442b8f62224c43e42ed805209c4106829505660b94175d147216241d480686750ee50b9631085df0bba169c2d286cd0dde1c5c12a826684e3155c2b39147216219d48068571106e164411fc80d0f0d070e01682eb005a00ac0148fbb03864512110c271044208fc21c802b1da63bb429a8f6e847f09c41c380290ad20e9c1f2802b047e3b1c0008ebc847f00a41388569041a00b408e81171322264c4cd899d06d21814298845907de10ac407873d0f4208fc10b8254800f064404c805500a6026c05b8093000e1cc2136c5310c0a1162111c6d10dce1b4a004c04d004d001e015826d0012001c21d80290ad20e1c1d3808b00da01bc2ac82231ee60f941f58f791ef615bc39f867b05d9088e2ac8571106e00043c3872310ae1644172867b0ede166c11183e51f0d1dbe1f58fc485cb3e0c7cc859b04450026016802b0012000c172876f084210c47db859b07fe20143938789106e3dda3b7c02d005600a4045806d00de3e147db87b704463dda39cc13102b5088e2ac8009000615c441b87870f121c8c39388570f2620142c782230b8e0ffa172c02d00521e3c106829505660ad400480030e7210843ca84210ab2002400182e51ff23fb47f386b90cea10c4315912f20091ce62ac802901161ce43b7478f8ab200b400480030f1e1dbc2108795886244cc2cd83ff100a1c9c3c48837201d1dbe01480910116069c036806f228243cc3db90430ede44ca3c7c029005a1e3c17287950336069c0d0807f0f9614c422d854719ea3fe47f681e5054a460c10589c68f97151c67b8cf51ff23fb40f282a52306082c4e542e58842156400480030ae220dc3c387890e461c9c42b88050b2219d421882e5214d1e3e01485590122022c0d3873980da01bc39c878f0f6e1f2c7fc478fa012109c80247398ab215c441b87870f121c8c39388570f26164433a9093205608e4111426d805600a439c878f070e15a41368739000e1e3e01691448e7300ac0148739070e15a43c7826d84da3df41f280011f811e3e39c80078876001a39ac7350f1d001e014880a8003002400380010aee084c1d887fd8f1a1e4642387fc8e7300b401580291f761ce40e1c20d056642bc014820d052a001c002800120e6070c8054739805600b47dd8791084200240018545086242bc39c859b07fe201439387892016001c000821105720aec839879781c20acc1474791805a00a4048808b034e01b403791310f6e157c89f90ef207e1dbe21387968e63064404c805501361cc43b7903a8e771cec3c851878dca185c4518ee3914a21ba3b7c56900520884106876f08420024001842d1dde3d5441b859b07fe1e2444a88048edf1564210802b0012000c771842d1d923b3c760859b07fe1adc33a90410edd3b8e14a82b3056a14d42ac84210012000c76d8edd1db210b433a86b90c563b8c897c6450b36463a820c893100514d62b888370f0e1c8c42b8534a07701540298271805a09c4110473180a61cc481d802900563b54405c5691016083281dc02d1e811cc602a80530e61268639187f4906f001c000857104251cc62af802904421cc41c38569041a0e9c41b880b823a202a41bc02b001200041f283eb1d8e3b3475e8577076219cc17648218fea20364498856901716e415a81171322266c2e385c91342269438a86d28e6300b4138c2711dbd08861108eea8b3f224c3c842ed8ffa1644398885e8323167c0c881850132015404d80b705da202c3ca4223800e000c2ce822290170614014843b01211fde09981e48f2b00b401580290122021c036806f1eee10840148795041a0ad47ed9005201e3fe421e85a30ab61e5c80647958ace40343db87948f973f6c3cbc009000e000c11c82230f221e5c391873110c6202c2e783ff0d7244ca3cac795201d1ede2ce859b20751ece3e482e88f2b155c210800900063fb4802867507fe402440186b70e461dbe42b887d0b411946396882085db06442cf82ed0ca11cfe00480010ade0ec2176c0290ad2083414a805300563af476d82b3056a3bbc76c8edd0ab618ac33a8649000e001417647378e4e2162328c02d1dbd16862c8853b0c850bb643e887f0e461c9c3d887cb04f60c64176459f832202dc77581850052024421d802d201515ce39687b684eb0f947a342278e4e1fda0c8c09900aa014c04d80b70322061411385710002001c10987890e4e2014016827500520244043806d00de10ec2108009000640ec21e83ff0b36410213ac5710012000400382130f1a1cc43fe83b10f121c9c40287b30f0e1c8c42b87c9005209c42b4820d0ad20e1c01580290012000c13a8ec707ca0e9c210842d08723b2476982e58b360ffa13ac2950ae20acc15a85351e663c8c7878007000a0aec172831904e914d62ad85910cea19cc24c8f1a84e30004003857104261e1c3918857005a00ac0148f130a6a083414a876f04e21dca29ac5570b2209c633a8f40844f00b401482210122021c036843b207d0886016802b0052)) (q (ReplayFast.packedGroup 6 0x46f28d9c083236546862d191a09f0f0e2c7c34fc387163f0a81dc63b207521661c588588ebb0dfc3ae478f86ba1e3a763c38b1d8d1ca61c087288a6b0e1c29a4191806a064202ac36500a909561b4825488b314c422c43a7870e0e9a284c52d0a11107e1c5841e88330e2c20c44178716105a165c36705950b3e1b382ce86230d94188430b86ca0c2a184c365061112461c68490878f0e241e344cb8a5e132a264c52f0991131e29784c685930d9c16442cd86ce0b321e4c38907910f161c483c487830e241e043c387120f0a20dc38b083510761c5841c898714bc26144c58a5e13121bdc36306f5144629685108a1b14b4286450b8a5a142a287c52d0a1d1cc629787308ee70d9c3b94767911a1d9a8fdc1bf031d1df63be81c6a3f300bc1cc47b18f62224c43e86489057212441547c3911a1f0a8fbc4eb02c147d6324839923e71fc444151f181aa47428f7c25123db01c411951eb8ebe220a8f4c5d10baa15528f3c17f05d54796350869b0525478e05780ab004d0e661bf8398a3c31a7c36651df82d2064a8eec17f014607923bcc7e70ef1476e0fd815a8bf31a8418545f78bf217dc2aa51d986ce04c4164488b911a222a8ebce171c46063470651d5884a3d528e9c6e90de21b228e8c37f005e03ec8cd8398a39f2a745278a45062e288a8e6c9f713d20c5c4da51bf87da11341e44a9da37e2a9c18c8a9ca39700c4172430d86ca0c328e4c1c903a6056a8e3c1d103be056a8e2d1c103ea074c0d651c38526009c114817d061d09e61038278a38307d40ad51bf86460cbc5be51bd8d420c323a1c59d040a08e43a151bb8e2e0dea8dcc56f008616448dbc05d236b217c3a3c8470e8d3b8e1b181fd06960dea3d2cee30f4918b604c824e8aeb15d431682c10a7e085439a8854a36707dc8d8c34723590c3e1b2830ea35f0d94350830ea35b05d40d751ab8b6a01dc11a51a98e0e1904360514b8aba1642891c6030bfe15527a7cf4f22720f5c8914f53a3020fb27a7c3dd07a2452a79bc4d517a12c9626984d117b12c26584815102963b02584cf1b02923b324ebc9d716123cec2128f669613275c58484231e7d2c461ee855d07312c2621389d79ea63d3c2148f369383275c4e08b2516120b8c5884b2585ae0b6c59249c193ae27444e082d91389469e01b8120a34b1bc4373868ca34704cc26351a1840a019c112439b8ac20e6a3f8c8470fe1467e0e481d302c51d7e423875ea33b00cc106519b8fe61d863ec8760a33310a471346ad8a92152c35651978e2e1b3a8cac5ed06c2026412651938e121a4c2e185130d86185444b889910e146462f685c50c29463e3858370a31b43243ab518b871214c429783c8a31305440a58f94a25f052c07d50c991261ec20b2c1650b8a171c5f941659572170c565416182c2072c0b2503b81da1242161c35f05853f9e39387ea9f8b00b41cb4fc380de10627c3c17702e610627c2c52f0bc6009c0b881e49f071f6c7bec8a50f491dc644c87709ef707f47bcc13302c53dde771881081231a7434d8554811b023400a80909d8f01bc20d4cf58b62105c3518554933b06fc05d49938d3e1b3a432c5ed0c2d2166037841c906f00c40038026901f04c43fac1fd02c51e3e34c816f05f11e1e1b286a90bee1c0a0d9c63b01da0a3a0d8c1b1039206ca3a1c53f1326173a396c2a101aa03f2394c57700920eca393c8950e8518fe31f90d28e47032c045463f9ce215a485583dd0fea1e3c85f83830aae159c86a8425072e1fb439488650b3618fc39685ca8c7f155c86b8e710fea1e3c85f856721aa15a485583dd070610941cb87e90e46212c3f5872710b23fc41018571106e18fc2c8468f8b8a2aea345c68f0dd21a2a396c99d0ace4354738856921560f743fa878f217e0e0c2ab8425072e1fa4391884b0f0e435c2a2820b0e5a3fc42bf8041042a20dc15c862b101e0a3c82b499d84063fc2396c5571ce21fd43c790bf070615a485583dd0ace435421283970fde1cb444087eb0e4e21642d090d68feb00b43fa478f933a151c2a1878f06fe0e0485590b5085a113420d49cb8e2a1b223c7c78f0feb15a4855478f933a39c42a3854307ba272c3f487230fea33d43c7841e99eb0e3c2518cf5084213cc86890d7133a39c41ee89cb0fde1cb444087ed0e52210c3f587270e861fa4391881b1d8e033c40780e309064322763ce7121ae155c2a38567006e435401386b7007a1484763805d030a05040904ec7852a0acc325862b20ad33d64ce8e7107ba272c3f487230fea151c2a1878f0835272e2ab8398933b01bc78d499b93421fa21c9c37f0725264e4318893109520de1c1859b0a7d203e314862b219203b482b480d8d6e192a405c18501f920161bf839a9007021c0cd81a103c91f2e3f687b7910e21923cac54304651e4e35c864a8f1f110c22690b50ade010c1d847898e5a220432547738cd204f4166476f9006224c3f4475d8ac600bc1cd473f8c721aac148473d81ae03f2398c669027a131a369c3850c52035c24146d190da1d7229ac035074d0bb63b58849111d0bae34f850c85cb01b4043422187160882138c59b084e173a110c5b500ee106a0e1c2af1f2106461c3843b07d60e9a02ac6a9061500a60908021000e031c043400781be03740f24001812602dc04d805300aa02640c88007044200ac0e1843b0052) (q (ReplayFast.packedGroup 6 0x4b82955c1eb0e124aaa950c851254126760f587530eee267297ec105022a009a97dd2a301754be624284c6a5ef010410a52f580b20552979c5b304691b0e34986c2a5974b2c0c952f194d214645f8473f85221cfc31d850ca5df04d416452ed813222bc44a52eb84d61e3a974c0e105154b9e09e84c895f7026c04c8afaa5cb124425052d9a5b21214378850ca5c70e341c5850aa5c308648ca92c905f54b7e10c9194a5bb05d40d648ab83a604bc0969215249622aa96dc65705854b66242850b098e10342f152d7881a05fc28752d582c6058408a9182a5a7007409047658eca063a92dc70903d648e240ad25b10294b463bf8818a59f04ac32b8cf4a25f44bc05e52cd8ef20652965c7770fa94b263e787a6a58f1d9c3bd52c5808215c439752c38062021a960c26905994afe39b884c8f07112c224856f0f06100295ec16d05f14aee2c892b98e6e1faa91fd23f06e94a1e1b29286a56f1d9c3ef8374a56b15ec1e352178d3e485a959c13102bd1df6119822f0b6a1df2958c56704194abe10b830ea55b278c0ca87770fc54aae2e1927aa5531bc4287526d82d249b2953c17102e6009a936c32724d94a960938154a5471d443c048139072204a950c86f0c294a7e92380bca53b05d48d7529b889a0fb294cc6e9059d4a5e0b8810903594a5604c9278a5271ba437886cea5231c2c1989260a45b1c2c18d922ca51f2044224528d8cc21c0a945c3f1251317cc22452878d4a0c3431ac6350e054a162f9824ca50707e48d64889806e08323c1c8890f054a06354830ea4ff121428686f1098d49f619d8f30a4f702642f68b10a43f0ccc90f5279a25e02ea93bc75124eb026405d52738df20952938c2172329465e3509196a4df05a4936c69505f549ae2d582308fef14bc3fb52698e16499e4f186c324cb22043ee52638d3e4872930c1f32459497e0868101004d497610c82faa4b720a425752598f36090a92bc059017949568d5925381660952928c11102c1493e34f924d82ee485a925c085023606aa924c5ed24531c4491452478ece1d3a922c099043202ec8ca8f7d0e95490e0ed815a8a071a641f88502a4830dc491fd18f02a948f68c282cea477028422552398b8a2c4291bc6ab0a2148d632b812b095d48ce04d844b07ae185a918c545051d48be04c922d93c6481c05d522b83660c42914d20d114346e430a477d8302143a3b8c7710ef91de63bc88a0a44f05bc34c82fa8eeb06543ba80baa44b04c41675223880a142a910d20713c5487e38589e2a43b05dc287521b8bd6112290cc16b0a2e1a4c2815217880a143a90ac1f5022206aa909c40900f1460634a88950bda08644378f7d0f9a46041265211880a483e0c086198d56143a309c6190db2184a906c1ed24171c444f152098d861b7c30a52078ea61f8a902c9e30486480e3cf87e0a4031c843ab80faa3ff21d430b51dd8d3e143a8dfc5eb0756112a8dcc7e510f546462e382428ecb1dc43b2518f8ed61f8a8c0c1bf05f522be45780bca25f20443a547758ea21dd27e2c1db02c51cbe3978782933b26740ca4cf5838e2152588c0bb0c2a22be3aa887a915b158c8fa48ab80fe009a454c3b50991229e076863b05211b06360855f0d8500a60188028900700c440148a5871646fa2d0c55b0b4115d6101857491330f5c8dc4897805644ba44ac709232120362af880c912714b48ee488d805a2c42316c3610c59221e1ad918e87370dfc1cd487786fe3f12424c38b19e91cb6017872c908f1c4c36641c3856a070a1bac35b06e909361b0824c844b081411244038706100a1d6c38107590ece1c083b2858b0d7c162421584060852109c203042508461018210849f0d8412743ff87060ffa13dc20704f509de103827686e30d6c1b8436f86b60dba1b6c35b06d920f61c49180872f0dfc1cb47e7805e0e52240c38509010ebe1c083ae87630e041d8447f870a11fa281c5270a05112629584488eff1f9c3bf47e58fce1f923ebc7e70fad1f1e3f387c68f5f1f9c3d747a38fce1e8a3b6c7e70ed91d563f38754838f21240e3477790921dda40bc849102d1f66424883c8ea721243a9476b90921daa008c7d900211d263ec87488f771f643dd472f908e1cba41ac8471069208e423882290eb21dc43a47ab90ee1eaa3cfc8770f3d1efe44687be905322344144801911a2002440c899112d20e644c88388f9f22643e7479b91321e6a428c8a510a11cce4528732904f22944134811914a20423e6c8a50f991f0645287c090db21b4440484590da2112419c86d1065210e4438842900f221c40345f5912a17d2418c8951061212e449884a8e43224c390481b9126206a372c8ab0dc9228e45786e490d7229c3724855915a1b92429c8a90dc9214645186e48beb21ac2fa453f90a214fa427c84f0a7d2136426853e9097212c29f478590aa14fa3c1c8530a7d071e3c181c68f031e040e3477f8f0a071a3bdc77f038d1cce3bd81c680231ccc008472f8e5e0042395c72b00211c9639280108e431c8400851fd889a107a17bc35d05ed0be61ae82f885f70d7417d45058a4e1412280c5270a0112a629484a8895b14a425644ab8a5212aa257c529095d112e295844a87fb0e0c1fe4401870610021fdc38307f5120e1c28482a3cf14b48f345f986ca17e2175c52d05d546ee1b191baa34714bc8d151bd86ca) (ReplayFast.packedGroup 6 0x3206387868111221f941ba40458e1e0dd2008c20300c201140084c6789ea120a573c1f324592b7e39a87f2953b14ec13c487f8e421d5a3c9c6f70dde1b32107c36506ce083c39ec28b051a005c2a2820c8b7b21f4322420f953a4f749ec8c31137e080c14a82af195a083c69e8cc31a9231ec69b837f005e18a406b93850f26343443e88830b3a206c42587f1090215ac2bb875d073212946a1842507960f042268d44841f32b41578295153a4f749ec8c31137e080c1078c871b0e358c9c283850c521e4c688887d0b3a212c2b88d8e841f0a544df820306fe083c6678c67198e18a49c286b9197a192c2ce887d109615c466c420f86fe1bbc2dc86f70d960a541b386fd005e16f46e5862901ae1cf49c286871a3235d411c86b90f2621fc43e8acf041e0b64549473d805e32043c988830ebe1cf40c68ca090ff0d9c1b4836315ce4dfc56f45bd8dde16e437b86cb052a26fc10186fd0ae219d434385bd0c5232546b493850d72344c11c8ace8b7b0dfc324887d110621fc42587f10e6e1d742de858c995b0a549ee93d91b3633946ae8dd51c0231840a491cc953b2a746598cef1c0d2a769ee93d918620d9437786fd06c636549bb8cdf195a374401780d70c52356415393df055e35e43438a9d1bf54f7e1b28367051a15148ce5377a7ba33bc9bb8c7aa7bb0d941b382b325d14dde9ee82af26ed4f760e781d7190206a41b286ef0dfa0d8c65393db8d0e19d48e751cd87ba474254ec675153a19248f580fc9b2b07741b286ef039e1bf41b18c871b2a159c9bd9315055e332c6b18d3d1b1e1a1c620815b0cea05248e653d9a7b2156c2b18d8ea7b3366c2ae8e00a7af005c010808aa7ab006c04553d388420232044c017004202229e8c8050f9617323c9c6290f25083e4df820306ca0d9c1b18a87152a083c10f884aa79f170c58853cd8cea19229e5c0170042032c0444cf3886e33ca9e4c0cb278f0da41b18266a78b016c8da858ea78719ec2c853c1984e00b464353bf969a0b6c5d24dd581ae30c46ea53bd805a0e647f3805aa777035466153b98fd20e629dbc02d0fe61fac3a4873700ba0b6c8a553b58e9201729d9c2db05c62a1a9d8c5490bc14ebe3e1877aa75b15042a485dca757036c39042ed85da054a9d4d3610f4a18b2763c5a91d8d4e9e3159366a74b1bbc37e8686a747010c02e53a18cea2d029cfc043029201729cec59d10954e6e9ca8be8a733004c1d3539794064e3e9c78b62a72b2fc42698a00a727152420d5391905612ba9c7c2d705b62eba9c6c0d50542342668491eb112d34262ad82a11a114e2e32887faa713134c4c048998ab619cc44c53878a5602840e3493f927e0b644a04d098c5631b2682cd051a1237ac33a8dde9a1319ec33b8e009a0b35346aa86731ab933ce2d4885899df0da41b186210196099a675c15100b933a62268220875b15bc1d64cb980ce168c2004c6d8ce61922618c36506ce2d56076863b052527a621f83a693872f0c16d8b54937f31b49c28ce919de270c1b286ef06ce1bf41b18d05137e32e415982b51a121a1c6758cf30cea473c1788b49021e2df416b91cc937f03c46828c6d270a33a467781dd06ca1bbc0e786fd06d2342434386751862056c0a489bf136a08644f4538586ca0da49b85383954e0b5c548538186ca0da4935537f85b20b5c6835373a3d603ea683c0fb23d619224e2c5692339270e6838cb926e633cc9c081dd06ca073c1b18c3102b633bc0a489c513860c5c4d35373a6fe4dcc37b86ef0d914e061548d08a6ff4dec6365377a6f60d940e781d706c64dda9bdc5672339341e1b3836525d233ac01b86f70dde0da41b1820d0a86159c1188d0719d24dec9bec6c906a54dee2dc8d090dee0d943778cf30d960a7c35c82f116354de61ed8398a6ef06ac1a85375945a28ac18d8a34a6e70d941b18352a6e301b4117536f87ae15bc9b6c04307654dae31880db09014da658589c705ae2c729b3c86d0c914d963158648a6c7045c0af53618bda185299fc4d3267d4d7e1ae869510a14d769ae8b1d06362c5a9aec321065a2dda9adc71124c14d665178b2f064e2c5a247c48f099518d631c8634a6af194c267867ca51302849445355826605729a9c1f7035d4d46020802d00ba3f9c1ca400983ca03ac004534f83021aac286534d8e261a229a5c0a3014a009a9a4d20706e94d1e0b4869505f14d161ce84a0a687195c09582c4a6830cec10c926ea67f04a432984aca67b1f0c3e8533b887a177a99cc7cf10d54cde8c2802704fe0b3299ac5eb0c2920de0368836a66339dc0a58fa082cb4cc40b28ac6a6670b6c093865505894cc60b28c190b922fba997d32f21be19dc8ba532f8ce619ec8714f379e6e283c4fe84cf14113cde5928f3718154cb65648ab109aa26ca995c13d09954ca63298680951b049c0948a8c81d703ac07381e4a64f171c2e18acea64b12142615323896a1282990c11d035144de0d791ad02e608d27aecf5d226d4c7e1b2817503c94c760ba830ea63705dc205850ea54b0164952531983f246ea909c0ad24254b6e09592daa62f0c5c10c9226a62b0acc444531385f64c4698689e2a61f0bec986c7cf0fb94c2e0369308a5774aec1cb53098b5608ca983cf8304994a761a3929ca60b05d48de530385a2258a980cf7d0fb60dd297fd2d703021df418752e18d32)))) (q (q (ReplayFast.packedGroup 6 0x32ac70285630dda1bec266942f0d0a0e4c3f7886d1aae19dc23e82a51aee49ba23ec649168218ac1598d32808f18bc02380f108f60e3c25040479c0a18bc3148dab0ac620143f7886d008e20fc3254047a8323374702862f0c5211ec6d58563100a1fbc42287e910360e3c1bf940d0282309437a86ed0a5e14942968531052a0b843208df309ea13dc6de943728123474291818503d2126c26680470902303406786c90ba650840904047840a04a4329847d02a61d8c4138733095e01840238720a833381431786291b56158c40287ef10da190c41fc83f1be549be14a940d02820a6ca0c483f89ea1adc6de8dff27ea10dc655462f9b5638142b188050fde21b43f490c90fe6503461286ed0a5e149437d852d1b9e0e3481d8d330c56004466e80e3092a12446f186851be6151431786430c92145c35b829514d250b46ff462f9be63814315940d09a618bc41dc295111118be297864b1672145c08e8a60802318ac3b0856306fe0a8439680d50c9619240f4816b0c5e09ec13c85170a020c9c093883b107e1f0c3eb877f266600449374dab9c0a158c40287ef10da1fcc3b087e921920dfca068c250a5e14b46d58dcf071a40ec69982070c5637cca07849519ba0a8439680d50c9207a40c48279286714bc292852d0a6230145fe812b267e0274414877aa81f503437686fb0a5a378c3428c110a5e14b42698c049b5737cc702847b281e37fc1c7849b0ac620143f4881b0c52120c06b8cdd0fde21b46d5864b0d7650ca6d5cc590ac620143f4881b0c52120c06b80cf0fde211429694490c8236ac2748c109b570a5466e940d028214bc29685310a3a2f540c283d1024236ac00983c2a893211428d543d8cda13c2a07c6f50dda14b42dc86b70d92304aa06d43d1b7a503c2cd944b1b2610946f9940d1b9e13d4a248e050c52120c006800508021dbc1cd5449884a166c40f8651100e1fbc200800307355036a07943d1b7a512c6c984250a5e14b41c6903b1a66503466e802f01aa0e6c3f9876101f60a84702540d8a5e14b4a24940ca897512c6e78e05281e16e4a1e8dbd0dea1bb42968df30d9213d435b8c12a89750340ef81d1092e124c0ae4d77834e35daa07d40f1be51e263c487eea76315049d8540f995637fca0681df03a25134a258d930aca14d4275815d281a37fca258d930aca32aca26853509d6378ca0784971b9e129c1f28daaa89732ac6ff943d1b7a50341c78423289551366558dff281a108421f944ba896045c9bd544b9b263814297852d19ba1284017875d071a40ec3f98d330ec2035415080faa893038c08b8491288f151444454458a960a3aa21c295288315a401d820ca87f14bc29685310832105c010854f0921372e6e587f2a87b14b42988cab287710c47e154398dea1bb436454378a5a14c4a1ac0770b6a107aa19d3f91aed50c600d8086a85f0f6c62c409f807615a41f283a6813b027404f8720a72b1bb437d8de30d0a4e52a16c1d103b250ae9fe937b035550a617e8352a84f14bc29693faa84b14bc296853107820f0c2a4801b083d508e17e8350a843005420f541f81f647ac325540d8dea1bb437d8d570d0e507c366940d0696077c37d8a0f13e60b6416789dea81b507c7028d57139a0a9ca068cdca83f1bb437d86871c0a507c50889cd0c82283aa0fcdf30a5a507437686fb0d0e38146ab81df0a5e507c50888cf141e144c35d8677140235dc6f1811d069213c49a289f320760b6416689dea83f14b4505541d933e282c28b8a10a83704740d65419a7e234caa07c52f281e2822a0bd19d035550560509284a81f503c8e35413a7f61282a08c4710bae11daa06c6f50dda5032a07c117022237cc37a86ed0a5e14b46028a610a2e3034a06d3fd0d9103de8cd80f6a8171364418c8310fd54c1e05085f3260d1cbe06b86290e5d502629685311f8632aaa03d1ff06e94ce634c933925d55016388836ea3ff47fc3f0540381c61242a00c86d10b94fb62698b38a64332ac9f7855d27da32149908c6b005e0e643f9876127fe32940c680fd054631fa9ffc52f0a5a033c06b80d5193231dc31d8490a7e303848d35321a7fa32ac9f68c850dea1bb40e881d90df64fc40178c6b056631fc1bd8cb70d0e0c3433a9321239d4fc665593ef0aba31fc1cc87eb0e6e4ffc9f853fb871a40ea9f6d3ed27f54ffe33a8cb6a7f74fbc9fd855d072e1fac39b93f1196e19d463f53fd8ace22229fdc02f18d64fe62b393f7856a22229f6c42127ea4fb465253f58a5a14c49f9c5a9082d4fc62ae8c6f0ae216449f7c3dd18554fb62118c92a7d71aac0c0830ea4cf1c2c3499266a7a315849e8462f8c5e1a5413d53e9868a46f29f3c7190d19463606a862b054203ec8c6827aa7cb4ae42c75389a712261a9f1c04904254f8631085de8f73208c3dc53df8ce6135a9ecc69f0a114dfe2d585dca6ef16a420d532b8c86170c2c552ad8ae20104109522d8ade0f5c02183b0a29b0f5c8a651cd8ae24bda700c56f07ae16426eac3730e4937464128dcb8ec203ea6cac07500ee0c3a6c3c669265535262a18541089a0f146a2c01b0835350e26a8a689a271c3c1b88c950d01344690f87330fb533960f692ac999f032c0464cc78576356265ec0db0c62120a659c14b00b932b6006827a99430c6c53d4c958fca22423c2c27b0f761e12643c1f106e9) (q (ReplayFast.packedGroup 6 0x1852685c09b0bd6112a680c06d046933fe37586f30d9133de350827d068a0c340e982c899e307e41bd4ced89d21a2a637d18302b5319e16c82d7141d30ce315827898430f3c8fc418981ae319a0aecac502ba06246b54bd3802a08320aec15d1a0220fc637418982ba34040c4849319ed06265e983cb0a760e042ae8cf107321fbc43687f30ec21fa4864852f0a5a0e3481d8ced040e11ec6a58c210a4a340c68582a10c5606225e9c15d1a0214ec2498cf70aba33c41e7849319ee14bc296838d207633b46a58d0b054218ac8e891f5028250f20aec53b03be074426683d317a62b140788c3302ba052c4fe4bd38a7613341d48bd307d933f60108017010d33ee28b8a6099e300bc5624bd399f633f429d83d3099a1bb437d8d67092e33fc3428cf1094e2f4a6b3cc33099a077c0e88ac502ba052c26686ed0df61a146788a0e99f711f46374cf19a1619cc6804c6d873a022a4e8c02b273d14ee29d855b1a1514ee6198ac50a760524678453b9ace2744680849319fe0e1c685853b18662b14015803b0ad2352c67d8d0307ce35fca12875719fa206c63349d19ace0e1c685853b158a352c619802b01e2077c37681d10df613340a5867302ba1a144e8829518d927464e882a719e135fe6a580fb1aef0a541064d6799ee0dfc619888d0fde21b43f987e907ba2b140158d671a0535c65628d6b81e212826b3cd0b0ec2432467b837f1a9603c4610852f0a4a14b4250838d08f640ec29d8ced040e0a840c4c72d23ea474413c818903160044a194d53868e1b326a5c0d701aa352c67f863b19d9352e297852d019e035c2488cfe8a7714bc29686290c5614ea0afc57119e2057c6854d47803a0a3a0afc15f054e2b1269cc02f07321fa486480d504f24ccc8e84d338e4e1d6265dc7ed19571edc2e5415f82be2b1229dccff207633b20afc1df03a214ec078815f0ae23404678814d0df61bb4346867b141d31b69b98c6c8a7715c46788cab284e30cc562802b19fe035c29d4cab8ae215bc6788d0f197632ac67d453b829215c4299853b01f61d7c44193cd1a1532ae2b885330ad614bc29883c119da30cc1e583e701aa05248e88caa9a1f03c45624ce78f6a1d02671c0410b2208fc1094cd780da08ca660cc7f198133169f689cc99834c846454c7f887a14c43108c1493d3159401a89e898d709740454c15819611d2324c649280216325b5c2050ab24e72562c6f50dda31ac3648cc518d62b145b58ca519621adc65b4b6b83be1bec16786ed03a231fc2a28c15006e0ad45b54c7f8dda074444482b5182b0dec60a8e0b1bf21af46bf4c1598fe1adc35d8cb1182a35ea63fcca51bee1ae46b88c15856a069c1ac4ac5998a31ac02386ed0df61a1c5628df91aa619d46a981df0df60b3c6818b75057634bc5ddc0e1056648c498a4ac58dda1bec01b8687008e077c56282b51112155c2a28569059e2dac6588cb7191631bc615842927de15c4020887718fe19d49db8b7496d71bd40ec81a706b20d5c12f92c305ca008459ec28f06212b1637686fb0d0e011c6608cd7158a2cf45b58c151ad6375c6bb8bba982b13d460a847d1acd30560238c1508fa371260ac67517770a9408e8b4096d7352c23e84f51a8d2cf6603811d288d2b160e886ed06f614b45628c1517762dac69c8329023a2cf25b5c1df0df614b416c82cf16d5335e56581d10dda0dec01b8cd71ab634e411c8cbf1a1d335e66b8bc118360cbc33a8d7e99af077c37d8a5114de0b641678a3c998332dc6608c7e999b0b74664c153231e0dc2662ccd718d6338c67386b70dea1bb43648ce7008e1bb437d8cc50d0e330633a8c1a997f032c1724c6ba4de14b46358cf3199a0e0c21e937b0066335c0238cbb0ace1bb437d8ce70ab633241578cc1198a1a1c103862b0cea32fc1a785df2296178265fc6750ab60e0c65d808f25e201b48be8cbf1a6621f2664d26f19ce31ac21e937b0066335c37a81d103b206b4664808f00da32fc1878dff1be63302937d26f087a4c8421c8c8aa4df1bb49fc86f50d9a4f828a5c6090b2e4afc2c64e05823a02326ffcce7008e1bd437681d103b21bec15781ad19920c3c662837b27b537ce37a86ed06261aec17886cd173916ee13185de8b1716ec2c54de3a572452a6e7c021024136f606d827a9b570f7443b47438d721d0a6c9c3dd276d35de6eb86751a95355e2d582349a67168c4254d1da54602f266ec52f0a624e641e14cbb8ae232ea65ed2d108912fae2ae8bea995715c467b44f7870618bc06d84f689f713ec27c8cf4980f14bc296940297f703841484beb87ba16425e9c52f0a5a14c46038bd317f60e741f88bea98b3340c0208c52984b16ac2ed4b2589d211da317c4f5197911f6296853128750ec602485770761011e23e8d93008e1084a048dbd084637ca23ec531008e10842968cab1f8636f441f8c5908fa37ca023c0471b2632ac3178de3107f10ec29883eb0e57032c238462f9956011c6c9872b087618ba395c6fb0dda133434280471b2650340a09395073a2c92317c52f17d113de328872a88fb50346f1940f029613d466e84971b9d011e6ab8e05008e00bc66e847d1bc612546e78629195600142b1940d02821bb429786fb0a5a14c434384f1079637cc1c987e90fde206c436848309ea36f47e184371bfe1adc32582e10c8511f6023802f19ba) (ReplayFast.packedGroup 6 0x251416b8962aa730efc027542f83d203cca17553783da0cac64a553589a62bf2a99c0e3093554c61708b1caa5f0c84520552d9e860f5c7af552b83960b3a6dec62b1b79265e4cc82d9132d4b2e13592caaa531c1c5e05527879e3e52a92d3210fc50dc63888370aa471c3c1b85521949a2dec1938bc0a5e34bc460d551f982e28342698c08aa3b15e41e4551b8e1e2ef264ac70f19292dce052804e93eb00ac76649e193c20b644fa49c396e6270a756c70f1d59546624484c6aa2f4b4499b5515aa2a0f641ef8e7aaa2b43bc1ed8e86aa27443c87583dd1d0554468fa8f36a8d300841484b23a8d22c8aa87c5790781181e2a08606aa1b006c0099185009d0a7614e905eaa17428c7c982a120a152b64fe82e317b1204e4098a00a7674ecca565509862a0cac1968a46aa0f27cc0f48a4c999304a4664550585c60b7c4e3550385be2d7a303c5430c0d540632a8b68a9ff146428b8beca9fb1584a0154d58a9a5352a7dd14f07a244faa7cc06b00d20792a43c013002a02d2257c6530756521c25745af8b5e08caa7bc07303c953d6057804ea353460c8d48026a9e70abc18854f180260832a77c4eb29b953b608791c4a9d70f7471054e9855e0d62915c01b0789064e349851702d6064a3bed34f0efa48aa442c5af04611cd639a8884a9cf20ac3f154e58b8a171c59a54e380660b92a70c2d3150d537e40b87e2a9bb045c0b054db83da0cac1b851a98206056a3bcc54b0a9e181a0c9c1930ef246a2a6cc1270caa0bb250dc2dd1681237e1c683891b0e237a50cca1b14320c6453c4a1b86560c5450d546f82fa08ca3bdd46f0ef5535e0e982eaa9ab154430354d3873a128aa68c47b267d533e24584050a1153360188120a99716942ed54c982ea0d0c13e830ca98f1bcc37586cca5974ae41938169259553162d285dc8bfb18042fe54c3850a0c32a60c0190046023aa5fc339143933260f88cc8a96f1384a5b54bd8de61be4a5dc4870c793326079832b199152e614082caa96f121c26384c302760f12a5acaa105ae2a229d9c38d0712130a9c1d3b3270552ce1c6863b0aa952c6274868c91cb23942aa54af9592133c56054ad8bc61322a55c4df090e130aa54ce9922920f74890528b816a0792409cbc709aa2fc2281c50310264a2a40ac0a102560eac32b8814a94f529c17182df134d529e4d682e114f5529624984caa9470ccc51054a189be127a176c2ed0d01527e17e8230a673149c99c549d8042007405a549b84fa1dcaa4ccac905b62a3a99cc35f267150062c49400a92f03cc0a9544da89a4f8a40ac815089552565eb84d5182d2dce17182d716e54fbe38693eea92709f49f4949183a60b32a47c12705851c963938724a91b03cc3b2548b8ca612baa44c12702a51d960f4876502a50b163e182c4a90f07042254f4f869e1b32747cf4f1d1d065e0798196a90b001c09f54838b122c0aa40c65505b61a0aa3fd2c702a551f616e82d714ed51ee7908f13084a3c5aa3cc6bd0d724372637c54718dd51de212839aa8eb04f416754739ed6389c1eb8f48a2a33adc8a183d122a14f8e2bb93e2a8a7514c564545981d25162966c1ed0666221a41cc8390fb91b0e0b592cd0d850666a2e850e832f065c0da8198a8e312149a7546f8f860b0a4fdc9fb17420b8c5e5546d8d0e13c2a35c95d05aa255a920c70f248151a64fa82e11785519e8198e4707ba40aaa32d0df1cee0f74858524183e24902a28c06b28a1518e2e285c7179951860c08310a8bf0104a0153298ae24ab411fc23f0b1d3ab60f88c9586e232543414e9d8c824ca2747cead1d3a3a3a752cea51d720f3c74b545d830205dc1ab545b809a12e41e3545985fe0a42a2bc4850935515632a812719e950c60099430a87750ec54882d1154d514e2698ac0a8a3067c043544f884a21daa07c031281d51363c687910e514d0e3e19342a8972ad41718aa0a8930b644d454478dd61be434354018e1a5002a1ec303046950ee16a82df150d29fe54285c314fd50de1d584aea8673db476882a11e1550be0a981bd031d5096070828ea843001c090512987ae0f748945419a36a016a8b7c67522dd503e0d381210042021aa06c0eb0921502632a8682a80700b402d8fe79fce21daa00c65527df183c34193ed911621ca9f2c8750c1d4f6e9ed832d062a2a7a9edca9506422aa2793cf27084a3c929e6c06d011521fe55e8a9906362a8a07ec87f01f94ede187931d02fa023a9d4c02d07ba0104956939f99ce016a9cec62b11594e6631580d504f54e569f28396a70f035461944f7840e13da9b9c55b27994d8e2f693a8a54b07bc95252ff8d564bfa455c1cb115546061929180a45f07cc9174c218aba30829a3c4ed26c54c861b09386a63307f40ad528b81424a2a281c16f0a054b9e0f99274a5a304e416752bf865e4832247c661091d4ae61939346a5470d2498c521f83da487a446c37f11193b8e38b8ee2a4df0d4c919c35902ea0c426d5c55d1b5548c62b19378a3eb19a497342c38caa0b0a8afd15722ca13d48af517d82ee14328a5c04d078544060e981cb0355439e02581e4a07718d41484dff83e2054a6f9c42309ea18bc2908843103d375e0f88a0e9b8b3714214842522013716876842721cd35fe5818099130d359e2f5809b0fc61f843a9881710ea48cc05e45fd8bfa15526a5c5c50e12))) (q (ReplayFast.packedGroup 6 0x580e157820cac0300cc04355ff8b4e16a428455ebabd657baafed26317d9100e295852700ce168c20155fb8a56149c2948c05076a2ff2afcc263011957de1539372abeb483c68055e3abce578caf646858e32197434253df8a524f7aaf9c4372be301bc04555ef8c52149c294847eabdb149c35b851aabd7206c41755e990661feaaf3c52b0a4e166c1fd43ad8a5614a41d655e590661362af1d0411081578602183aeabbf159421c83a69b2718c413c477b8b361002069c57100821fa46c987b525ed034606980d101aa1deaaeec3670cbe1c0aaedc34f044540e681c903f07ae39227a2cf651e8a0f5c71155d9871a12248f152f3860a4bcaaebc6370c661c0aaeac1eb06760652a67c6a3299d574e31580db18661ee424055d18d420c42ae7c1f32b9b0cc44f155cb83d62c42ae4c1090236478aae3c1070232478aae2c1f3062e278a6a7c4ed269935366a78d4d03c9570e3708682ab83196c32c8554ab7f0dd40e087df0ece4bd2adec71b2b6547a638c91e90cb21a1a9a4c1f326914fb69f69544ab77194c2698682ab731974adbc4e10d094d269a480bcab6b197c912548b8252134ca4555b3869233c297ac1ef25e9463e8c79552ab63104c22c55af8e261b22ad6c6e10c2d56ae0fb81aaab53046404281b0ab4f0f04a8795a58af61c0aacfd35d2b3d25064a090bc895f133c257525f821a04041b491e303ca05cc92f55a3835e05cc20f404b80960f0aad0c5ed2a894d5e0f989e2994316242f68ca126ad567e5d38315171156762f6824f0f4a55163869544ab370864aa444af8bd61c342c4861710e621e441484aeaae74d2405d50e98b1255ca740d0e922120f7474044af902e12baaccc70f24c1565e2c48682ab2b565458e8331165d56561948337174d488691080beab27237401341b58d2a06d2ac8c5410a92176aab9d5730c2d32869f6861694f329e46508a848d8707ac19d86c2ab1f16c420b558d8b4e176a989c34b044506d618b82190e2217b40da824d037206fc98941b58f4e3df43e787db05f606d49055549a82a4a24450c8170f5905760ae804681ff1c44450836e81f303fc00280f8aa435524a90558b9782145c5dc5589981e306428b8a66aae74fb433e537980564de2aa3c61b2ae5546e3509546a9731c34a8d53f185664fc2a55c6632971523e16d948e8cc31984a55523b8be648ea918c02d246151d63349474891f04dc247531b8d4e4c6a982c347260913ee29384fa80130e240044cbd8a5632f23c2c2070f094b6697192d89ea755347a95587822e128aa29d453136556162e587cb0725560e25f849aab032fe450284d3180155fe0aa918f06d955de42187ec811f01bc21b808e96d3049c0948b68aa0354045df5567aaee554a2fcc27d0bf1555e2cd859d20595456aab9566aa275454a89557daaee482aabdce1507ba3c4a303c607298955e670d83cf1c49454e1ee83d122a555ce21c9572aaef46e4aa851e7a3ce4ddaabac1ff069646eaab9c56529894e76016939caae30d2c366556f8c52192a4eec2d913b955b62ac8561227155a68c18162915b00bc4565567aad22932aa5d56714922a841918b76aa0f552ca83556b85c628029c1d383135947fe38891ff241955a65bd83231549559eab3832f06322a5aab3ca1f062e29024aec1ed12b9558608b91c8aabb08240134b5185b62d42a24d383289226d2aa3c345061d5296a5284f0a9b30b6ca6c4997932e551aaaac7d30f5650524cbc2e3132d55162c4861698cf319caa282e313bd20b64168cfea897512c4d755538e220dd2a80cbb709a627caa6ac6532a01276e16c82e313b5500602b81549d5b2db416b8a0c905b169437986eb04be09641318ead019a0314065956108be11a421794d5288e20b4aae820904625552416c5a50b72179437c8bbf2802557410482312aa620b2ab2c3d11e8d5006ab189f2905b27cc5a982db28011e8e3d1882ca8032ef45a994011745558e26a8ba29d5b3ab41a794c69d5b098c12c85a50b721bcc37586f9019a0314065956108be11a421794d5288e557411882092aa63ab4aaad54102b60ad43664eadaa963ab4aaa5553859e545c0e980789d5b554c756556184c61694aafc20b0bb93ab62f295550e1e0dd43ef87e30fc21d9c40b88750c2a2f5c5b68a67158e28345808bff0caa049c197949524763ab41eb8154aaaf555c52183171441557637986eb068a1b32aadc14b1f2555668dc920aaaaf0cbc18c8a9aaaab2b24534832f1606305c9248a68aaa70b8c16c89dea8df17e4a3791bcaaa31c4430a554f97160864579554d87120e1c1f6554b83e207b44cf5549aa920c6c1998a42aa932e7418c8a6a893f03b424f45018d2605ac28b8500aa8f28ec16b89a2aa8b319c5b75543942e0b5c5ba554183a6076c03c9182837b0b0c0de82f8a54b1354952553f80920852a9ec11d036133262698cc8aa7714a43298cf49153137c4545531863e0c845285529a12642842129096a8d71c3ca9453038136026457c41938672064a965c339173925be0f480f32595255e0d28200928b54c44f649419cf20f44859493d927a25144b782e11281251616e82df128924f65a0895705c624f24aac95528d625ba4aad30305be0b644aa5303a6062d02a48c10f2381258e13e94910619257632a82d9192924fe4b1893f05c60b6c4ae496392de) (q (ReplayFast.packedGroup 6 0x197c165565182ea0c22b27c78b0ae6349a7a6cf611e7210947a6554d870e0e24747954cac9b1d4c973530f84fa0b2c16486f1261d592e0698daaac930e1c1c58440aa9b553448d56478a8e0064106544f8ac2513a7f3cfe700b9591606589d6ac8713d465c553f8aee54fab20c25f122558fe011855104664a72b03c38b071a581ab15d62b127158f61c5838d120e48dc48c4dc9926624e449887091b9158ee1c4838d024e04a4b1cc9012c6f361c49648bf916e361c45f563583920deab19c9350e1a24cab18c387071a126ab17c1f9069a46eab16c257122558ae46b85171261131609984c4ac53069c250562789d25532b12c38b071a4f62b11c60507120e2c0598458ac43074c0e581acac3f43641ee8e72ac3b05dc971512587ae4492136c0b304d9586e0b88107035958660fc83490359585e0fa931eac1f2cac26a89ccab5b12c4250559795922b2caa8ca9b037a2a3a8d1c4e3234554c6250951da7f60adaa8cc7130d0d542603a841e9a9310b46a454f78b4a169c381528ba9f24a2aa76c6e70c794f7632e9518a2df45bc8b54d638e36358a763c4371d8d09ee3dc827aa78700bc1cb53af8c5609ea656c55d0ae24e52112c2f1195a08929c9c8a70ee54dd62fd951c84f318ac14d82789bc70f746f18daaa67b07f439c52db864209ac975933d25b54cae2b893c299d701046755221889a452a8d0c47104c611ba067c0cf094a12422c5d22d0ffa4ab203bc0770b6a08ca1d9d5e50ff5003e253856f070219cc31491a1001e002c1d987fb1342089c4368857109a162c3214d499a9211341d38013002a4e4c1e251a18c5215bc2af84a70ce6120440e881b0e6e21f49954deb87d626e26f2c1ed2aa61f8c3a981f3013602ea6efc1f3065e48826ecd207017135b632984cf2b2d34ae09393af291d34560f5927a8e770b5cab345cf8472173c39d91a099a31c6cb074c9b8e2e0d343674c4da6ea5424a988a3e969331345a4944104dd31366268d2b19364f746684c9b989a34ac61880f1093931364df81cf03ae07740f08d4d05761bf437786891bd631346b686f706ca0d9c1b18dd90d9a1aec5ba8b5916960b8c18c89e529da28f2626c295137e07740f081cf03ae0ad46f58cd11a9a18ac06a82bb1866432443e95f71bbd2d266268de5270234541c789bf03ba0d940f086ef039e075c1b386fd041e34ac64d8d6d05e2353434482bb1a0a2d2264dc38f189a379464d937b29870ad42514c4d9bd6313468a93851935313662684291bb13136a618d2b0c561584a7b8805005a3132a7bc59d0ac20dfc4df82030fd2212c2b88ddea9870e3c107528d8a5e4a32a42c63505254f3e38493ce85ef05a417b4d078c52035c683544982f6123428553bd89820f229c1c5c72aa14df64e18a12817302e40dc80bea6b71c343ef87e1111621d4ad68682a64f0d7c093877ea61f074c18652b78e1605ac28b8ce4a403026c9ad512f83e6026c8978d0a9bef0c649068169261d37561f484589b9317143614db98d4a530a6d3c5c90485366e0208d938aba0f749de41bd864206f26c7c71b19e13636117807129ed358e32f868c9a7b07ac9224a039a7a286c5014d3d85be0b8c4e44d2f83e24ada693c0db1b25340e7b586751edd332e33a8f4a994b52140f24c5385e21e1254ccc53157a0c6c54c4c5386620c5c5c64c4198a64e0a570c5610aba158c8ba4adb8aba158c8b64acda64e2b342e48c1c95b3197c1664a7184fe0b224ddd2a7035126e601d8569074d084e6ea821284df26fc1078d271b1e310469e857100820aec10a878b0ae609bc4dc82770c56366a4dccd3d041e349c14d8d9a84df26fc6c78571041e349c69e82bb1882010410a878b0ae609bc6cd829b186509be4df8d8f0ae2083c6938d3d0576310402082150f6a215c3c5886d13721bbc1b386fd04de09cc6cd86870cea156c5488645230216324dcc9bf0dee0d94377836706d20d8c69e89bb041e349c15d8adb14e20c5c6b189b927f20ad49be49b9988234f40ee81cf06ce0da4665815b029226e255dc2030082052490049bb9a7a26fc0ee8365039e0d9c1b4836315b22b8415d82d71a4e26ec9ee815a95172a2c55182d9157531662b8858e98a70daca244c2383e207cc4a148158be620523dec39323e64dca13cc5710576164442b87b521920854005827888fb369c6c6847d1b92314a23ecda71b1a2b1401780470aba0e6423e87e91a0610846d38d8d0a5a14c43de805f083236e42128d2e88fb11f462947bd9b4e3634562802f0f7a0dfc1018c590e4111f66118db908fa3292611cdf71b4e3634023855d158a00bc1cb87e90f6a1ef40af837f184614940ae820326a2084c39094030286051c04c806525f537e607d8d3300b9369e6d3843b194937761ce8f369b4f15a401d83a7158a314c1f58ddd029600ac02383e51b4e22646fc4df78082340a6e4c3dd008d34be6528c7f1bed1ef606b80d51a5e509c6e442ab8c52120a0dec2d504d61a5432081bd0f7a0aaa0dec7c10f9a06f2308c6bf0dbe1842b0ac09925f558361b486030e0505fe0bf960cac271a8c2aa84110a1d58460c086ab0619583e0fe837a9d5b3ab45de560d82f6009a992c4850cc24c9426286f10cca074c2f18555082a1442b05c40b0a1158267be9270ac0f1a7c2885237830248dab02c34b06f51a8e35186a70aa9) (ReplayFast.packedGroup 6 0x588c0ca825b1262074c05f8389071622f41d58e9925c63a6c46040bf825214a4b1681f106b6588cb3888dd1022209c05f87510fc25304399816f11c2278c90586d7286e24a2470c31b062e238449591bf12752386b0388e0817f58b40f880be91bb58b40f8874b017d236eb1681f106b6588c1c4838d120e23f445d89151b0e14ac04d891711a204a468e47b185361ec246cc3dd208923460b7816911a108de0ca82370cbe1a1c45ac71b0e32099a11bc02303fe154411b8553004a0e1c1c482931232244c46d88d9117222ec45a88b3043223a446e82bb1fb60f447ee48dd870e0e2481083d1203d23660ff89191226236c1698195004a154c14980190046236447388eb2b7a016447d48d983fe246448988db05a6065401285530526008c2a882370032236402c890711ea56f404388dd04323bc415d8ed691b3065438d80230aa208dc47489032b6623cc10c88d89207008c00c88fb810e383c15d8e1291d3391415d8e3c91b7008c2a88237003223ec13288e91206021c46d82191c21240e2a385512c5e241413088db0bb6240c10c85c51ca5246616b890083ff07fc16b89191201321e13189029233065448c9646926b0d6c0b58d10923309f4b2941ff922623c40ca871b11f224641c6838b246e58ac46b837b03fe154c2a385510a9a23141308dc911c924c632f82ce9233244c19e96468ee302643b895d491f30cfc67848f1832a244c38d962d00461544350834106f60724119830e91db00b47f348b78de21b32458c16b0a2a21961978ce490433dbc8ea8f40898b1314b2d88ec8f8f371488290f10846445a392c72500b91f0609382db258e4a923b5c1f12aa51a0e8988427227d13162f585f311e111ae4108e00862b3a4474f83cf1d6506560ca893484cb23f402c88b6832b11ac0ca967107120e3496e892d1b0e131448088cf05b61f0413296331266597c18a88d70f8e1dac44786830b1221923e3c4c5119e07a41c4838d1b0e24040939671070e35ac0a943159202589449885272cca4b742a98025259a23e41479305121a1a6413588a30f8e523a132c26503e258e2132c465124e0b6c09396251262149cb32826504ba23bc050873302d605bc46b963f121909963ed88b1121a246446b92cd04ca23e448983151999246613289130632548a458c5530a8e15442a688b111ae0994b2c891291630d1cb3c47c1898a233c1c4838d1b0e240416d81272c4a24c4b3888c503de1f043b192a510cb246c26f954c8f832314a6085272cca1f043998c87058605bc1349305121911ae2a985470aa2153447288b12cfe22c448d886508d62314a60963711f254ec3299671070e0e2438781f305be0ca49a48c9507ae0f748524865916259c4432967d123521960ca88b11266597cb19846b2cca589449886530a5259c41c3838b071a0f2c2c484772c4658dc8af88ef11f221948c388730d32222c250890d1ada056416f9681122517860fe968088d722c4b3f891b032a58944588919070e0e34b20846b2cee23e2235c2df0ca659c446b89312a6e16244998465124e0eac23585e107e2247a48cc91911615a061a091baacff59c4b3ec4eb2a9959de08b84a081530e241c580a89163233c0ca9625116224c2643c8d72cca23140b594c10e6522c6b239677032a59fc3b387df116259f4b20870f190d22c645896810e1e0b8c1ba5681825214a4b41567f832a591c09496770a525a04b3f9683ac5a244c1a588b10aa6151c01185510a9a235cb3288c511de05aca6087810f5646ec130823311ca0724499951b232a0864486567face20e1c1c682e32cfd5a06b3881952c8e04a41c3838d2cfa5904b3fcd6b1bfd59f61719575122559deb3b92cd11f159ee4838059117159e638a86a10d9933360f8870f2ce20e1c1c68d6b199932863868ca0acef0a54b234197866a065a458c1e903de22c2a93d5271f2d597698e86e719e15876b1585530a8e15442a688e5118a372446b4919822259da0cac1952c8d234648c961d11a158e61328912898b138c2624195832a58de08b9676aa77098448954a98e3a56ca96ec389071a194c32a9638832b065446b92cd823a59da8adc42322b549061a192dc9d370e241c68e9f09ea3a6a2f0c38707120e2ca544195927217844678935123e4904462819511de117c49380a10be654ea0cad241118a1c1c0f4838907160e34b11962d124e0ccc966852b0fc61f6c3bb825d1266597ca9d81bf032a24c491b8509121a4b8c378935f03a6132c329892c832b145c0ca5241ac7659c4a60953b2cbe24cc22e89270be623bcb16833305c6490402c846712354b3617192ccaa771c1c0f4963b2cca0e241c5838d2c6e24c4971850902ce074c3788691099654ec49656378e0e07a4b1d966507120e34293869302d6071ca2a88551202194cb1b54c181360264b2e45e1830a10842a38551070e0e2c2f094c113ad59de1c3838d0941477e19391de917f0e241c688beaceb0724187567386120c2c0e486e706f559c62669630a5b70b4c96d566f8842022ab36c70b12714ade19992b6acd711bc23c80a981521162b34c8310729599e3859348accb0d6c1b0962d11dd598e1d5923aacc31c4430b565f8bd617b4b2ec9272c4623bab2dc5ed12515966a91832f11c913161c4838d0989595e98692b8acab076438147b18ac618ac3d88d26aca7))))) (q (q (q (ReplayFast.packedGroup 6 0x258c16686e70bdd37162e985d9125535b60d282e49ad70e745ed459f805e108c1ca42258c56157c35c859d0c9621f42cf90c90449359e05680b1121911ae235936e9a0f0a9c0a48d069a93158c21486b70f120e6a2d0c67307b20e4c3f787eb10da1cdc2d04d3f83021aac9f5830d00ee06cc91b4b3b9662144c59d4d3b9466145c59d4d1d88ba099a36cc21901321eb43f1824d0db25712688c24d0dbe4972679c2192aaa4d02672c04d21cd1b0e28b86c2999b1c2432082df0d7e4994a024cc9a206109c88a4cc58e2e55c265ec1f7010624bc0d548bfa99209f448188be997733cc20e85b10d9d32ce0fa91c90351325638b834d23c1321e058802682ab07040aa4c6b890a535c97c446580da4c2c635937e886b01bc01a8435011615942d484650bb9120e06b848294e32ecc5728b53102a2eda457c4e31ef116560f780590b2722bcaa245338b2a14cc2c94a5b856a51024ddc02b196515e62bc95a4932f1ff49f140198032584a351c0190d4524ee00c932482ff00640bf4939803226ea499c0192b9124be00c92a6925b00648f4492b80325702494c0192b8d249e00c925e9243006491e491f803255a248ec0192a81246e00c955c92330064a8649178032545a48ac019235117f600c85fc922700649a5490f80324cda486c01925f920de00c88369217006489148ab803222aa484c01925a917de00c85f6920f00648e1490580323e12048c0190121240e00c9184920300648c145e38032178a013c019004d155600c85548c1f183c370867c91ff33145a048fd88d217723c2c0d50c561e1247dc1f12afd23d632e84e527cd23ce0eb965491e307cc1ba48ef8bda5982475c70d1ad923a634f86c8918f1c3c46348c58cb22312473c4e127b923962bd93bc91c31c6cb0248df826a29c22fcc3450bf1236e1f28d4891af00648f140118a4e0042467c35f28a923261b58996918f0b8c66448c58a9652da45fc6f1059922f62b085ca917705bc97048b38bae088a17cc5c71621087e17c821f05f51f4e3f1881725111e4616582c90dd217be0e5837a8aeb205c91d421f843e15d22b9c1fd2375154e21e953c8aa30e74220454d87d61102160c2f5057e0b0467a4547aba20d4229cc70b2b9d144608e81aa89fb07ccaa944c583b60952225c11d29a50fce0658086871b1c242e286be871717fc12a438982ea0d4c0d843878de21ba419e9635061909de1d58811104e112c370943682db0cfc9f5414f82de1a6417d82410f3e1f4a0a2c62b07a215dc2b1802d06fe0104101829b057654fc3c6878b06e61e443a387f10ae621341d893a300b60e5c61982770bde0fcc04d814f028a05b465e437d861a0c242d98cd6846f14e465d41ff97b6294c28b8bd481ef00bc07b41958cb615f207bc0f7073102fe1968a5a815307b40f5896a804b1c44a034023804639ec1eb90ee80470f441e78e86803300642a985470aa21534472401f83e2463c6ff40198046006400f860903fd008e00c8237004a08dc2888019003e1c441b58609017e23140f995531ace22cc49340198032007c30480bf0a8e15441c3838b019611a42ee8022803309640ca825f122659c42a38019041a0e24a8c837d105a197405488bf12350e261c485470aa2007c30485db017e0e1c1c580cb00450e2600f8609017e117c26289390b8a0cc407f437d832a099632f9518848f158c1cc4049843209ac80d4025ac76246c05f9671118a530402c81ef253e4bd200fc01f046e246a00fc01f118e233a011d47b123d007e00f825b1265007e0118551046602fc1c38389214a42bc81588db009203c446b80bf070e22f400f8fed071242942b7838d21520e2c8538d3f1a7608dc0ca866d2ce20094011801911fa164c4758857048e2684394826104c604acac989131176086413281f32c7a232427e947e8093065405f838720560e2c8538067071242947f68049040642bc2b7838d215219b41be8f9501ae237c2c988570e4200ac73448df870e02fc1c488dda14a235c85748db817e0e1c1c490a5215e08dc48e88d787ae39a2467c0bf070e0e244688e68917b22f4132893304c623140ca865f11ae02fc0ca88cf2982246ca8c80592cda4d2246bc0bf00460e1c00c838b08ce022c48f862128f5234673583cf1ce9231e05f838911830f441ee90b8917b244c0ca865f032a1c6c34340bface2553405f88bd119d22fe49688ef1202205449348bd89da065245cc45908ed22ceb11826683ff0654489871b2c5a0e2c1c681ff246e23c447c961c8a232324132c19509da58c205fc2650a2202fc11b81950cbe18242a385512a321a1c37580a90bb611bc06596488a230654288865f12661b5e38c86868a2302fc288891305ae321a288c25f017d099605f890105ae590205fc0bf046f589c0ca41ff8aa6151c2a8854d121a231447788e5126634f48c088d72c5e24e205fc1ff032a008c2a8838b071a08dcb1682d7017e0514132825b1262594c0e981db04d208d412a86f30a2259ecb1681f10dae231c38888b3062e2304988878e8daf58b40f8835b2c46009400f80230032016448a891d11a214ac04d8711038e1f8cae29592817f58b40f88389071a236c05f88bf0dae361c48046d7ac5a588c48588ff1242096c49787111ace571446f40bf91b658b4b1180bf1172242412d83ab225e243a05fc8db1202) (ReplayFast.packedGroup 6 0x15741bf83f50282057c297852d03b213c41e5858f0c12280c6b094271a46081c39682a10c560614406884b0c96356c2cb86af1a76082c2ed41d98cda07446a0804702be2fac61e41d187ea050400786ed0a5e1bec1ce946d07ea05040f181df0dda14bc0e881d90df61a3479b8d4c87eb0fd400781df0dda14bc0e886fb175e343c622815b073a51b4376852f0df61a3479b8c4e975f2ebc687838f0dda14bc37d86870946471c2784baf9a1e05741e580470aba0fd40079345284e1112532c2a123e111160238c3d18ca30e433a827887eb2b1437686fb07ea1a1c5d743f581e22994a138047001e0f2c1ce83f51a82348c2ae80d523a20a846b043f5801e0e741e580f114ca509c015804708420fd43a287490da21fcc22280d5053203ea1fac02b00ba27441fa4baf81e22994a1381d103be056c015804703c614bc0ec84f11e6e34b46a680d5053203ec3af88831bde18ac9b94a6583a2077c0ad8a03801e1bb429786fb0d0e12749a284f087571d743f490c901aa18ac9c385630eba0eac3f782db26cd221e15d8d268fcf00bc6e587e68ecb0544a0e4729894e14c49c5936a8deb0b4c5a9425d83c6077c0e881d904b914ee27a8a648a63129c39445258ef600341554505851e005c10644478aba00bc4024445987236ac69443ab8eba00bc6e5425d9a9a313c0a48cd28317026c2f59238801f003c37a81df03a2076437d852d03162ae45f68baf16620eac23d94270eca0c4c22293e90a76331462f8b8b14b22eac12e8887059a2fc45b0934705ae280212ec6ed0df609743438bf084bb07b42968bed0d320d742988be30a5e2fa429286530e1e548c3f187db0fb21f344288505262e111c579926104b911160078baf16621d9418983ab284e11ec2968bed0316312c5f9811d06920d0c5d58b8b02de11148e38a00910f077c37d82d9180d11161ad852d17da1a4c2988be30a5e2fa40ef85250df604a450181f1088a221c16b8c07859a2d82222c7df0fc620a43ec81c709561114282476583a207643b2941b18951d9637a86ed0d990eae37a86ed180e1b34603800f175e2cc42968bed0a5e2fa40c581df0df60c4c62f834f069629645d583ab01e2045c1588a01059a04a45018765107f0b5c5b043ab980e1bb437a86c903161754250883f182a003c2988be30a5e2fa45e38cdd0756323a60ac49d07d61282603c00f175e2cc40e881d9189604740d5883f893a20fc2504baf852a2ebca208d70975f2ebc37686f50d92312c14a81d103b230540d588890a8a301a60ac52f0a5a46742a28c2b09212ebe14a8baf285a312a5d7c00f03162ebc60f86fb05be1b5c5f84baf801e14bc5f48c1502562d845d78a010df6489260ac00f0a5a2fb437a86ed0d9a317c189818b18ee29641308bab03da305263bc00f0a5a2fb437a86ed0d9a317c189818b069a2eac60a81f304c625e262fc16b02de29641a38b8a983f09845d54c1586b614c45f1852506da1f8c99081c7182a2bca5d7c6f50dda1b341898295001e062c5018baf285a296260ac09b04bb09744bc4baf8a5e003c5f481290a5a2fb40b58c5f2919280e0a0852f0df613349f3939a8faf280c5d789ef05c22c7a395c11d2c3114ee37a86ed1e9d0fd6020853a8317003c0c5872b030a0fd46258c77022e30540c280f10a5e1bec5f48ab917de0cd42f58c7f1a9e2fc4329870d0fae097c04647d78a5a2fb40ef85250df6321460f834117161a6499c88a316c21f5c960878e98ff14b45f6816b17de2ae45d592bf03da31fa63bc72b031603c4007852d15722fb45f78a0102d607a463b8bab257e0cbc63fc7e30eee063a63bc00f0e56061455c8c4b031603c437a8cc5182a280462f83350a5e1bec63f852f17d204a42968bed02d61d9262fc1df0df60b4c1678b608e57062c007872b18be322c2ef8ab9175605945f9833118ed322e0c586f50dda1b249fc86cc98ff13349a6939a98bf003c55c818b18be177c0b28bf3023a2cc419b8c779af6069c6584c5f8dea07440ec8c9b069a31fc0d7472b801e29620c5c1d903a21cac0d58c4b158a0fd4007852d0a622fb45f78a590bd606340c58c8518be16e49f98c93196e13d464c942718ee0a84598834b2afa2eaa62fc1d903a21cac0d594391897003c2968bf317da145c52c4b3b96762cd2615c0cb27ad30560078b308e5714c460a446d8a9e15142ee43f5801e14c45f1400f8e563304395846d001e14c423783e518fe323a007c72b001e31fc615400f8e56003c625804708da0574562802b04060f5c02183830a6211d405b805b0e82268491683f50e4231fc9ff472b8e56003e296853127ea003c20b4c4b8e5631fc649472b88da14c460a8c8a88db14b4298860908da105c39580470c42322c6e080cb193e1564238883f07960f946da8da11896010c023815f0b1e217c3a389bb15891cae62f85310a5a11b420b86210e56322a62fc621084e14c4296846d082e108c6cc83e51b5e317c645883f1bd2011c562802b029622647054d858c7a1552236c62108d91bfe00993d488db1bfc37a800f0b6e322c2368c9f1b82108c6cc4c9f8852109c6c2446d806a150c29a846d2799322e65884271925003e2a185490a5a14c4a1f8fc30832322c00a801b074e462c1e58cb1191e32dc64c855f07d6011c0078c9e9917322c2148cb092c7026c94245ef870e)) (q (ReplayFast.packedGroup 6 0x1e56009801b0f2a0832970c69f25bb563c4eb52d5a4661bb2969c54108f93cd679a957907ba5592966ceaf22760f748b548378e2620da963d3cb29994b0626695109e6b3cd479e83d71c314ad60e681d528554a9e07780268deb2c8437a89f2a54b169c94fc6a50aa94a3694686650aa944e64e682db161d36366c68bbea0df258416c896aa00f44f4855906f227209e480344b3896612825accb5917894a2e1dc857c99cf339c02e5287aa5a3882627cc4f17b14a1601993cca2a32d4c8a88bbea4cb06f45ec525f974601644f9525d89e21272921ca03094148f62108474a47319d423552378d5215527e1cfc31c720534757516fa65e45ba584cb091c1a053471051d19e423c5c2138f1c9f833aec1ee91749f7b3f4c7de83dd1c713ed635b905c9d8b47448ce4e37961238525b1cf1b0ce63c7a5a7cb63169d38ce7628ed3084a3b225a7c2db169d38c67188fbb1c6e0f447e04e319c620f741e78e329c6338c41eb8fb4a467199c3318554a3f30da41148303120207928f8d389128547a635191e382fe143a636c03518d9478611a854f052547569eb808b027e29922d8c5b10dd947462a18d009c370f7c1e98e1aa38f19ac3764cbd823a32f28e1c021027d46fe0f28c07027e03ac25051a9802a355a8cdc30303c9462e25d813ea30b1b1436386ec9deb0f7477a51839e7e389c1ee8f6aa2bf2d3416a8ba49ca73cbc7298f24a2a30b6c4f9512f867627e2081c1cd03b6040c0ad4f859f0a3d3e0a88f4ea12b399c84983d1212944b670a8f1307a23c52894c2bb2ba5130602684c0a227399c84983db213542a68549113223a19dc88751138cea19ec88951239c223bd41ee8ef8a22f19d487950e5a22e43bc1e990e4a22f0f341ec90faa21709bc61f83dd1ae940e6ad684f09d47178c8a54e4ba2a244a474a83cf1d45236681c910b11b2392a885c3cf07a23942655ccab10b506260c490a0a20b24ac3434e6b82ae05640f24023804639ac87250fd9ebe53ac79c50e7aaf63c7a854d0a3213e19cc84d42798cea156c13c50458d9a40ee378902d8afa0242810d1af05220b2280fc30f0d52077a80dc07526ed3f9e03580869fbb0e041c190f496b32d6416d89f896fb2df41928bc49fb7159c6124fc989de1a2a6dacdb51e5d3f0e0a881491f913e16717814d1d053d3e0a48faa9d8f399caad909a8313062488d4435886a3b1a778c14928393b5e818902b084640b274fc22b03bf082c0ef4e9b83aa07340d64e998de21b9c3434de99d3237a45244e9986620cbc52b4e7d89be4b9207bc14b26f203dc3f9800b0e9226ea735d0fb07ba39f2729c3dd1c2d32969188673194a1faa705c45908e937be2b284390bb937a619d8ba69b9712e41e14dc98aba4e526e0c43b0a6936e60208571278936d633a8f329b5f299404540c7818e03040f24da183ee05d40d54d9983aa076c077496981221b224afc95f12ea0b644b44d8d85aa2d4a53bd43b14ee29ec16c8b409af7583c5a04d7182fe14326b0c01d0921356e03c8026976b1a8c284453f8a7e2d524f0c0e5027d270e4e189e126f92d9e5da82d716cd34ee69d91aa9a9f0a541474d4d97460b645ae4d41abd2135a69dd34f286934b631a828e8a230d4c28883549a53141c693c5b1083d173e2ce85ce9a47045c15b4d0f8d46143a672ca030921213e453853fa41e4fea292c55f0b360e0c27a8629109e14fc40386510a4933764898027092201f40bf840d00f1334e0be8026998310b448e4cb7a95e2ac2658c17d02f2009a652c7370a65130626092b4993f01d420e4b6385ae0b8c5b14c99839a490a649c36702620792647d2330615321605680a308ed044e0fb88028207040c08988d6984313b4a6e45ef84fa0cf42f749d1890a582a44cc90b110f235c12a47278536221a0c4cfb121fa3a2439387490fe6062461090f0831300ac0a481892222226488f472780860f5c64241899d12062464782a7223d062601d85690eae1d6440d872713a20e9c249911f2216445c3148189085a44124e8c3cb07ce274487e4c8f8056052424980fb01ae442a645c55b225932160a4802b00b931fe2b191f898ef0a849c34c658e5a466c1234c5f8846590a627cb5d05b627f2625c6a106821b325efc11b22012f2603981e49567197c3434aab97922acc55585c3156d2f26a318bc90b922f7a622cb2106822c62007c00f19c915e60078578987b003ca104c39801e4a2a615c00f29ed307e0079616980f003c6524bed801e36325f5c00f29092ebe007960c958b003c81d4927801e249a532c00f29f1280e00795d6925b003cad34837801e577231ac00f0c69002600780089007003c98f4787801e20da075c00f01d51ca600792868e07003c40146fb801e1e1a003c00f000d00a600780288ddb003c38141e5801e0792297c00f2bae5032296c7152a321bc432d892d0d9511f60078ce5078911162d5823100ee483a1fac4e9168109762b18a6483c718ac15d9387085657da0efcdb90aa9076666b8543233907463148b6a82bf0f4c394415d80264b4a023c0d31119003e23e8d0f07ea2b14007814d04ba057c1fa81410df61bb4343852f09e20f2c5019427158a003c0a480470aba11140ae415f87ea05045018493158a003c0a48c44801f0744251800f08422b1402381d11a82111c3f587370fde21b43f987610fd2) (q (ReplayFast.packedGroup 6 0x1ab42bc53cb83a64f2aafbc37512c71f6c7be897915e6258c5f155e99bd22ac2351c6a30a1957760d2819f03c9575e1b380e525dd575637c842a979b0a443bc8ac481cb03945e655d38d7645c2ae7d28b0121572637e86ef0d19571e0bb95aaab8b3c7478984231e2d549ea938f9eab83106ca3d54f78b5a105aa31c0e901ca518c14645b18e2e53da2d6c5ad0b61286e1718a1aab5b289419d832f164d127e070849eab4f0d9c32f8c2aa173569c85783cd2171569e1e983d92149569636f9268ab271c4c88254eba9d62a8296ac36725a9561615782c8aaff483c1aa463d8df218f2245c48b176918f6379863caaf715142ed55798de21bcc2be54e5a4662482a48d325105a4612a34c0d504254f2e0e581a881ef0f6c07b4ca587b232920f1c2a703c50eae15083aaa53f0cbc9304225853e08927e2c1cd1f8924d60f6893494ff069c251473b83e21cea493c1f5124d2866a728a7e8bab175450c4a25a79628922eac3290ba931960178c649b4f0cec6d349d18e1a4a7a353c6a713a1312e098949091cf1c5c6254137826e239a472c04d11c91eee15782fd0a8a150ca34823480231eec008477183d61dc2967c529259d2aee0158aba8427080c10947bd8ac61ef249ac527126934ae1af8d2a8e7717b439d40d186be0342ab8c33f2cb92a9e5118aa6aad3435486b909b20ae08948175563a7d64feaaaed55d2ac60cb41998a32aacb240c16653b98e424ee2ab1cb2106722932aaeca6b17820cac5a1550385ba27fa8afd15f05a2540aaadcbf116620b7c5d5538fa15a42dc1e88e72a2a3273450789e7271e28424f2c2e305b22792633cc6722a11bd637a93bfa77e273416889dea77f0b5c16e8b0e93b34da416882dd13b143fe50882d716e120fe41f8a00a18310948604bcd81d2079259ec02102fa2cf24aecb21161e2d044ae8a3297034efc5d14b2996522f2c5c08bcd037a2d6a4b7c96f14a543ae87f9111084a43aaaaaca2901422972aa6cb0515ba2c0c56a81bd15c549969328bda92df2f6c4fe8b5d165625bc5c244c78bc6131a2fbc5f72725387670e84251c4d55062f184b1009d54ee55a8aa105b22a22a53d4a7136a286c553553793662b241718aa4aa5b587c856528da51a1bb2a5fca25150129e69ed8a7886370c6c4d64a25944a52fc55454a3a9462a9220cc0750831548e03d8081004d545e27884951b0d26464c889acaa23425435c894082270d640898352aa1b13348fa84d1956213444d954f983da0dd2511ca2306662b3aa7bc69f0dd913462688ac093571bcc367431b936e0c6c4d554a3a9462b2a08cc31b1535041e0838119004d53ce387870b159d48fe094923e932326dc1998990a9d72adc1998a1e944b0cb41958a2486df1c3c1b754d7899a3de465b45478a8e0d62a1cc92f287153265478ac1102a2afa063c19f018d53062bc8d46a96f36841a9417f82fe142a51ac1d300f2240a515d3cb145a0cc451a461f864628b22eac317065e28aa2e8c5d50ba2187c8824c9f82fe327a47dc12711f552be147926ea92b15f4a42c4e307851996332857ca8ff1984a36c55525171994945546386ca0792a30c04d02660f2211fc571047e4732a2ad5570b9550fe1989204a87b37a40ba8b76a87332c41aa54379de608e47885367a6ce247a683c02b1a0d50b614a8350a8570e749cd54278776009aa10c5610d6e56129f3c5b30461291e9f38a47147e0c945284ffb808601047fd541b845e470c5f64dcb801e372c0f2511f9d3256e44964ef5a23e43c47d8825d20cd384611c8ef91dea3842a06d0f11d120f7488d4ef984723be2a03c2af266d0c2e15982b506164cdcac7535589c64d529ffc1330cd54fd615782cc989b4f9c6264a47862e0cc45234b7995322de41928bb0a7cf0cbc19d832316fd4f562588490a457013c4974ba7846208bc2a4922a96ef4f545d3832516ed4f7638a86caa7ab0cc418b8b8896bf2d7c4ff89d905b227b29e5c329066a0cdc52853c585ae2d729dfcbd916ba25745294503982230045cd850316052d7e9df82d705c62d7a9cbcc0325122c129c7c1bd13bd2d3e104891493df27ccab18bbe93b74e5c5a789db13dd2d3e5a7938e9c6f07bc4a34b09961238da9dec35529e60d629d7c07328794d1e9a38b3ea7470b4c5b7539585b60b8458753938b6e15529c5c1cf03ba056a9b5c9bd2a6a2c0a9b3c03102c14a7e3838c18a46f14bc25050cb86221a9491b4a3b85be0b4451d5055949e28b416a8a368df70d9437686fb253d36f608580268f7336f43dc936a904b0b2c215c6f126cd09ee215905f218e437486780d50c5e18c413d442b8856035c3148481104a206c3dd887d275e417440690588857433482a90cb01aa18ac406842b275d466e8cd8beca70f16a422c537da5c21b229bccc2b0bb54dde0758490a6e70b6c5b643058b660c129b3c5b724654d2ea4a8a0ca68f28340798a66a6732d5425053378d565182259c4b309e147560d291d49fdf15c42b78fee82f30abc188817d02f2246a992c5d90ba648ca969c1a325a5470e00d91c2a63f004c0455317a62a1282182c305046149965c28b5d24ca2caa988c22f046200542a1820ca5a722240ce92d2a60b137c2514731a7261cc297ecf5f25f319d47b152e38e362aca6a3c00f078d0f166a3820d0026005ca2283c49a8f15042a28d470789) (ReplayFast.packedGroup 6 0x74c16781cb035d354615b80e512350a7e14f82a91f15255e1318261006640f44ab84670c461874942808b003601bc6a894f7138246741b394750a824aa4b2c54f784160abc4128c669aa300cc131808b00de02340d3928512ae0f2c0448609194a35ec7ec90c50b3a3544a7b92a9811601a4037801b011a069ca2884df09424754427852f25520b2aa7bc033011601bc00d808d250a082c15784df104a47526a8c26f1aa250846ae50c1a6e20d0c0ec50a780665144a7193bca07b00cc1308263214e119c30e808d250a022c03790c1207a529c3e38223221e0cdc19489f8a21f2d0459082e3139927e64fc82e1178940f6019826308ce0234942808b00de082c08e962118ce10ac16740478472443c81e8e4f008e3f7a860c4670fae276c105842b05960b3c159962090ff2de443f4abb81ae2aea853c03304c20f2c04482630c12119c30e808b00de32941f482230c1200cc131808b00de01ac046928529ee35ee6bd90a708524302ae0d31d2a53407c378857ca9ef30e455c8b79263a1bc4354857d03be5a02a2ac1090336003c0134fd9a06640ac76b8fd8a18b437c8588ff51daf58ec6564d7ba162436c21190c499d3082c04893dc994b434c7388ff12156435485f802d0ae210946e44c39a13e399c8498feb11eb00b465648bd8402105a11bc397046e3722424c1eb12851f2e1918b9e8f7f0cec1928a448c8f1f2c45e45a18a2e3042044c621099a098404485a10d160ab479b45a1899a1a2c13184cd04c2022423083ed08ce1684b248647056a0474159808d0f7e59a4464832f07311efe15695008c8f514ca3a8c408b432704a3a950111fe0b7424fc2df141d0e667928f2f1dba011c70b42ada8ea319a044c4cd0d16127c044967f04c2096c13189ef265a2f1c61189fd0b4235ec194968306da1f7c3f187bf0ea60e64078940f055a3c7c339897525ce2bb21ccd67f04c6182432380330731168610496350c8d127e266868b08420224b3f84cd04c2098c30489ef265a308c24f8d7b06520db43ef87bf094603c444482ad194a155ca0788491e26168478f48498c822f6224fd67f099a128c15a811d044637a4652441794ca5802044c4cd07da11842338089082e098cb2480372c6a08342a085430792006c04595c087333c7c1cc8f12882f1334185c68b27350226266861d0c46119c23083ed04c2096c94588f528ea0eecb2484cd04c6515418588890a860224474841728f6503c11140899112150c61c9683109229e469f841728f64a14044819b093e0c2261cd40f06a651ec1b294f70935212601b95292d064a14044819b0342022c037849b1dae12fc11c8d5918710c2e10582b5023a5a0c046947b19d2212418586cb2a415156078967f04c6182455c963511122cc42ab85431756308c194836d0fbe32943df940f055a5a1435788e9082e1b241828f13072616843f690df0f6e5152b42cbf30c822fc2b1ad67f052a0474159808d2c695a0ea6680331e215a065989189866e0ca45d84647899a4624323963d084a2c24046808b00de06147cc80f71cd9592626684a2abe359244f95529a8f633a4a1b54cdaa5257c478851b7a1a639c41ee90aa8b1f46dc2c74ca5a146427c8498ca51ccd022604494ccacff59fc85783df1cd159fe1ec83db1ce9127e107849f1a59429e8568427214d0e66b1e963b07321fac39b858f0ae23b6aa7bc485097a53da4d8d201136159f6072828e9d1b0f7c746567ba3f20d42b12c0cb2c495186a3083ec8e3b07f438e837aacf307f448f5677852a0d629c2c1cf03ba058a381c03100da4e144808702aceb0de418286ecace30ac4a11422d845a095292ac60524aa09b2b36d4750782452c2bd82ceaccb1574b30556da2d63abc89d804720213d36ab68ef72cca3b9c7af8e211e7209141ee966100ee3d32b32d0fd2cc959a616588e505915996ab68f5f1dce388499492ad0f1a1fc479c85c710ed59860698876a21f412c11c910eacbf1814929531f878e006c98f565d8cba0f1ab2dc2cb09820b2277bcef71ec208e4795514da2d64534757531f84c60f041e3845d263d59661f6846107915956218808aa61b08ac986564986620c5c4f556478ace4dfab21c6ed0af219aab15d62b07d959061f68f36ac7f48cc16544dbacd2136aad3c5ab0e360decad3967517d558f62ae856121bd58ee016802f1c5958e67cf90af21c2097482d56378b8a285ab1acf1f1e4638547898eff0ce64e72a1bd4371e4158ce21e8cceac6310f4046562d81ca0a4a9dac183001d4cd62e28bdaa6630abc165464d9836134c60646479f864cc229bc64d0a6e191a8c4d1891cd134ce69980f89eef4cd47bb8d0a8d87171438486c28fcf1f9c3f9800b276936f608f8dbc96c72d8c79140c1834e4b1a014c0c1005158ae23183c8ac4f15c46f152799a16026c93c45af84a616bab12c45b0119588e3f088752c2d587628b8982ac33024437656178b8a184a074c0e9061d584e38e8cf0ac1b03941485377a6ee1282acfd55306ea55eea5c8c16a6bb153cabd46ad8d5a0f1a597d35d2b3e2cbab05c69f09214c063879301282957de61195f6ac0f0cbc52c560592160952986c8d707152cd667f902c946328840b48a9a944f171c12043338bda17ac51340bf817e2c7c51883331669292e9869226817f02fc5d88339149502fe19580be8d5b)))) (q (q (ReplayFast.packedGroup 6 0x3e2e4d98aa505ae2a3a7a6d4b5135d391e46c82391c950df67f3837d148d3846131860918721084a664ca5934e30e486282391fb130e684f90931cce0f7461c4ba5a36e32925bbc26304020224304808d117a538c7f3842108ce11740ed8309148e426c61c8dcb212929fe6768046943f287c1938a96946f335c2d949a796ee519242cc4310b5a216220cc13b0831265e270924325c925168e18a64904b2094a829503168125064d489b505aa269a45fce0d1c260eac71446478c8e0e6a20cc0b12a7105e64cb83b0808f18840234057a95a2e8a023c05702f2011c20c8261128213c4a3a894513b63cd445f89fb889a275a4a2c05704c205e420c804708ba22fc79a48c9919228dc4cc82db149d250620c8089008e43f2433ce531c22460a20cc17900ae011c1308b5f28ea13c4a2580890832127a412c94517491066ab694c31e99011e02b81790112098c20c825b04c2011c62094a728ea219c10584f11d1e59b430e844d104a218e15984a2808f098402b8179008e0ab4278404784c21064019805702f202241318e8f259a187445f845d089a4a14045801b10c651d41e38541233a209415780472a25218e044805704c610640bc82611d1e22fc22e9285089a023443189da917f59b4633441980ae05e420c826128951066019805702f20224131825b04c22d7ca3a84f10c46187443388bf13f611c4045801b00de01a422c83c70a82467441282af083122fe5af947509e210c4a3a83670066128c24d80e31406124445f807f243a1bc449048bfa7e2469c105882490cf00cc0368cd729c64dc42a188bf2339218e53f8419aada011c87540578c42015c87384188b6701dc220441982f2015c20c86cf178d106602b86090842105620c8f1e80af05e40448263006616cc20a94650c3a46dc2788057011a022c238806f00d21164258962916ee35ec55c4057a36e51941318609084210c4aab886716ee26cc02b8e6900b2254202bd5572c7a391cb0f93d10b9a58ec02b8863092a39b4737904118bd219e01982630c12219c106940f0aae128425889412a4e4e3c35b85cb10d21fc43ae88dc90cf0a5415a82af094212c44a09527271e157c35b85cb10d2219c3f8886d0eba192c315905296ef2ddc849823920552dde72382391f16399a20ac03302f2098c5588415011601bc6bd8bc6882b10840bc80890066329427894750b66098413186090c46187411b8b77082a503c5958fd9218a12842ce81b31b9242cc7ca8ff38542414a20ac609046e05e4278820b056a10547ec90c5096612842ce86ed0962372433290b301221adc5ed4b7798722ddc111959496ef088c6f48b77287a047481c95c09b9358eca1090e1195a3fda652c2630c1239c47f890ab21a63294016857100de59bc6e445b38066096c0bc808904c618240368cd729c601dc9b885430b6643040ba919d061a0acc14180271fe639c485590d307ba32927f9c4f1094206b40e695409f170f7484f4e47a0660f747234ed782121282478c8f1240e4b9a0bcc62102f128d616582c92466076c2d48a349327076c51a495786760cbc5ac4933acca30fa20cce151e2600b420c8eda91eb073449981aa883315c420c47d78c6a0ada20ccf1f1b923c4a20ac9bf04de3b5c6aa4237a15a436473988f51fe505e64ab8419046e098420a87d708c205e424f82af056a44041648c6682f3127c4eb842102f24b844e54179855e10841aa8c67266e0b24ac7813902f1127e8878993093e27ca4c9c2e105ba2efa3ebc23712ae1b3e7898f2108523c7220ac2370842255c230822113ad08de20c826108ce188c30e8f8b046e264c3eb89db0de21bf4157820b056a51d497782c9104a4b5409c891b0396076c20a9236846f3e2c233841904c2255c1e58f132c7a08dc0c286cf0d5e3c741c987ef108a148a367c3cb030a2cec7919685166108de1e586090d9e1abc11b94f7856a272ca03c6a106a108de11b8f128d9f0d6415a8fd9218a16743674237ac7a4314b1d8236a2f3501c1ac4f8b8c3a188c233846104c210641108f8b13261f5c4ed86f10dfa0abc15a94750592074c0e581db0a1e48da7c5c46708c2098412d821704c62eac5f8870f2bed3e1e26f82c90cd53bde1aa817906b12cee78982af056a3bfc7918c651d81264e3eb933113b51b3e7898f1d28423c8a20cc4191326098477b8b3b08ce11844ab86cf18ce3e2c33189d71f0e06bc0e582c9036254f45fd46cfa9ee275a20cc99304c254dc1308ef71676188c233846112ae106436789d688331064523903a88334fac4eb84192079264e1308ef71676188c233846112ae51ec8bc86cf9326563c3675179a86e3c44a3d917929ee54f453c54f7a63a4facac75179a8f63c448bc951525bb46bc9f58418a2f33c44a1b94a2a07b4fac96e830ea07745e47924ef79676187423389570112098455c8ef7286e0fa43eb89db04164c3c1cc8b7920764f7259dc46708c2255c11089d7207a255c2338261167654f43eb5189975655ac5f84b3b88ce255c2308261157240f4110825b16764f742d986a1046108de11b8f1e967718241e58c3910fe462478e920f2a7a2cea954c6f10df715f437d503d88ce1184110895713ae40f44ab846704c21f5c4ed825b261e08c42d993dd10fe0e6281ec95708c2119c130822107961824a3d8ab91872581c5d54f8b859e) (q (ReplayFast.packedGroup 6 0x9845588de917b225c4a358359055e47644af87970fc64d5c5d14797933a294a215c72923924ef220ac609046e1b3c20a42378c4210ac13082370c8f53dc111437d856a501a11bc0470856098c0188fe7258601a4130808d08ce472c2108729046e39ac1b2837d2a4224ca1bec26f0dee355461d83dd1c2108de215804704c600c47f382610e52023430e862304b6119c8e58cfd270a08dc1be91d9244a0acc378830f15890df61be958714ed0df6394837d0c8d1ca615a835886fb00c47f39513148e0df439487968c8f2f645978de9056a42a211bc42b04c600c49618261011a01bc23384210c122e94b3f823703fe483c1aa90a68857098c023816123920984b0094e300de188c30e842b0c8e2b9c6a28ca504c6538c13090c11c8e008c4e591d30d4215f41a8820b01213296131808d08ce538c1308b2f041643046528c8f23a615f2652d2930afa33a2573c263011a011cb00806f08ba119ca718161084250c467e8ca50c124314aab8ab10c123f6411b90c5008e05044e58dc923ca42bc7ca8e691fda42cc829855900564ca410c918c8c8f098c023816129c65804037861d0856188c1308ae722163514131808d08ba119ca7194310c8e5214723464784c2430401183590416191a885cae704c6023422e8467008e0584a188ca5a90a14b2573c263008e0584a71960100de0234233861d0856188c12d8261239210843048ae7194910ae8ec9475244a10ac250820b109d2b9e1308263011a119c22e943112e62cbc1058ae722165214323510b84c6538c860910a95cf2f6c5c28ba326062b9a885d529061d4306131808d08ba119ca189484994b2ac411b8ca52afe07fa853d54b207342a45ec4e119c220c3caa54ba197422d0459082d9161d3ece2208f8d93ae556a76bced7054e0a6c7c64ed79f660a64834447d88aa11f26c6d46b245d359e22089d7151535165528ac905b22a3a647c2af219625a41aa4bcb8122272a5d0cd8d05a20b7c5b74ab383ea2aca5adcb5b17420b645e54c4d9202013a61cd23324492f261308a7696ef359c64c4b4d92024702597d15f165d2cee0388bc8965f2cbc5a0410382060952597cb0b05b22c72574c08500fe2402559c1111156056a551c157150f29949614a7f81c22b1251bca372072266251bc32f225d27b609c958493c319d42ad8d0692e33c9476e8f2f2cca385a0c1c3c71a8e006c0c14945aca624c4157917e91e3131449848dd87820f0c2a48d4491a343f44688e2507b23862468c3db07be3cf2460d54b0731191e13190a725520d52296c8dd1182234220bcd7b04c62e84574897117961c3c47840898d6e191a035d17f035e45ec915404780d62784023406b8c42105c4a2826104b601ac02387190112098c34593a51d3229fc51b84e92b5e098c238852d277e27b441f92d5178129fe9df87192b72119c22e8a710a5927b65438a7b05a626b205ac01d016a0392035c04700d6278632f86d680d718840238945082e098412d806b0e321a2cadc86870cb613a429689e110ce3e2a4f0c795078e3cd24eccc4d14f122f632d965c80d71c64131919d006615042a185452b724e9474c8cd7117a27649eb808b00d601bc8e1850f14ca12440d084a093b3119c98f852d0046391c7c5452da6d227644f682d31699105e023871915661884131852d082e251412d82610c12098c02387190cda29fc4f08a37082b439c20a4a37806656e48ea49e1808e443c023871906b20d4c4f086871d3219642208077191e52bc0d98ed693c3098ca0781d91d3249bc4d3c1b30941105e310841704c614b636784210066022c0378d7a882f011c296862104c2251420b860918722fcc5988337065a2a8a20bc26104b625143048c39008e19b453f87192b723a6420b955d088201dca1b931d14f1105e233919d0a8628dc20b931d14f2269c59744178066098c1008417297e50c44f08b7694ff29fc1374945808e1c645598047274a2512499c26f137e35d4885893294ff26fc61d96271aa9251631080471d3256bc53f82611f16098c4a280470e3229fc13095b90412096c10591052182475459d8461107e46dc87592d58b924b52903cf6f1dda09e47864f099e123ba47b282791ed1430613194470e323a64233845d221e447c8608f35236f27f49e28ba294ff188453f4b3b99da11c253fc0470e32251413095b904c6096c1048b3b23aa29fc8db51d5811a022c00d91d49677011c1318719041644149fb8e990d16511c88790c10882102c03b8997003a3bdc0c290e71675430621890a7218216da887c7191e9b474c34349458c42443c02382610a5a25147a68a7f107e43ac7c592e10662481a970c5c904c627cc5d1896b00b2389a96ac9fb1c95481e2e48f30907f20fc5d54f4d808e251438c852d08ce117488f953d1e6a3d348c1cde90731443e02382610a5a443c4a2918317e651ec565943704b601da8c1c0470a5a182421084672a7a30e487395e8928b098ca2387191d3256e44a28431230622f645e91c32c01460e08e921d2a61443e023826114fe443c8c191b78d9e439c5e351838e3214b4304842108ba54f461c911f2bd25444a32510f808e098ca2387191d3256e43048945084230e487fd47921c61aec86d4945811a4f5c942931d17d600cc15b808b03422512875d0ff178142565658bc1062e2e7281cc3311349) (ReplayFast.packedGroup 6 0x384636f80fe83c307340f04e0b82e601e26eacdd508f137a61f283eb23e92c761f28b1d08e937561f28e0a9b93490c2484d8d86ca0a2a1e7c3cf1cb9359e24d8d330921356e0d0945498272fcc28a8c129a6754cc2514c4d989a009a674cd3300b9329627483ec837b261c0de895a991f2dc491a8c0c990f07e449c47598eb20c7c96545a18b42306a0dec98912c206f44b34bcb914e1282539ca7325192f2638686148b630d8c45b85b081c7128c24d80e3234d2ea66ea8474974b2b7c8e641a983aa07340d44aef8bd62bba5c4d359171254bc52b4b8986720c7c5c44b6186c60d944ec4b5ba516124258ecb0b08b121562f688548d5b1ab49bb4b0b815a321a45bc6e9116d2bc68f393f28ccb0ef43324ae98bda03fa573c0790bc5115623a83b708aa11346ad49c7938e2b445968b1d0e762c2a559c0910d992a4631c931c95174d6c3b54a738de6573a4e5ce8521da0f7488a4977a9ce522a460c8c12aa5257e500948916c125360bb850a928310bc45c489985062262499c1b1235a2fea48ac3612c2923068dc86128ffb1ff4a9f475994d60c8452147478de21be437e928c8d37518c14746838222470230cc1a11b5d17ee4a082d305c22a42255d1991c3111c6191833b1711105e3a3805c878b0a9c081cea522a644ac1eb9144808f040c023839189da1a2a081c103008e0444081804703ea47240d5804702064704096938b03ea472464c87f7078a0e44019919d120215140379263092258a408191c5008d0f160238103021e0e441a791c48723011c0818111078a011c08181f504c6472464c938b23821ce43fb8ab30d360e443108417035609841a98033250a4674480854500de2cf430c86e70de648da20bc047020607d439c8bc902c20f2c55991c104c632cc94288c123390e46023810303ea0f1464c91c107964e2c8e487f71566188492081ab238a0a5434d812f030a05041318609082e00cc157891500de11c42fd84591a8e15ac1c884ab1f7a450c8a3900d03c641d2255c6830956109c8998fb7200a078c83644aba282402483881e31f710e461c884ab1f7a3f0407c87590e6e24cc8ad9170895710942148ea707ba456220bc04702c20c4c081841707964e2c0fa91c919321fdc55991c1025e048c266873904c62a2c12d8b4f2c5201bc23d84710c3a553c22c823b07521e743d088290ea612ac578897725ce2ea2499c6750b1923062a0945b1c8e008a34dc047078a0f2c081938b03ea472464c87f70a5a351c2a09417008e0f141e58103271607d48e48c990fee2acc2968d47276215248e0914b025e4dd491081ab1af6490468092531572553ca33441786921c721e2c6210206011c0888047020607d439c8417078a1a6c1308b2e8d37105c1e28047020607d48e287390692175e6a68bd8882f011c08191c103ea47240d58ae9078a0984019890104b601bc20b43c5a3ee011a1ccc111196508de46b8e6a8207188408141e183aa0784a6041038732011c32383c50bae0f2c131847104c224cc11b81031f66113479a4103878a175c1e5826308e217ec1cc8261129a24cc11b8047068a23044e581170d361a7c34e84a10922008411a841d0206359c4eb954f224523061e285d70796098c23885fb073209844af894d0e2a011c460866504162f2a460c4b7077a082c4609618878b0e6402383c50c8f474c91243c5873209844af82370882175c22e894d07961c54023825b0c8e01dc8e48f35078a082c64788e90a92372420f495f808e191c0b0494d84460e62499c5d7046e439a1e2c351078a5742460c36527160ad41a845d78c42011c2eb91d9118225341308933055e22ca2ebc3990bae253413089330e2a08dc5978b5b0416275c9be91d319fe272c226902c9183188411b894d04c224cc1cc895f11812536310894c93f7006c6ab494d808e09844a6839892e301dc28745d784c224cc23385d711672cac5ec82df1745175e1cc8237008e119c30e845d041622cc15a81610bae1c5447484411396474c6938ca5012122ce459839892bf1a849ee4933846e182402381411265253632391f692673c7c7898e151db61574016858f808215c42c743998c420e62356c1d5061110ae4af94a2882b1ab400d801d27690e661cc842b046e098c20a8ab907963cd44fd847090cf3d442128f3c882b0e642158415046e011c130825b1266219c39491c9129a4ef44eb8f3519d21134ac7486790ce253603b89d6926708dc023893306260d6415791d904c62e945f88af31b1a2eaa499ce5312662eaa1ccc42b04c609841cc825b12e253ac539894d154253cc9174971808e2b9c02384eb157208dc023919f08c2275c03b903d12e253bc53c4971a1522b221ccc2610856105411b804704b638446f4897107320d6415789d71e1201dc67481fe92e32d6c4b894e923b138461308415046e011c57394ef073228aead68a2a95cf53bc1ac47978cee19ec7b6442b882a119c22e879704c210ac5734ca580365252573c04729463292215c23708ce1174220879704c2011c12d80771e6a2b9c394842b19d205846938dc9803652123cbc2370882119c2108415008e1e5c130825b03fe01dc6749183156133a61aa86ab085532966528359055e47646a24ca5804659b46a24ba5a0de261a573ce5312bf24cc5e0833b149924ce198832f14d51e5e11b804704c6))) (q (ReplayFast.packedGroup 6 0x4434831910721f244540af8ffe925728b45a046d792561b5a548c2551b32221a077c92f01dd14962138524886f10dc5b3418b8e12062a110c22125b929ce0bb9352844b08e41124a0396fe4f6a4abc33f25051996300866492771c2cae6422d815608b247dc341232d235603a8d28843f1b7410f42c186ba0b02008c02f0021234ea6b932c8c93156c324477583d61dd23b8c3610ee11e169d2911e8f073a7c80f476580de32ea3acc32d19991b9615087848cf30d7c967467189be24ea2f4d42b1e6d179e16b88fa8b634d74ac6871f238d145e27580628897179c2f4884a823f2b2c56185171441018e031839d04fd018e13f8063087a10bc22d87590ace095c372903d07da0d8c22583cb0b72534c0718d330936047c15982951c8e16c433c867128ae29cc5b184ff21ba42b4739939d20b119c61d4951f23e24dac79185ed01321e0c38286710e12280cb21960b183519e62d887590ace095c37280630896038c13f94d3056659cc1f683a908b60f2c2dc867928ae29cc3b28a0f09fe054475a8e431d6609e473047658cf619dc8b987651d7119e6a29951f23e24dac2f680990f0619e45cd8d3d14d11e0e7bb95cb14b916c6031844b01c609fca6982b3093634cc21e875904ae10841e590070f063c6c2b3903d04fe018c22585b90b6229cc46945b186c6235438b85b119c923562dc88d3a18a19d47af47598896159c031827f207a08043ac820911a60fb41d4842f08b6099c1b485670b7234cc24d88d7110e2a442d585a111aa14bca8f91f10e0a3ddcac048d5890e51b2469c75900c609fc2b3903d04120a5421782670ace10841e594d31a66126c15988d7110e401c54885ab0b422b6c35783930fde21b43c1864b0c4a2d6c2aa4783a1ae45b4758966520251d6603180e30897018c13f844b1f6d1b9693588e718491a0643685368b43483c34f92d71aad13fe2d08a68898b255c4644281850248cc167890b098910de1718b50866717ac57c410ba302290a031c27f0ace40f421e83e908b6042c21b8759052a133421085b904ae082481090450bb6165c86090c513a2018c27f8333160a34544c44333867636d419944ff96da306450682db06670cec788406393a2299c1998bc910e621e4437887b10ea1f0c44588171efa267c46a8a5d2aaa28a451c894711a607bc295921b264e09341b0865505b6523ca0486e500c613fc340862b0b061e0a862ca691606306c60b87090bda261c6bf95caa183430456450458e2e4112860c5b9144226cc0f489d10bb62b2c2cb8ac7151e195416d8a7512a2238c55f93610bda4d8c439886f27de15c43b387c31116160c34081270a564d7c0a987850585408621e842f0bde51d49358993059e0b24374866727e20dec810934495cf074c0ed8ae6a07b531ca654d859e2206347604899850a2262085c75904fe10bc1f4820904ce40f424a82b30216361446b8a90a07b099c104856709be0adc9a280ed27f618ec46b920f12162a4414982550ba6477403994e49b0b174c2ec94c7116e15f40488d8495232a4413344378eb2137c13f953d023a10dc9a2903d24c6547281ec11d2b224d740b8902183920adc2b38d0f27f53ee66da8f108eb34ff43ac4a3f866a175418e8a3e9bab13141674dcf802a373a6e4c5af0dd92dfe194831d066e2dfa53dc11b0212009a3acc27f073a1d62074c28f01d20a32282c5670a0929ce1b185d3298e1c5c539475994f6137c13f93450eb2095c5a08b3f12b61c346e44171835a05c40bb84909b9316e421e81b1139a28cc0f4927b15a91d662b3820d233a005c0d88dc926ba176c248840b109e3a942b3820d002e4d74248920f0eb137261b194c70b621c5c6e44a918ace3f6ca65825494f709fc2b3919d0362541c9a284df085e213c53d849f1f7129ee75288a991520cd41958aa4915328841948a4c81c30384a128a91051509fe81094ef04fd11564c982cc84ff177c53d9021237607340e581c904ae375404693ad04fe1c5c81e811f0216159caaf94c50b522ea42ef871706c611b422a88a90bde49aa853d11721dd41b613682669f7b16aca37926a9bab09fc08e902084ff159c2ee85a90bbe531413f8a7b237607346ea427f9f7a408410493ad0bbe159c048937f056e11b453d83632c5e1c5c8dd808d039241b413f84549f7b0fac2b385dd0b52177ca628fbd237607345d44fbda0420adc7de82090ace17742d494c5040211d485390c101ca02cc13350c186d2099a853cb0b17513ef62ef90210ace4dfc94e82b72672159c2ee85a90bbe498c236827f1f7922a683686f10d3e11d44548d66a0434ff4810506d87da11d422983b52c8540862ef8a7b0e2e0d8c9d6846d204140f62b28ab2a05b0fa413650218ace0834a2085dd26fe005c61590210cd6528426f84bd07d940868dd81c90396408253dc56726fe11d4b2f82668c3f175458a861f14f53f6644382669f8313ac2514fbd8942128c26f84909f6f4dec7db4fb996821284251847b09be2c844e68b392b3e539c99f4fb7a7fa06c27d9c67519151d1e37487468a2b29a428a8c109e13546c1494ed7a3d614da753d2a5061d115622a83ec9d4b3b5ca854e5d9232009a723c9930591304e86e90d10ce6436258fd46102c52c3648e8162945b28b4171899495a7039414549c9a9fe304a39dc9c9161a2c7c569873b1665) (q (ReplayFast.packedGroup 6 0xe9605f83a503f64ff439c43a5817e4ff48ed80bf09d6098c1d2846f275a516c2b385dd298a4e1a1d2c25904be476c09691c9271602fc0fd84ed09d6138c26682d900f6098c22f842f074a1de48a591dd0a6a20544d391bc817f097c05f4181943e2ada0bed339056d02fe0c0811723b64e2c0fd80bf192613b427582d900f6098c0be871f081a11bc097811709c60adc6a884130a7e1282209c44f08261f5c9bb440d82fa09640c0811723b604bc091938b03f602fc27582d900f6117c6e58441081a16bc79a95e8881b10345a745af804618da0c4c40d088106060fd80bf192613b416c807b04c605f438f8181020a39ac24a870104de4f045b08d69171a34dc6be8d791ade18a4692829b1a9106060fd82d9099a138c27584ed017e324c0be938b23b604b43bc845f04c61c7c12c807b02821ab410680150b5e060431c89d91e6a2aac0c446399a7e0c3c184863926ed0606a2d92212982152c0c086ab26ed1ab62a0854528b64ddcb3e8d3f26221ab23bcc2630e3e09646cc8a251d4a16c6b3e8779171906060c08a772ab620546fb4181a86e51ec55c417d85b2088a05fc07b05b2138c27584ed03f6472408b8115020a16c411181d70f1222248ec85430a8a58340c0817d15b610744eb80bf13962f1a3c4c45f088259b403a8e5c8b63098c111871f2392074c12c85b108de1e2444485410a861e541e38c9f13ae407a3cac79516e650dc2268f8c8f1329dc3678ab88b63075c0e9845f0882235403a892d16e6009a16cc1fb04c6097c12c8821022e537439c91db09c613b416c85b1085e16a4aaf45b1a716159c10485b1123a0d1493542d99042045c8ed94dd09da138c64c938b29de096412f8a1d00f607ec13182d9060a01dc3c4846f11621c7ca6089d7178e059472548b180ee20b41a2845904621524a2d478984b20b6403b807b088118de5d18bcf15d6294c5ea8c0b17b50b660fd8821022e476c0978b4f055e082413194ef29ba13b409684e319324e2c39c825f143a01ec0a0891d24420b64237844f082618dc9de83550d4a4dda31bc2950d5e1284248852f0c4a1c1431b8f35178e22c4a9d46378a5a1b3c3c442d9904253bca6e84e3022e476c104826309da07ec09782af025a133439c829504b2097c189807b0282108422f84a119ba189431b8ef70d5e0b642eb8789ac723c8c789855b0f123392410ca1d00f607ec12f825910424fe439c84a10366151c433d3090ace2f4a410c25f06a20d941ac8259143a01ec0fd8263104204540828889122615042a28c930fee39ac147854700ee219c2318b1e90cf11046a38e9e9043287403d81fb04c605848ed8c990e7213ac2768fad08de2a5403b85af002a08342a0945b203e38cca3d886710420a9c9d0501faab614b45e345af80ee08cc2d7854928b611627d6c44100ee2a564d38546943b074c03d91c9233e045c08a810509c613ac27693f91112097c2a0854306a206040be802716e60f048fe845f13ae2f1caad90e690cf219c7b5431f952a0c7c50e4f2796422a041978a329deb0954b2f950e874b32dc1d24df79e4e3cc26b5c5630f1134ce0168e8697133cf47b584291ec91ab679a8aab1dea2e249f586ac9983096403b4c6f818a07925c0c6b91c9528fe0279438902b28fc30f4535804620521d2d01f156101ee1d2811102c20e945c0807b0106020408881fb09d631bc29a4b8183f60e9455dc111220225721d2c0cb074a0e7e275839f0742058408b820c92bb058c24c815a874b26e41d281611203045ca20481592ba2cbc5c043a5887210b422f83a5074607ec13184cd09c613b424c849323b6472439c850b22962054480805f041a097c12c8295055e088c2158aba9447288c198832f14dd2aee7ee82d903fe42747d68fff1d0a2aec88348158932476c22f84e3024610b48e484930a1607ec39c84ed099a0e941d18263041a330412f82591a46085c189881505b235ac5298bd517462f3c5758c0b814224d240ac313068a0b6434cca5317ae2f545d18b8506df1a646fb42d986de20545388c0b0b120b6469984af16c90dbe40a8a7106de302a7bbd0d91ce60f5c85b4d9984c6097caae895d92ba2caa5e8c55b1eed2e065ae8b8117a22f5c0958d9886df0dbc810c58926b5407ea648a74902b2ffc5808b6d102a3022458ca53174622c45ea495d9682257459f50138bbe4eb45594fb7a09645b411290869e13177c236937f1e1133061d28cc09eef19cc3214e9f88de33fc22c495d8b12257267dc35906a21a84ad745b1a99656442d84c05981a33ec6024d999d3e2efc6088a6916063004a02816b1b313a7ea5c858917aa294c5758ba3179e05aca6d8d9983da5492699cbb714c22bf42f691fe9817302c5b78b03102a3002611cc231a6607bc4b5484983d221226c6c22306a21a8436447cb84a247e23dfc7bf0f9629ba699cc2313e524560f789149a5334a48774d2d9d2a396c73d82251c9134a68a29073207e08948a144c7804212242634ce58aba0e4a666d551159132ee19892689793159ca7840ef804e03bc0434b8d9b1a34b230cc08d006218625bfc19d02412d9e19b831d1719253e04c80a1129d05c60b884a08327064c56149f186fe0e0489049dd93ba27c25adc5290a562fe2497c92f254d2d465dc851317552b6e4e48a5914d6144c5314a2d930625e4289898882bf) (ReplayFast.packedGroup 6 0x3c3c2b385dd0b52477423182590c0e0314066846d19da1b1c03d8d67074208349fc834f068a12742978b491a0a4e6c28a85029e1f118c234826304b2181c06280cd08da33b436384df07d6159c9fc85dd094216a48ee84910a5e575c7874c6f819a31ba787c0b706c626fc1378ce91aaa366c61d4f09a14e424a732c4e9234a211a674c07b18cd2cee2b1864a9547137c1f644738b5211ca54fc555121608b2511d1c3167521fe2c4802490d3008400a8229110d1a063ae82a70d021fba3f3d4ef1b8117364c995d5059d11ae253846a8b3f063407c44738aca10cc2ee44358872188401a89e9086a4f5caa38b1c882f0f6c675431982b20c62080c07b020233f2014c1a70052503a18cc07b1545023e732808f288241dc787937b21221f9c214908a811f3c3c065808f0b3e173415b834904ce3e4482f88691cca00ac0a48fe90082417c122965f211e0c6495684730f1a0f2c20b4869a0be39947f492850632423a2e6c11d0b3d0c6621083188b3f3994046842120be423c7f483198876592c83b408f811e070e21d8046811f023c7c88295011a061482f8e651fd2011c0158149008226e41e58ce8811f00cc0479091056a41a40e1808b011a4a1403796132bb6422cb28907d084e21fa0e1c11d04c2023c84882b520d2472c8138239144200cc7f38309011e424415a9069047210840e18a2321161af454f83191551070e047909120d208e42ce860920ee158484785cd10d21fc46d58e64811f023c15b8f0f0386167c83b843f1c09167e7328f0f038600ccaf9907d0b3e1f9e7f4905f2c96423a2cfc4232115070e0658f0e811f3994787808f20ee10fc0e185df069e58ca0e1cf0f011e41dc4f483cb087e070c82f814900560a54131808d030a33a40208fe8811f070c82f81491e1e422c0198295011e4cec13195f30b3d023e0e1905f02923c3c8458033052a0d3c047859fa0fa167c1ee908e8b3f108c01587e70b3d3ae6310933a953f16e435e8223153d11f60d2847d2bb93ab67568eb91d2e0f647584ead9d5a0f6c1ee916c9d5b45141ef913c9d434a342bc4e9f8862023214fcdd909f90a7614f829d1f452ea65d484789cbb4ecc26394269cb33bd413644b7896e53025f3c5290a4e2f9a728ce4307ba4022720d60504cd38ceabb88049c3b06bc0b98a7a9b0f16245454483acda361a224d62f04cd0fde06b802b0ade268440d844b109648b424183f7013a11226fbcc1b24b629a2522ca4514de34f45cf4a458bda460492d8a4486570cac1948a208a2b14545f84dd18196099c9eb888683a30e140e84dc984464bccad74d9980f611e26bcd2030479358681084fc990307c4269865305c632022cac0990bda1652545c2e3151535460f7805909aa1c3c17195bf269134fe2b885249a6f001c5bf8c068e874bcc6e445779fda4294859902b21260e042bb855f0e8534b6b2b921e91df55644774d27975607c45004d25967e0b745064d0f9756280416e8b3099bb01ec1318eac983f0a542fd49aba93226ca086c10d1eb9249e1b38c4118f518de1008c0682af1bac4d54121806201ec0418120821b3ce42148f6080e3055c086810103ea307c00d8071124e18da60fc2350466235c60f4cd385424e6225cc4b91239327e31093c69927199427843cd87b60f32605c02b19d12f4e02c89b2879b0f347504b6ba35611025b0d085209245a41129166966b3edc8b5402980f600a2597ce8b21e60f7488e4b1fa47622864509414938f01ec13189c695b7016c8da8e0095571ba4a764a95939a07c45904a5789321102524ca4d145229062f6957c944710fc1114a1f97460cbc5294a1dab22309475345d5877617524ecca23178a0cec527492d8d8e1b142e9928c923b013409f48f3a96e0d62401d3cb17da4f2c40140ff81fe2a9246acbe3282a2bca458cf7d102b3004a0a8b028c3f4774ac88d0e8bab178c5b9432186422a6a18fc5d5102a0c7c30f48afa86a0c22410c6c923a62cd23ebd39f239915ee2bd84408c6735841e442158ae208522bdc8e91a4e1b2225ec4bd0af618cc33547b1a83216423cac6dd0cfd15e62bc83c68f13387470c441d85761ec203ac075083a23ca16cc0a505b11de66e886d28e0342748318fff223209e488a46ada0b240c486e822521b518e683a91472286403413c90b08c6f055c0038e6b19a62fb22d8ce0f1c2609e471445af9c823a2c73382791cb114fe76f82791e0514d657085590abe451220dc0750835141e2b385dc86fb1b241be8222883b141c20e44718abe341a237cac70b122b22072c07301ca0c1c8f041fb81ca16c203dc0cb00f604440fd8413a202056a206cae1081a45142af9142881b15642ad9146874b0e941ec83db1ca23adc75c82251cc50e9669483df1a5a3a5a16cc32b1541029619483351491028e1ee907080f7032c03d81db0146029448691da817f2dac3f4407b817e01ec0b0811727f901ee05f8161022e07ec03d82d908c605844448541163d0b6605f825f02c2045c1d281fb00f60b648cf8c9304b21a2c11189d9262242a4a898b2f286e2ad21d2c0bf02c2045c12c81fb233e324c16c8d3f074a0c3435281fb115e01ec6b343a5a84a151498a40bf817e0e9408b91db025a47240fd873909c60b6403d840c830306042388a57064a2902206c26304b20adc2b38f09056e12840be92ff27f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51484f410180de50c40bf808d08423f9ca718309052a13c425287732c62088c08081a703fe1c020d3d40d13963a0459786b709fe18a460c8f091a9216246994101852a06040d3831b020234a4112808f05e24384070c0e1173908961d282f1044a1ee48b143a5a102398c844908d0c52244a18dc181052a04047f09033209e411c894902482031624080869b1831040633a937301c2285206ec68b0e7e011c0cd96310e7e126c038819b056a0acc69192c300d200c47f394e3061250c404688fd0446040423b80dd04ae080454383ed11ca12fc16586368203116c080831b03020e9459a83210b123062190c7bf159d0c6ea8990a917c104060809513207104060c08ead074a1aec5b040dd80e20acc39f819b056a348c23b83cb2c62088c0468421258601a40188fe729c60c24a18829511fa0fb41d482670f220c6c96c8c0703ce03748548101160e2b3c60e8321131d040634d89ab130e283c080818b18010c8604c8a4481bb088c0d38223064245bc25c86bd01b912e68b78acb0a6a12e411c9007166a3f7cb308e4e8643088c34d83210972435411c902e8973547c9b591f1252a49146858b908643514cab4431b844606840d3831b0d362e74565832314d50c6e8b780dd283a1af416d869715260c8c51e40dd81ba19dc5b041a78f7e2b220d0d0a909fe1c020cdc11d00e104e609c82c8827726f450889e7230226ca080d373182d038606e86bd228e3aec80c964b22e9037675a901722e6592c8a040bfabe20c6a038c0bf1112150c66b94e30342069c0cd8d0100da1514a2088fd006201c406e88d7004e079424d8d5b123204ec24894252c2101c64448543017e538c0d088fd00e203768f7800680e302fca71819b00da23f4a2080311112150c0388d5b19ae095c46b8027123234040d38545284a0c3474c89c126f61a6c1118185250a12545a184311596136c1948bc080e3068403688fd006201c448f40bf8642044406e84950642069c070937b044622242a294411b1e33c437486e7263a2fec1658101083e4264851909f212642848148e671fd60e14314888d0ae202fa20fc41f22a208de9ca93a28203088c080869b046e107e89c8b40846f0cdc2fd410194062d0a070c0dd0642066ca2088fd0062011c13380e1020208da070d44126f622242a2832101ba011c13384b92cbe069c11181a1033606142a188fd0062125430c801d001e02bc44389190de6511ca1280e122fa27042ea841f0d36136a30cc0dd28824dec44485450642011c13384b914f5136e84e9099212641446f990968973069c11181a1033623f4018801b004201a453288871cd61be43799447263a2fec1658c07138212e426f869b0a5a2f6a06ec32102220374444863f0d1600c43e3808b00de1bfc47e8619064206840d3819b0a8a4deca20849b09b6270409e8d67109e487437882ca89b71a2c0ed822311121514a20957117f61e4460384bf09b51f1e190807f26f6069c11180dd11121514a2088fd006204446ad891d17f61a2c26dc3ed1d1e18fc412879124c90c8606e88890a8a15049bd944111fa00c467e92c3011a50c48d3806900de0c641908f7b28ae1f1c34583592aba443485484fe81bb4dec01880dd19fa4b0c0469431234e01a403794411112151426681410842150419084a51ef6515c26d87c786fa088c8e986e706a2489459e44db899a1a2c1ac955d2a2642a427f90ed1d0a00b426d4321a882359c7a9883d23c61bcc02395b108ed037626683210f8e1a2c03f9441006203744f5491d834e23f401893eb01c2359c6ad91f481bb133448185e301ba2474b2049eb80fe06840d3819b099a510447e803103ca4a5c6ad8b0b07da011c23b47c7864201fc0d084cd0062247a190c111099a00c4045806f11fa18649bd81a70d161334a20849b044622242a289eb027a12fc0708a7906422ae45b390e507da2ca2190c3210f8d29e6266944116820fb4b07432194060cdc1904a0395960c745ce49eb84461334a29939b11fe359c3e3833727d60c744f58b9f09a62e52499c0bb248e054a489c02d1a9123f69e4826310c7011c39fc43b1c0a510234dd0ff2146427435b90a08d2f2e7c16d8b4a84e71a5c13992bc8c0f2cfc131895a8bab280c2ea8b27150a0c5c58d45d58d5e29e419283311629144e0f9836d0fc61d4c05d809b18062f8c2898bfc81c305d407083088837074c0eb919a81bf037c5bf42218baa088420d45d5916e098c23493ad0ace4c541048607012230542ea91e3241e4b445aa45d5916e4fec26f85d503a613241f2886288371e4c131846908da032c03d841b03920754b06869b1266483c39f93fb09be37a4071473f982a01ec9f8441b84c611a423680cb00f617541d09353109e0fac2508dcf17f646bc12c9308844311a42d4846308364fcc5788221091a1cfa303c2630b5223f2281d31528250e862ea84890f263994065826308d2159c23690130bba4dfc38b85a9250247746b383a107ca098c2368d67288254f406680c503ca264cb16850302be1454a8a90a882bf54540af45d589121e4c45b80cb04c6137c2318c6b08d2159c9f9937f0baa0e8457384c71226132403c94268bab137c24d83ed097e31ba281d441092e0ada244c26308d2032c0628f0f0ace4dfc2ee85a900f2140c9fc84a3093a0e84a2084890baa246a281c26308d2) (ReplayFast.packedGroup 6 0x32c493423984de26fc107823918b61ad4016804107ba1f5a11cc55d137e0d941b48697184e30fc9b882391869218e02393c70ffb032c65347d1a74a310235ac9bf198e34d2305c0d501e917d60ea81770a5d166638894f88adb0ac4a2c424b88ea0e7423b424790c63b4a103c37f00860f449dc406187ba018204ec2391df900fe2af862b0056091c63f88ad0d6a1ac43f487f30fd61d8401f4061805e091a01fcc6504ba07a48648cd302d231dc31580d5040e00bc1bf8897013a0bec2ce884b007e1ff42b688ce807f00fc0308720813b19541af812701aa081c017837f0fa21f543e787c31116071c4358d39290202742b6860b0b32092c2fa48639e6206347b3483781aa3422412c62b1e0920767b2818d1e5d1de606b877890073a0c75886b91d5d1ff6993889129011f1e220845b28691ef60c68f68809f013c48d42479ad6091a3dcc5670f2b16a4310842f0bb91e1e1eb804315b51ab62ae862b0d761ab2381c42d1bd51b6624d8fa88dab1fc42e38daa8d5b192c8f9888c8d2f010401683dd1b72171ca0141a98352200a162c2c50f51190e44284be8c7308648264531a65a197426844c38aca11cc2498bb4894f17145ce447fac9a1b6213ac6d50f29089e2b783d30b21001621089b904ea11fc7ac842113720fac7af8e2507963db400281511e3d001631484a70086130c02e80050902207411385311dd5130eaf2874488ff10844dc85b9092e124c7688f651ebe3db435b855f1c4a00ac0a5847f092e3b447b684c3054e3c7a261c4971ebe3b44712814b1eda3c7c67681610cee2d0450b82af044511fe7b68ed11e1650cc31c43f1898610942138421227e3d944dc856907d63acc8b283f1138a45cc9fb8295055e157c3f3868b1f9a422486c802b029618e433b85c913690fc62618427084a44fc21089b907d616e466483f122e6088c35c847e8c730354315941e88ff45cc8b28eb31f9a052c86c8ced02c219dc50b43f1884e109489f84211d6626e41f2914f00860fac8b283cb092e45cc8b0855f0d7218a425383f110fa55bc32182a518250fc64d0881b075e0fc423f4637819600c2319c2b5234d130e7a884c3226210a48ac46198c3a11e2261c4210c323f1c8ac915d0d6e125c8aa849922ae26e401883e51d52452425384c302a2430a261c07b0b72284450491d30985186621085b901e218648ac89b907d63aa48ab814b22ba1adc3178161142118beaed94408c33032c9e9441b83aa106a18cc8fd063113be2778d98882f00b420b460d81663962263c017098d122e2a5848a8bf701ec38145af91fa1e1a0cdc19b086b032c21a4577815a56c22a1c38313e108b62ff822c80e7098c0394535932e128a179c5a72b4d0b0617982c089ef0ad496944dba7ce25c225fc3632ce9122e2a2848a811310a404444bb946e26421d8c7fd076112e60e6924b16150c7618e922680e7159c61284b900e609647de926b2c8e46cc03d843927e2128a25cc5ab275e12e412c926b293e4fa47ed44b984b2219a039c25900e511961a894c6846712c4319407380e63f6a053d32309e101ce039926b0d42211c2d58233002a029a039c07308d2591a09ecd851e39029e1a292b080e703342d58def00f613c4053926b046601cc00a91ed2702079425a84a1187a0acc9f440a783ee3f6c053930b236249aa053c4b9014e01ec7ed938103ee16ac23286c5275e079409e848909e2094c41b44b99fb6029c03d938103ee16ac23293af068e07946ab8a230976094c8c2446583ee16ac0659136888f1764048928c8643108c2234271954a2b2c6968a9a828b07d455d410182023f2c23281451f7e0c847eb85611c763e047ea82711f4511960a28fbf005a38ea080c1451f7e0c847eb810108c9126e01980cb00e111967c081451f7e0c847eb84cd1c763f54020802d0ac236ac1ee85710fd232b4a0188ed1bc61ed430681ef29b247321d2c3d127c62b7c43b4321828a066c76a431b887a11e2184c03b07d6577a138c3df265646d467542258ad206420a2ced51faa38ec21d856928821f9c0a289b91f4606446768fcb02a2283a0d3c2bb011d066e0198eb92c6610f42b38465008e5314b178dd082ff01bc0198722828b15a40c88fcb0cf63e8a080c4291fa103860ea81cd0355012eb2f804b1de9037618e88ba80e301bcb2a403191fa00c403882b30336538c7f392c3286201a403780dd0632038427484e11d320514b188100828b15e4b29871b0c6d0406a238e9908b216dc592820b0dad03860cd92c300de50c401888fd01ba0c6424a817f09320234210805f00e20acc15a8fe729c60c2443181010796018c11183e9052a05140d38d2915c20e4c3f7886d044a09c487080e1209d09c63158b3b0d72574a112c3a5011d069e0d38639044a023c82990710cea13fa112c2250c561ae42bb867506410896859904301c30bc407041a795c20e4c3f4881b044a069c18d80e104e20bc472a431b8d5a433c31790c684e30384b2582f11fc5069e1c987ef10da18ac0d3864a844b0e4c3f687b7011e0894841902320fe41ec11c86b904e108961c987ef10da18a4ab781a78f7a1a6a0a2c7011fba13fc7848ae107261fa40a285af005a3fec0d3856f044a0c6c047906703a2407218dc207275508967fe964b2131069e87b906109ee43d20a2d0fb200244746b98e8720ca)) (q (ReplayFast.packedGroup 6 0x6446448c9d1946108c65485290ce60f6426b883119c9186e30d94c486431ee40dd8c90831b1fb43dc81bb031a064211ac5670c424dfa0c6cca90a56149c6448c91064210843ae8ca30fd21fbc8649041108a100c1fe83fb0a3a31c402f8597031a08d464182ef05fa334c63a4321929a1fbc1908ca2929b188442285df0d5e146c65144dd87d212c426e47ed887226e20ddc0cb0375146e29384230a3506ee31087ed0b7258cc99d86e30a4e06ec0e286db24c6303c58889828fdb00ccaf944d9890a253218dc621063506460c88e09033632d20c8c1910fda370c46d844d09b20fa4afd945716b513660c887ed1b86113426c852b179d1fb626c8a7f1b3a15842128643196a201c3f693c3019600c40804a7f83220f940eb8cb489b30f2c7018cb503ae36741ee8c62832336c40c88e0307ae318a0c8cc630a5614a402183af0ff2201c65a81910c86126c6e14191996a14ac2948043075e1fec4198d9d0ad206446f684d902a2357a433c52b0a52010c1e883ae8c871094af342c5858a18b22a7c2310c86219c2a4854f02624ffa53ccdc52a312996a8c85de94ab44049fa81b0943328645418b330b922d12523cced13710c6e065831a835b05d419f81ac948b13f4a6f8d0a947b07ccab943cd9d1e28f41ec83cc947b28f41ea83d31d2528f67469126946f003c1e146898cb21a22517d6230a71288e0fa8f788eeb05ac3ba4a158bd648a2501c217047520de8718fa120ba39dc86f883721a927c67078e291c1a389470981e31c2927ae77f8ec11e3e20dc79149dd9e363b347af8f631dce078c78349d59ed60f7c7b049c584ce252e301825483db28840f681eb129517d607980d2834306842fa44478342111a4cbc1a1132d00a60d0802888fb068423e49bf834234da4c8c1a11d4112de0d084b68e8706843a1492d834224b20d4c1a1035115e60d0857881cb068407241fb834207ea4bac1a115a525c60d0949092bb0684a0d4959834247524aac1a114fd14d60d0853490b3068442c4415834210520c1c1a10305249e0d08dae923b0684b0642f383420bca489c1a126f124160d095dc8b5b06842d648fd83424612472c1a1251923760d0919a912f06846e540c78342031a449c1a11a8d22160d091be89ef068427b452f834214ba007c1a1001d21de0d08c3c90d70684615486783422fb2431c1a117d521560d08ac4906b068453247f783421fda31ac1a10c6900260d0800881d7068407547fd8342224a3ebc1a11209001e0d080068ddb068437641e5834207923e8c2b506f51f0655a8a55170e2f744ba8d3d15d91ec614c808e8b674dc42d940b583422f3401080b48f2725645968a2f162e34f456846fd83de495a37bc1031702008a377c14901a51b660568a7a86e30dc45f746b583de1f02143c017050e559226ec44d11b913268d0861908b1089e01a807081a738bc2648fb11f5e15640698fa50d6a26e41e58f9307d60f947d58f4f1f4e19ec113885f106a137235ac0d31f4a10ec76145118ce60402069ce2f0a223b0c2648fb10d6a3ebc7ba80d31f251ad6a2786d88a230f747d744c983363b0a1b3c2dd15410d9622f8d1c813b02747b7427584ea1afa1b1c2e11d3907760f7918f25e9073e1b08854834f19d408041a1834e00ec2b4820d039e31ec0d081a703af15a46e041cf8342069c2b48dc106ca073c0eb836303ba14440d081a700761bdc37795df0d9107760d081a7039e07744ae8367274a0d8c6208b5f06ca54f446484c90f26291a264c1a1034e26e401d89bf040635d461f857107be2d24aef842d092612646b782471aca35a42928d7c886f34bc6ff43698c564b12137ca531a86267a107c43713ba281a0d0c20f0dfa069c1f281dd07d613245a495c91bba069c1f581a11a0a57241378313041e1bf41f281dd09922d241b2836906c61ad461191f126d649d43a6879b047608645cd46b5834e26fc35a81a10ad200ec10682af27ee0facae4826f041e1bf41f281dd09922d2413180cb2736547c63985c71bf6356466f81e31c0d1ad60d381a103ae10e43108c9f0912177a0d0c1a707d6075c0d084390c42177c1d08c9e8343069c37e86ef29620fac1e5826f034e15a401d820d0dee1bbc36581a1056e30c424e41a1834e1bdc1b281d706c60acc24b811d0a1a291c0d0426f841e1bf40d383e503ba0fac26494531691083e0d383eb2709069e0d3820f18a908e62ae92ba841f069c11c836706c6011c61d93c700f609bc616820f137e0abc63081e3186d09be1b38363056a083e9d289c0834f08e402393c704de083c3fe807b016e26fc020802d06ce0d8c1ee87b100b619b43a087490f6a1fcc8e681a71382032c63d41a7937e0ad435a81a71ab91ad663f867519850bc64e0807b12a908e611c82f119de309a178c26f0472011c9e380b700f61ad49c0837f137e080c016804105e2355468683dd2752086c02d820f18f61d0469088fd27761c82178c26f04724e0402393c7016e01ec4df80411b26083c65388fd05e11ec6020802d0aba15c41ee87b085e326fc1b283671aea0bc468c46b586ce0d8c35a87d70fa23552178ccd91a62052415d82f113a91f5e6cd89be8d6b0d9c1b187d684730d9c1b18863008e4f1c05b807b04721ad43ebc7d118751ad603d80b7137e15c4137855d06c600b402083dd00b61d2443085910cda) (q (ReplayFast.packedGroup 6 0xf2c288431b863610d47ca8f9f0bd23e84288cf9d0852158408083930fd21fcc3f587b50e921cdc2888e2c8bd30f747164511ac76210221ac1d7006a3e647cf8f9d07ca0fac71681611f2e3e6c345851126de129421a8fa1084e17a2288c511086a3e82288cf9f0ab20fac7cd83e51f2e38b44d088570a22380201ac06f087600d439148419f3e3dcc02092ad239a322c02d805d0ce607bc04c81271265119e2338a46835b07e40d648338c560a8445640bf817e2df4417c331062e0b8c5cf42d185a226a233fc0810cfe17462e883ae8cff0204676867f034320bc1a781f701021c4cadc8e99288e56bca2093f926f612840d095aa905f0eb4040467f88f219fc2ec85d32b26020233fc3af010116bea208046810302044178833069e56a445b92d1121e01fca9e4081ac5e02041a7849e81030204417962f0cfe099ca6388b725a20b3c6ea81cb03b645fc2d7962081030204aed8833ac5e127a040c263105e11b4039929d10660d3c42080170102046c14895c70ee6124460a925c908320bc419834f256120ce45b92d1106307dc94b95231c3a06c2417d62f13820d3c11187b7833654f231dc34f2c5e088ca9e811d056e3a6c251849d0c7615a4065843f250a3902370c34f0cff1884111461182d2086468841e983d20b84a4b45cb8b8a32ea13ac7090b96222c13a867f113a1b849f245cb8e1221cc44d86108a7b1b9c1bc830c824307f495940c98abe1adc2c6885d10b621b43db85cb0a7a35dc32240c3824203240618006903f2a944778a748d0b07cc689407184c61a140e1868b00e2011a264c7e5082501c601a83eb00e2022c03484c8901329f41b3c367135d1bfe3878a3c8d0b1bfc40480471b821504342931e90130f940234807838657e237fc1c304c61bfc27484e1078e15046e0804687b3201c1ed83d91d6d201e8a183df1d290f5670d8f4707aa38923fdcf1307b23c7a3fcc3f122351e064f589f08eff251cb0e89888ee3102c5da476facbe0d9239fc6f924491cce4d1899905be2652371d293059d1b6e8368474839f04448e240038006073a35ac0030d6900fe001803e8ca3000c48a42c180060b02321c00319e9159600192a08a57000c3b84529800634aa293c003230d147e001932681a3000c068451d8006233a28dc00326bd137600192fa89b3000c42944d780061e020e3c003038d11f600187328847000c3bf44138006228a201c00310a10ff60fa841287671a846a943af8e263d321d6ce99108d071603d89b2837f4a7c0df88648377067c23e419187ca37020c6c6230dd9000e1d68003195e06ec0c8818d192e124c64e8ca30ca2324446d8c8d038a32a20c6c1910a4e0eb41d78c690da6207c40383b3037606344dc43b380060eb465781bb084210b4af38c90875f000c1d68caf037606441d78c970c521264af78c9d1946206c35b887d17a232a20c6c3ad195206ec0c883e507d632740c68c28875b06ec21d8deb000606441d68de71bb6194424d8db2875b0ecc1fe81bb075a0f940eb43ad83220eb433983df1066217464581c519f10ff60c883b3038a311c0dd80030322236c6288c490ca231721d9c3fd0376000c0c88dfd19b637846f886511b76236c6d48c570a52052c1ea83b308050ff606583fc831b11ec1ef818c875b14a41d644038a5614a4af043fd8e7e06ea1d7c4970377190c28d851f005a1364018851f0c8600b426c851b0006064429386db0ede0ff42b2904110361b8caf783af084210c40dd875d1b7e37d43f78403108a347c28e818529c50ebe26c8003032214ac29383af09ae379c6e984dd096236fc211840307f62f9c68f85972be90ebe0018df51bb6371c1d784dd1b6d1dbe28f86430fd222346f886430a3e00b4001819109ae37f2371c0030322369426b8dac8db7000c0c88cd509ae338228fc51b000606442938c891b2e362c35b86511b061b6c420851f030a3a7a36dcc890a3600c40c8881b2bde36244d08c890006365c6c586511b0610c432186db1b02137425146db8a5648b46c846438c86310a328c4272bc5190e62880030322194401786428ca330a428d8031185d190e26b8c5c8a37146c0658c288a37146c32144d78ac6135a28dc02d0a35190e0658c888acb0f44433899b18fd06ee0c88563100a1fbc42283af2bda371c6db8da50376376a28dc0cb09b306442b18003195e328c26bc4291c6657b21fec5292462052c1ed940a875f190c3b79476875b19cc1ef84d6864310b44dc41c58a520f4c19041bb896211345ad418d8a5614a40c687fb03760ebc6d441bb8a5219cc1d684d72bd6368a0c6c5290ca220ccaf784d70ce63732001c1910376000c1fe818d0c4207142b183cb0a5231f426c83e91952323491c8c2889b314a42b39647193a177463886770b52135c648882f2082100a0e2c5b90dc614ac29381c50db610bc233846908b62ff45ff8b5b12fa572c26c8a5c87fb000c1f5856500060f2c0dd819107ca146c3ca83fc8a370f941e58c8d0a5614a428d83ad075f0ebc0218c568a3710e43fd87f91066201c201851b27be08d468d451b846a345a1fec5291b76367c6d983218ce635041d640038fda000c0c6c1bb1911000e4188321031a06ec0c88c691946000c3f4881b2bde125464b40038846158c2958527100a000c9fc83fd1906202435d88450a3520c619087ed0376) (ReplayFast.packedGroup 6 0xf5494342d9830a0b62072c1c901c908ce16381e4844f5694abe41dd8d3e3312068c0592cce07040ee409fa722223a012c5ed03e21dac01287e307a615d2046c6b721c100fe6f5808d2882098455c8bab007e0c4c197953d14b100fe4dc809f073e291c068825b04c22ae42308227273602348fa89db007e085c5d58d2704c6258c1b64227a31203f2046d4410ad200ec1cf826104b6027c1318a4701a237ac04693cd044e1b8455c861d0c4608cc4ed94752baa21949cd86fb055e2de4aa790368467098c11393d7007626e404f8deb0c3a08cca20808d0dc24f342b48261073e349c12d8a4701a203f49cd8bab0cc219c4a3f928b0bee1aa454c836d0fc61d4c2528c130a2628b2252c97b25ce2bda1cfc39f137103466f580d113711206010806d110d0aae1b485e906363b6c5108ab114ea2b245478f1904063c7c4a7838501ae18a42c3866f0c9621f440d884b055612042f8816b0cf109ee1af8dc10f56098c27884a518ce0da418d8a21156229d4564895113662a3c13d894f02d21ad22eec16113ba4cb42d1cc6700210b7e50d8a1705be274a032c5dd0b46052c03245a3829217722b7cb231436273c16f8a12880347643318bfa8727278c905957a8707101c23c425d93460b74527423388b611842318b1c840f1c4c6e286ec840b007c55240cf9efa1f3430840679fe642ca008c03f04363c4c7918563002203f42b387952b8a128c03387ef10da4c5477f80cf052a4ff2067cf131e46158c5b1936480cf3c4c3fd8392802300fc10d87b91e3a3c8c78980110636159c44493f71c2a4c5478f82951e221ab477f40119c2a3c4c78e8f171de63c8cae2875d0fd2410462f8f1900ce168c1ff8443080213cc4d0802f0ac60814310801126ba5644119912d1e2a3c7c2b78207019e4db2008cf131e3a3c5c7798f232b8a1d743f4904118be3c6403385a3080213cc3f7886d0fe631e435790e70706194477f801104b9194615793fb28ea06ca1c1c75d0fde21140788f1d027a148a15fc713132d086e31080d988721fb46f5815e807f50dc01f8f1328820da414a82af056a38546f589eb01f900fe70a8f1f1e4215841bf8ef30b3a081401683dd007e3b047918edb0ae2010434b8383072e21549568eff043618ac15f884b258a1d0406c865100b900fe01f8f22872f0f7401685610f1a1ed43f88857072e171c62c438387ba15848e6823f0daa1e3201fcf1f07ba22347798f21286e0c4c63f87e9007e3bfc1c18eda807f0a8401f488d9e4250dc1898295055e3c8c01f8efe90ab2eec15c91cd1db50e0e3da8571239a074415c81b31e310da6a1b9441085a0abc15a8edb1e460c6c1018f211c2a3c7c78b8ef31dfe555c2af802b0706019c06a83688feb3c8435b8f1c8f5710b48d0472baa7a510210ad58903fe162427f400ba1921ed415d8c3300160852390c6f9097a116238ec01526cd0c3601b816080730c340fe837b0e3a00e2118c4770e4211e201cc1fd02c604bc12b8161101e3dec8cf86eb00f600e48a583c70a9200c401b8bbb123e14f423c8231242500e67e2816100f60f3401c847708f2247c390c40908b10c36a6e8cd1101e095c2b992650fea0c340fe837b0dd61b9c38e807b03a6076c187807711710c367bd81fd06f61b9c37492250fea074c096830d288a224a31fcba51119173e26b87ab04990e060548a4c85470a94151810081fb39c4032d0d300ca3fc2068c62102bd0196068806521aa066c78d40d1a17e126c78d406587020e0c2ac85710082080c07e90ab005a0f746d594fd1bc623b43f480b703de1ed410a92ad024e026478d86510062019418d80d10e4103f607e8f1a87033c6c21290ab01fb434c2ac85b90c7e10ec6e0819110aa42d401892850702010c18d902f005608141138c6d011a510485f805f02e6061414a80fd01aa415c868862f0e56435c15784270d6e426c5d885cf062e2af242ac0cb1e3506760ce81a303c91e06a5b81b08db71c3c3858c1c8c77284c5ee80591315177672b814d1cbd167e2cf86bb1dad041e08381aa88e71bb41808854818f031c0d289268777236c7aa43a185625092156c7811e350206345825902be11a42ef80cb0ace17742d4825f275a01ec04095c518ce0ab4b15801302724ac41578220855b01ec12f82ad2b8902060af846308d2177c2b383a108e601ec12f85dd0b5201cc31d81b122f6382c0408f1b27360eec53d463b80f62ae42dc8a591a4e2fbc5d5832f24922bbcabe4473a7f2128a1d0c3ed02bf159c23983e5087237bcb2385df0b4e510401d868b29de331431d86db01960e840e98b7323c632c446788b704420b3c15b8497115a057a467c68b055e28d44568c671e3922b628a8c6716c51b6ea208def0b4e10e42ef8cc507ca11cc36d4333866655f2451c9d9154d219e0158e1690cb5754165407d80fa01b403489c490b705d4395485380560aec0a480d50ead0b9667e82e5110d1d5e07d875710a31ed48648a9d25ed0bee0b481c70faa0bea1afc35f06b60d745a3477d83aa23d2355c35728ba1aac96b877c908f15c406448418ce60fc499745e99cf217a40eb8f228f5f032c7f345e986360fac86b814b07ca42f402190dd079600ac4dd87450da2510414a80fb0b3e03548518511855e023a18dc31b1d81104e3d78412886b1a2c996431b886a3e5418d819b1f42)))) (q (q (ReplayFast.packedGroup 6 0x30420c6c4790c3206321e7c3d1079e398a1e8c3d107ba41e226bd18113cd06ce0d988a728ea558a14bc385052e18c406d8c5289130aec42887b288ab10c422c404583e225dc02240658c420192166d2bf0fba1e6c1979190844302f43a884d682bf2a9490f8aca826b05a434a864281d73e14763408188d201cc03d82630bbe032c231815f04be02040d081f700222ae4ae2901b091206ba040c2630bbe02041f484df019633b40398525026a1b1c24481c903a6075411082cd105a14bc07587fd009d0b3613185df010201ec67680cb0a4a319c09a848903a611b40af84a10ada0b22110c07b0a46529a09ac2630bbe020403d8ced01961494633815f09be11b403988b704420b340e981350f72477422a8491006e1282292c26302be118c2ef807300222ae451095c520362bc424484950279148e03d80cb0a27127c00844d9861e55e475344bb8036355c02544ad833a0572219c7b92b890f9e60b807b04c62ef41d3c2e31419070e45b91d3074e01ec12f81c304c61be4633866712e20f9c4f683c687cf159c3ca966a874f097c174c07b093d074603d825f1381070e334825f19d1053603d8263269503e62b4803b01f20832002c0051ed503e607c8ed11eda074424c8f5e81f33c7c14a80f101f23c2c0e1814d1ebd070e71280f91e163db431580d51e3e0a54015814905d20f2c1f381c300863d1a174c56900760e9c2498f651eb203ec3bc875f09ea220c7a8880d08663daa0e1c02b01aa37e207cc569055e3db47128eeb00823c7c0a48f2f052a00ec7b2881d0d7603e4605875b0796210c1d384210a45053676880d5029a3894775802b0385074678f867705d23b440a682951c4a3bac0e88f2f0b3e3d92174c2b31e163c7c33b82951c4a3bac0a882bb05d2125c3e48f5921921c9a255c82929a2305223fc5191339119e276816088bb197438d95b6880313ac8cf43e186ee099a1eac29d1d490eee2b3891286fb284cb1b89b4811704040a48eba80e301c4045964b0a250c860b5852a8557487c41c921884f71e6c11d427991161362130c11107f9096e4158753095a07040db80ba848712ac711423f88ea11dc21d83ec83cf10041674191889a1102087d32f22de03f2045cedf1dde3af41d58ed880e338647148e131c1a19d44194065807e1824130804704b616bc032808b032201c415a82af021e0f2c2d8827b0ab2079c155867504f23af4683938d1dca124c773410f852a18244f8810f09261a2ca6e8b0913ba19ec1ef89fe821f043c7778ebd13c23b92087c571021e19d432486291049043e0478f5b0576593c8e64071807e1cac038842b1c2d01c6304803f0412064411f820b021e090c4dc84210e5601c433687190d161b5c34395b90cb6124c22e877107820c841eb8f451dc2211c7a54321abd207fc79640718e560df403895e90dde0c82038c72b07be01c4a6e8b0909763caa038c3d70ab21cac4dc849300e236d479980d31a0e3ca2038d52111464bfc33a807102023d6c7b487bd07761af429d42438e563b4c7138f31029212ec6108d031145043e105803f0c12032424c810f1c4e2754121410f87aa090c1ef8f63021e3caa1eace17021e38a211fc03f0c12119c11f8e271c2e38a40878e171c5219d40d888a2847f0f2c105824304f615641be823f0642052416d82d70202034c35c8bc4864315642c7802b0202034c33a86b906410df67778edd1d7a19d435c81490643228c6598a1685573b6475f81490056163a13dced31dda0524015858f0ab63dba121d315240e15640f3810f1dba09e4780410f8cea1ae40878acf178a20bc16b930f16e9079e777808f057608fa087c6750d72228c0878a16832300fc7128eeb03a2064479741d1852a0ad41578ed110a63c2a0e1c2bb0ead0646395842a81931264345408b8b5e082c104825b008e00fc3048f1f1db615c4101808b1e463c5c78f8f211e3a4744064852516c6124c78c408b852a01dc77983211e463c7c2b88f210ab20f2c62c885710ba07444368f1909261fd45b1853680cb16bc12d804704c20192038cccb1e8d019601f806508421c543578295071e082c13183af0d920e74370837d0446474c4b488210d221a84182845d06260abc2b583a92cda1774266849304f6468c8e48a3703ce0aac6a2807120de4c0c6a6959914e101c635782630c122f64038898715f602ea038c74f0e9a20043cd83e1048608ec2ac859d19561632032c715041626e41f28820807f16bc40386e10336098c01981c3011601bc9e685af00e2201ca548031008e15a41ea803f00ca319caea9621059d0196157886518cd00fe0e1804713720f2c2d7803f1bd6098c019808b00de201c0c282950062182418d80fd03220abc2f488370abe21041f8853310be21743af886d01f24d9403241918b5e070c0238deb01fa098c019861d0ad2064412d83d50c464f349eb8071100e52a4018847f0aea4aa49db457590c60ada23fd475261e4daca2991f12a02026423f9291173914fea8488ae8a273d0429f8f3c80170a6c005408184c60202097c12f02b511863788460853b0a8c14e40758b5a01d2240c01509010a1e38886da82bf0fac0af402180420a1a20dc1c9083503960ea80e487ef0e141fb44b78cda319a223c5d3088d12961b5959e85e7169417944618dd212da1eac20b0fcd0f4e2ec892c873f) (q (ReplayFast.packedGroup 6 0x68412f81b5819607140fb843500f6098c5068a1113e6279c12c81b5137910d61a191ac835306a40fb825f0196004412c839f01fa10d434588d2886b06a412f80cb04b20e7c07e800500f611a421a8433140110d670a814b023a0c6a1cfc26300222b1c002807b14ea26cc1cf808108c611a455c947b07de2a9455f87d30ed50e7e0088a75000a2ac418283a904c62b1c2f6807b099a26cc552876b03e21774ab387e306b6059440b845f0b1d06a603980cb1e4200140398259073e06a41a185b30b6106a606581f703510e7e06581f7069e06a608e81a886bf0c5c5254079990a01e21adc35b2aea01ec41680cd06be541c06582650e26133413186ed2b7222dc189834504b2082c4ae83af0b72020453c87952cd60ea41b8801106d220fc1cf871124090e7e5a98bb7246a1e8c8c843718196001403d8ab91f1657121b4c263158e3374008435f8e260d3c366835b8de25462182c52d00222ac2156c87b0fca48345d1427781e2031412f8313033a048c1b8400586d21264156827706d20014249843b085a10e422f807b157e26cc12f8259154a29d41ad81f101420c1409181d32202142c5108ac302d624d423e8acb0fb6088c189920a860b001422f8277157e11a412c8a75014201ec4d9825f154a07c406680c503ca059c18283a92cda48ec547851f10310c1613b800508d2033406281e504be15a401d820d06d210e403d839f16e617442418cb1056e28841348270855b184413bc369000a11a424985690076133421d842d0872117c03d8263041a10d410b825f018a033412c82770c5e088c8e98cff075e4f641a29507055e0c1446e86ed09e22e9c3b981230e0a0d7c34c8c671eee0ab460b8b01181e2db432a8bff0be6028427d9548855b0ab41ba87db204222c2156cbbf0b123c7a13bc259086a097c10b836909921384156800508be11a4131866904ee17146068bdb160a2284b31427784c6001422f82ad0cd20da4266846900f628345eb8bbd1832302458081f1127604a405082770fb5132612c843504be085c1b4800508d20ab422f807b04c613c4a3a86670bd21984334866f141a2ef460b8c1916da2c040f8835b12760a1c32a86b10be61322337c5c50bd628445e08c1b03e221fa334cbff0b8a300a333c64d055919767678ec91a7e3b2a21ac25f000a10e421d842d0ad200ec2e6801106d201ec21a8005087210ec216856900761734008836908d20ab403d84f1075e193221ac4e118cd0e7e8e983af29490da612f8369073e03f4002846900f610d21b4c39f01fa0ab4002843b0872117c234807b06d2085c12c86610cba17143348667140a26f45089415075e18bc7be826f0fb61662333c0fd09aa199a334c9ef075e2f0232ec65d01f9199e3b587db1efa1a2c40a466180f6098c4fe8ba315d62f5c5e793070ed51976345814c8c9b01ec66e85c521d50e7e12f839f00f61a2c633439f8d16097c1cf4483800a00ec65e439f800a11a403d8057000a11a422f966d08760e7a235c07b00ad0ab6002843908be11a403d82ad08d6120c12f8ce92cda4b048a68056890711ac156800508be11a403d84f10926120c12f8c6688d71a2c235800508720eba235c49904be11ac12c800508761e040d883131b420ab422f807b0276337432f8a548277182419981f102750cce52083328c132a945e08ae523022dea235c46b04be01eca83826304b2299c2158a4888d7097c002843b085a10e4123825906aa483c002843b0872389c12f82ad00f61824ac5846b13e51826002843b0872091c189846904c618245eb924915d51826002843b0872091c189825f055a117c23494732cda33749248a1515f111ae0a48fce855b001421d84391e41001605b89b901020fac1f28005055a043c32690df1cee42ec871855b08d61e1c866802b0c1119364dc83eb01020ab4087868b000a01ec12f82590c9a37a4633464d80f6098ca8f950126d6514c6eb8a4106260ca419888ff0c9619fc9498c672926473a156c2ad0b63098c0b242ad93720fac2d880810446032c12f8de9148e15a4a2093f7052a0abc67482ac8b63291c002807b04c616c2325c64d142116c62d8939a800b26e41f5808101963d8432589b907d61a2c5f8864b019626e41f5868b07ca02042b48263016e3d8c7a180051c42157c3c389f5159a19469fb82228c9726e41f580cb01fa4be406580f88c932eb457a8be517ea07c49804643819610ca1f8c3f11ed506de1318ac704be01ec2348205036e17c2318cd3b00210c0e18191aa86e301ec1318a011a4e054c3b387df06e22eaa102c263158e08144d9462388820e2c8fe461d889a295a30cc1110cfd185e24a868a8c23098c56345bd8c56002c2de4609892e0c6a303c6230e3d17de590860714822b522faca4d01e62c822f8cab1154a1776aa990211591070e03d89c103860b2a219c4330d9d16d60318222880f101c22c438b8b6a0e2a12ec92b0e660b8412e45b18b62547a2e8c1d303aa28fa2d8c5c728a516be0ce804d14f516b634f92d68b3f032ca3d4501940a283c2f5870d0c2d13d604c867885570aac28084f524cd167605886d901c1163e91d8abe8aeb483c90e8350847315c411c456b867217d229dc8491c6d14ce2e88e99075e511c103847887130e240d5409d813a3cca295d17906a914962fe89408a4707f458643d18d86) (ReplayFast.packedGroup 6 0x17b412c89bc83672aa416e89b6829b009412f81c505ba2a9209dc0cb0d9d0466114874281031d641968e1080e7032c12f80810046001403d8567256222243dc8017023223cc36284a3094215d409d8073288e0afa039c0cb00e60204011800500f6074427884b1060904eea3a826509e104660118567111201cc040800500f60464a3a84a3094213c40d996528233008c2b38889000a269c01192b10026159c44480cb04b2097c04085b9000a0f544e3813b08be04641e18f348277032c12c825f010216e4011800500f6098c2dd873b075a070c21941198196001425184a109623cd2012c0050c85008e08c825f004604ec002807b06b6085c03980250556133499689ef029a09bc79b832f241a1f6c3ee87e10f9a1e6c43a82ad144e204c22f833309aa16242804333a8ae088c6088345244e2e6a156c02502320aac0a6807b265a097c4f7813b04de0cbc90687e110ea0d6c10b805704b22bac33085ed08be4e0c40942ab8232098c1558bd705560dc41cf835b042e046409d825f143e2e8c52982ad04b22bac33085ed08be4e0c5e342ab86e20e7c012835b042e046409d807b04be541c155825900f6098c21a85ed06662efc4f994b90b125514439888b01fa5204278947516a50cce13184a52ace1f6c81085c71efa205422f8bf085570dc4012835b00e6085c09d807b04be541c131825900ee0aac22f833317dd0dc6012825f06e209641f3835b074e46ac1cf802500e6085c08c813b04be4dc403d95072a2a10d42f6846b177e1324aa283f110de46247be845f282a2eca235c5ed00f61c44abe88ef13c6171c2c487db23123df422f8814886b2c0c5728d8713790f9e012811900f6097c02b43a780460d141ad807304450e7e0128119027601ec12f846a86e3098c1f3435b823204ec03d825f2a0e008c131839f074e2b1c24184350046097c416835b04ca159c8d28795040e0dc2241c4cd265a14c49a643a781960044012813b00f6097c01183a718ce17e4a8a43a7873e032c00880250b72096408c813b00f6097ca83826309060e9c5de84c980ae16245df43a780f6015c1d38a4129050e9e03d8263074d120e1cf80cb002200942dc813b00f6097ca8382630992120c1d3c3a7182d132612f8263177a0e7c0658011004a16e412c807b04be008c30988710f36319c57285f916f608641204483aab2184a1cfc023073e0d6c8e9934c873f0e7c08c813b00f6097ca83826309062b1c9968c410be1120e1cf80cb00f6097c2d1439f8196046412f80230276001403d8265073e117cb3692c10906004479a8056890701ec235d50704c610d4563439f804609940668119027601ec12f950704c60e7c56388d3086b54dc2f8439f8196004408c91a100f6097c002820b041251d42e684f1089a0f342354333800a5912155cb0117fe2ef4a0a8f830949046612c80cb04be0014040846908c604ec03d8263004a04641558ce9073e085c03b859f157229645008649175623547c192be85570204011822323a64cc208cc00500460204105865109450096011835b0d15008e12f8263004a306409d8a6700f6541c5638bbd02322ffc49d87db1efa008c10b94150869008e09d807b2a0e008c215802504c62b1c60c8a67177a24ec3f187d90556303c3ed87cd06662e649a0843584b22c02199c52b27d5046649d87dd0f36098c22f8da717dd009609d842b004601eca83802508be04645528bc10e1206d430a81f7a4b221c20dac5ed035309645724119aafa290436f825909f62bcc5828a290a32172a012c13b0856008c03d9507023211a40af8a4d154a2f045d98bab0e1217ac30a802510e1046609d842b004601eca83815f149a2f045d18bb313e61c242f5861510f221ec40b825902322b9405092892cc60fbc5db949b16a6147c0b5920f1771057e12c8332804b1e6c6d3402384c6059423481a900464cd455840238352098c0b2845f08d204ec2158259000a0094b36815f0cd217145358b0517824afc3f18023102e0d54b31949b1819057e2158a2114ea057c55f87e3102e008cb31835529362b02012c1a904c6059422f813b0856096403d9507016e17440da8a2114ea057c55289b3151e2b2c55f881f0fbe1f8c01281270b8216243b388170bce50043c3923a836b17440d4826302ca117c2348259027601eca8380050cd217145358b0514222f045b880c5019a1664012812701fa14b43f1932102ce225a0d4c26302ca117c12c813b158e2c0460c8a6717fe2ef490f8cf30fc62e6440b928907de4adc9078c0e827707dc002807b04c606a40d0825f019606d42dc808100e6177c22f843504b204645638cdd16022e645eb966d0432236208cc07b04c6132408c813a836b01ec0d481a104be06d424180cb2a7916ce03d846908be59b4a86448386860c4c24180cb04be01ec0d481a1000a098c2d8845f08820fbc12c85dd0b66132453a8abf03e21f4c4f145dd8b66132433481f113c61f8c40b9289272e171458045d180f619347c545b389921c2c3888c188907120c065825f00f606a40d081f704c610d412c84c903e20b8c08c85b3148233744a28c168b6706a4241826300f6068412f81f7019610d412c84c905ae0b8c0028b0315ba04748808fc30942571c56c858f89c24fea27dc263158e290453a4119a12a0cc408c44c98c122ef2241c07b0352))) (q (ReplayFast.packedGroup 6 0xfc4dc8deb23ee0712102c49b1cfe109c742403f9cf6089c0178e67000a00c40698205007e3a2c33a8bf50d1e1a02113c02f1cce001401880d3084210ec7428e7b1d1619d435b8680840b001401880d3040a066e0cd8e88840b399c745868b044a39ec3368e850d6e10a434041d180ca2f5a0e2c0eb1401070e3108ac683730f3c839906b07ae396a0dbc347044506d6002847881f718844a040879d263eec839900b0292021a046c8df12350226a2f8ff4810f0354244405f811a437a017d09f00be43bc017911c80bf017c04383092235021e02f8e87010e034c249911d0112442202fc08701a63a1c0a4816100be086c88d81d70362445440e911d04461adc4d2405f810e05841ce8f2f010e034c743814900be2802043c005010d022684f802b01ae18a4153814901f61d7c441880d2229021e0188f2e805f3cbc017805f8336126c3fc402f800a3cbc01880d3005e00cc6b9875d0fd21fcc3f790410ec221b40cd849b2236440c2cd81b5001a0ffc3bd91150d6e02246a484f90a6e17ac313870d0a4d0036006805f1016021a0dac2a7213d06a63dd9602834307f42a741978d362b2a0afd1e3243a50c2012c0251165015e1b085ce804b175c012820b1872015a012c5d711be08b4012814d92360acc09c40258bae08b42ff88df041202dc48d8137110e4c3409c8d5704d24a4c02b8ba3169a009209dc20b056658fa09bc9ed1235033628c8f6681970c54a7d83dd224903061579428816f082448b4083887a3cd2040c01d026e0f1a03dc37910d501ce30c83fd0cfd00965ed8a531a5a2e12011c169038d0086251858f0941001600280b7010600945f880231662098c040807b04be349c25287db1efa1f7c3b38ab900e6280401082230196296407988c706362fa40608011042e508c3b9895f1026118c12c88d48197008c0028083004a2cc4131808100f6097c69380b7094a1f6c3e68ab900420d1c0658b8b0022085c8d5831d2bf9020e010825f00e6008c03d867f01061c4c6c640c586563c9a041c25f00460ba2002c45f08d2020412f8073004600141318083158e2cfc5eb80c506520534b3680cb019a0da42208f1102760c0c51b414d800a14b2041c02108be11a412f80730046001403d814d016e020ca8380c3021a032c09dc441002204eca3891aa82771104a1a8010821b3cdc27880fc81874cb42f84083816e01ec011807304be00840a68469000a46cc04184412356004470a932d0be226cc0a381b6816f01cc1d780208103008412f80730046001403d8263177a02dc040846908be04340618dcf088204ec0a6c3af093d04ee5d98ba3154a00446e4943523562efca3884af176d043612f807b13e6008c05b85f5164222a403980d319f6127c18d408184be01ec4f98023016e17d41318bbd154a01cc5d585c70102097c05b8aa504c62ef45d585c700e601ec01192c71642096401088a91e620d44350800513ae56bc03b8512816f097c0108073000a01ec0d080cb016e1b3c5d540b78042032c12f8aa500e6001422f91b308822ecc5bd83ef2b3606a2040c0cb1da50086010825f00e6008c002807b04c6020409d80b7021a343c37a8bbd08d2117cb3685c51c962e8a05bc0810046053416e8b43029a07c409d80810042097c011807b0662343c062845f016d053603d808104be008c37a807b0042280422f846902760204b368073000a01ec50880c513fa1714725413b80f6008c040813b04be2a9209dca8105ba26ca062c02300f6098c69240b78b8a057a040c0b704be032c0398005088202040628aa48103001405b8073019611041f78081018b032c0a6408184be01ec0409507004655741b687e3102e02dc22f8abf2512096453a40b784be008c040955d06b201ec05b80211402296407980d3018a008c066807b022700dc43b40818196008c12f8781022604ec0108073010216c413b90a08103032c011825f0226008403d84cd032e02045398353269e121418541978042044c5f9408180f6008412f81131a4e04ec131808117562fbc0b282268103133412f81970042044c09d80b704c62fbc5a885c515d20204345825915ed065e08980211571044e06680cb04be008c1c480cb00e60014220819708d22ac4078807b08d2097c0cb845f027603340628023000a044c26684d12172234c2d9911304b223142d7835300ee469459e4113832e04ec06280cb04be008c03d82050246044c7884197800a01cc0658441029b3304008413b819a032c12f8023062646b42ea40b78276032c05b413b80462a0205bc023004200445988073000a3304220402180e6001409d80230842098c0108a1904be01ec54a80b7164e2d144e982df05ae2c4c32f92d104b22b5c52083131062557205bc021004610841318a19029a0964011825f00f62a5405b8b21066217da0a6c02315020086012807b0042043416e8a10821b097c5e0402184be098c0dc82dd177a06d40dc82dd04c6097c5de870900f6008c24f86f50cbe4b440a683370b92464c30a8bb910f21ddc0108a4d0a32065a010c25f00e6008c002883106a600849a7952304861e040a88495021906e612f807b13e6053419b85c904be008c03d82630dea127c32f92d1141a070c6a591932afa21e450581b92a0e205c4188353241e00841f7952324361e045028a7b089e11342bb41c380f6) (q (ReplayFast.packedGroup 6 0x3540fd42ff8ab64d9443e904100160fec802429d888a143c0b382c700220064210829d07ba22fa163c621158e288453a84890bda2b2c54d8ac107062a3c384869509e90a7628781670c4216e414e8ac7144229d44d9861309122a3443d842307050a7622283130032108400882c7053a3e2482783ab20490b1e2dc82c703ee184a163c62117310a7631085b9043207dc3098b0080e3005c14485a90b4e57fc246801925ae04dc0bd837910d6143c0ea81d3009e12f434584cd08720ea49fc834908ea0abc327847b067a095c2228313084216e40e88aeb15620044038861310e621c4414879b095208f410c8b82851318842b385da848718847ed85670a564c6c2ed417b8032090c3108267085e16b48ee85a10c1a074c0ea817b0096013c00a42438c424d747ed856709f2176c0ea85a90c3d08ce38d9104840b08141c041fb857621443e482e68387306c60b83d1065906ae00383a1053a15b411940178c42070ca2393e1002a159c9bd93fd25623f6ca2085db0026005cb2f8267086a117400281cd03560dea0e1c6210b824d74ac893e1002a10e40e1829103f6159c9fe876f051214942da81d503b632640ff84b304860eec282853d12dd07ee9fe81fa853b0de423941fba7c21884ac8828903f50a463108fda851310e42e084a109624ac4009883c83f74f8421c862126763cd20e1c01527c210e4310933b0b824d7413084f10b3a06642b385248333170425893fd094101860ac83770346080200ac01500c101cea53873914ed005600c862103364ac400a85670b8218841f4819904ce4c2403981c309b207240e991bb06f64a6428241c38b82188439e92e3090506662e083e92562005c00a93fd26f6188412b81990e7a0a446ab8663059e4d746ea910108c906669fe94410ace06640e185a50c0652cc25041c38386095c958801727fa4dec2b38255171a0754070828909b1070e37486eb1baa095428281d50d8e46ba0ccc5670b8218842d58fdb2b260bf424140ff9e263c5478f8e151db615741d24073a562095c1eb85670c420f841bc80b503f60bfc47382c703c9018628085c109d2188403085c90ace56349ae85c10f724ac400b93fd0906066473e406180324ff42b3937b0b824ac400a806107aa0a7400b80130ba658fcac9807301fe070c11b8a0f05aa277a0e1c4eb0b8103fe2e9831b09d61b1c07f8011275e47bc6ab874311ce462c10081e481ff288407989b280e71b1c958801526f618842dc92b500e658bc1d982671aae095400885e501fe070a030c6af0b92006421085d32b260f2c5a085cb0b9e01c470a8f231dfe3c4c31580608b9f3cf47858f1f07563db22e6ce231dd23d9479d964b1e39172e0d38ed08b930fac2e04547a33e04442a345c1a8824ff42514515979215e2283cc4f02191416310935d0a090b1e3108c252b22074c1638ea706f2244a144c35106b20a2435085d90ba64c943638baf0aa91406310819a88db18840e680b32376099a0d5c25706ee0de497185350d5651740d5427f8a0229f200cc515003213a4310851504fe00649f085070b924eb423685670f2a170413388e706964ac400b829109f6076c7c345c184ae1884b2385670b8117263108a6511fa09fa283c6210b4a141a28ac621036908d6659867e80334f8431081b5046a159c345827f0b8258bc1a59633003214522e0c6210c360aac92982668a2b16ec5a040198c4206d42b3861b275a1a2c13f88fd0f2a11b415585bb003214547b48f1d054e4fe47674019852a4f6400c920f114e074c0ea82c90e4116ee5b1879725f916d6310852503aa00621b1c32b15d62f545c288bb156103ee3108605016603ec0da42798e0e194c269827906c5069e0d3831a880f15542fe840688470d8404c84228b67241423b45b189d603f22cfc4eb114908160f982e881bb26f450580dd13cd0016002820481f7001407d400d800a00320afc00502bd166600285b48b1f001474f453b800a14ea292c0050a4915de0028fd8831b00140c64533800a14ca11fc005047d0f8600283e08aeb001491e41bd800a06f2118c00504610e0600283808a9f0014a4e42e5800a0b92298c0050c75149e002877e84970014125451f800a25020f6c00503d9145e00287c0816b001405a4501800a1e4a27dc00517511126002844889f3001472044c9800a5042257c00518451226002884881df00140774485800a2562241c0050a2d018e002806284ff001413f4479800a33f223bc005286111d6002960088d70014a714469800a31b2231c0052509117e0028d6c815300140544435800a22d2214c00527110ff6002893c87cf001449f43d7800a521a1e7c00528a10f0e0028b24874f00146bf4267800a099a100c00504010e7e00288c2871300144ad4383800a25421b8c00512cd0db6002896486d300144a9435b800a25fa199c00512f90cb60028986865700144b94329800a260218ec00513090c56002896c861700144bc4309800a2582182c00512850c0e002898e85d300144a342d7800a263215fc00512d50ab600289488557001423a4277800a2622137c0051305098eaae803084bf0a5407980290635096619f917711f1008e1ae8022848751d449884f0844f0fbc94742058a920f1c1c18458806300c470b41c587d2066e0028476807f17140e84031833600140188227040a) (ReplayFast.packedGroup 6 0xb8c022415fac2214fa063c0c7199d041e00a862e81f7139c7bd40db83e62e8a06cc01523a503560888318819f005411140af802a326a056c015036d028e0a0853a81230a542e0408786ba0bea03dc2812c7d01c619180ce80c704445a6401983aa12e200bcc850461005600b86210ace176c0438063003210f400a807b00e2138427186a7283a08540ff852700b23892043c019087a10e421085cc80c7021c00a405583d60e0a00ac0190872128c00b86211fb6018c0cd965f003210f421c85670bb60054345807b27f20acc02a88d10539018e00a868b29ba188404893f900c5024600c8439094501ee00b80150c4201ec1a181750ace287203dc621002a006403d82670692154a043c4df00e101ee00b8291002e188403d86f90dd60eea03dc07128ea005400c825503aa073405780ab020e10fc0428929015602bc0ed95d9267224ba00bc621002e1bcc03880190bb202449458086802f005400b86c702f600642e980710bb201ec24380ad0aa901ee03d8017014602b6310808700e1028e00c85d30bb2155498a8aaa80f7005c31086c7002a006403882b700f6021e332819a80f717642e98621296603642504017802a00642e980710bb2188400b826711ca1b3448582af2979005e00a834b2376073400c862114f23b8c38b85d900e22acca6380630a3e0ef40cd401580e2006400a801701461c5c05685d900f617f424786f30ba61d1c4739475010d01ee00c8071002a005c0518717015a01ec31083d308da147a056c3bd08a6111a051c071003210bc00a836504da10e40cc4087851652ea03dc4df0b8101c600c8087002e035403883490f6d01c631080d900e21884043935d02f901c603d80870c4256449ae85671fb60354038801908720fa441e801d0922020c05193172ce5028e06a807b07d201c404380830c424d74ac88019107a0074248843d08723f6c2b385db0b2e0dac14a818303fa13c433682f3015a060407d815f02e2028c0ee80db2a59077672890148147028c84440db81b607ea0b8d16107ba44d20afce731d223aac75a8e61083a390a07dc11f283a149c008805901f638a470c8e0f1c4a384c70f85630ae20a5a07dce4d1caa38f4724841d1c8902b601880ad03fe5074058c0590a4d02b64e5870081070cf41bc8377082901ee043862126ba035403d834903f205eca9e811d13d205c203dc083010e18842b385db0b5256449ae8fdb01aa0064104843d02f601ec1578e4680f733b40bd866b00f5020e28080870c424d74ac880190ace101c05685db0b5209b40588439039a2d3c22d80d500e236f46b384a109e24fec38d8687070e0adc18980fb010607fa07dc62100e2032c1b18bd681ab188413380d5010e0064310842f03360a4430640d599da021c310871f26ba564414880fb0cd6237c06a40fb8c420eea06ac62126ba18842b3820911ae13e2043c019010e116c0af80d50d8a021c00c80fb03ba13c422b820683bb021c5bb80fb81f6057c06a8087003217642e98071084218840ee86010c0a099cb1788e7040a0f1c9fc919d2882564c278850302823cd413f82438486040418d829b1f1e3dc49a88e2a8487090c047829900ce3fdc9a88e7884870a8415380671cae4d447f2420581f62f220eec0fb01aa1b1436380190bb2174c310851f1792264207dc0d50d8a1b1c04380190bb2174c310834b068a099c30280fb009627ec4c8415f81aa1b143638087003218842e0834b068a099c059860508b6147c25d857881ab021c00c845b010e0064236862102be03542e0843d298e22dc2ec85d30a3e08243f681dd0a962acc1e38717003600749688267110e355c0ef9561021a23445af41dd82be03543f6817d80e2359a0afca7900310356043801900e2188406a84f10ae6099c07d804b0bb210e42818d2302be46a4958415fa37a348c44491c881ab006422d8087810e0054a7784c8810f00642e985d9010e564c31080630991021e00c80150c420d2c1a78a790152057c5638bbd0c42021c31080d514cd02a6054820482bf006400a834b14f2057c2dc8bbf17660afc38685eb01362c420afc313002a0d2c1a7815f0e220c4c2dc920482bf16e40f68aa52afa17ac55f40d5863a4a7c04d8bfe810f1c3c60b401781aa005a038c071010e057c0bdc62129de33b4031415f8032035622d8014810f01c400c862108b610bc00a80870ba617648ee85a106960754133894b09161552027c3e9009d021e038801908b6005404383490485021e0388019085e116c00a920f06aa0de4310959126ba159c10482af077647a409c8ced0cd501c600c862102f6095c03892ff010e0774ac8815f01aa00e42618117267a05f20afc6210e360dec0e4868b25c63a64261817d0c2e143206ac01902f601c404381dd09e23cdc310825701aa4b5c97f828906f61ba42b38209016e176c2d495ff2636057c5aa82b7092e43f414ec621030242a428b428981aa0724217850e81ab18842b3958c810f006400b85c10ae629e4278407182f60064310837900e21a7c2e985d90696564c2e0801509e2533c5bb85150a4901c60bd8257088a0de41b584f3003210843109591002e0a5419e83490512165c2d385a92bfe21ac96b850f091a059c0e981d527f20abc23a804f026e4c641e084bd088610e43368071058e004414e80871e060bfc080900f1d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x3144d982570d261c342e389bd06c217b48c091930aca279c19b865502fa17bc4ef40c593660c141628313069a0ec450789f314221c449ab867f0a660d3c1a387db018a096c13289e70f9a282c97589de87631c244d982c5069a0e262e38388869b095c1a6833f1422135c4de42c5858a363c50742c59366171c1628709071312bca1f89f2858b283c1d68a10858754f40be429d82ee492c96c425b80ea498a0f9c07f2636484468081f303f21dba0f9d24d0de605dc91184052496512400c800908b105f60be81f3168603141d889cd002a060c3238ba083e703140be83b1139a0e2459081f3053a1c445408a2f0662171449d957d0fba1b7c44086bf0cea0e445a0417d84b60b0c0be8b4315020a741c485ed013222548c0925b10de2c645198f7d19e205d48ca86e7255d0b0e540829d02fa2d0c2e2870907120b0c58c833f146607ac93d825a85872a0414e817d1686460412d417d82fa096e12b8ad482fb0e24b178a3303d62a041b5829d24ea49143a58b19188a03d67be86a102f9031614e838908722b5404c80c5087a2c82062ca81071203d44e6829d018a2d040f7843915aa005412d8b432c5e28cc47d8d3d1631096e38685c524f503161c4800d139a016459580c509d20fd207ac0c507ea13b400680c503fa056c0918439053a2b542f68389267a2c3c64c91c90fee2ce432b82c5008205041fa84cd063600ac5a0843f00ba1d1421786d10c1603d416180d704b61f1221fd3ed11d510e612b8389053a2c8406283f5099a0ec44e68439168235842758b2a88730ec41c889cc818b03144e683b104ae0e2456a8099018a27340f7829d01761d2c7be8637232a085c0088a80818b03140888a33085f095c14e838915aa17b404c8a811a7a496c58c85e1168503161c48111146607ac078829d16421c4427e87e30eee2a0406291fb253d109e21081b487eb03f418d800d02c2052c4e643b1885e0f2c5908141053a0e245408267048a0ec458786f509fa1f7c3e183f5099a1a2c5a088ff2666134c213944d1489109e12283cb053a005459b845b076a05e459885c721750fd61c4829d164205041d886f509fa1f7c3e18711012a2c3c0938267048a10bc213805100a623dc21b80fd07ea10d6999948f151615c4a3443b184ce10bc1e58b21071207bc14e82b928ea2ce421c84fd0fbe20a421f809b086a2cdc5a0965f2916116c23183b11db510fe1c48b21053a10e421ec711147910e6540842f16420a74388838903de050424f8435253e28cc33f9291168510d6540829d16421c441c4809b166e116c59885c7287e060c5a1442f96420e240f78b2b1aa201645a0818316862a046ec893a81731d4c05c442796420a741c481ef0282003424f84270ea21f849058313075a2d0c29c8a80884f02e41c4442583d604d2011c1eb0045108e0888fc0883b4b8c4314415a55a0104673440f8842333c81d43db87b642ba203cb5913ca550a1ffcfef0b210c062dd92f082af0abc10588df026e103cb1f40758936005467f807504ce0c04057c77d04a901d600a81f9069a1c5c64a80af252601d434e885908b6568a03ac015069a4a4c0ab8c950e2e07e43b28075035d0c0605691aa80fb099c036807f00fa0d541ac90cb06020a14485939287f701b400d825709021bcc77b403f807e2f6a009c0130036247a1f0c24504cd0dd60a5800c812b025451e418f8eee05a40c741f1832206d20b8c08500fe05c20aac1f106ea1f7c3b381552691089e17184d30252320499f872f003d070e113876280cb01940e1419980ca06620c0c065030100160328004838b01940e2407980ca01e21ebc0650b310f4e0328576847f019411f437d80ca0df21e8c065158d0f0e0328574872701941c9401780ca005a1e0c0650add08560328214850f0194143407d80ca01f21ddc0650a61092e032824a875701949a340b580ca02d21d2c0652b110e8603284ee8737019427d438780ca11221c0c06509f10dfe032846e86cb0194252436380ca274218ec06513850c66032951e862b01941e1416580ca0592133c06504cd066e032819a85ff01945ff42fb80ca3022179c06514cd0b5e0328c0e858f01945b642b180ca2832155c06506390aa60328314854301945e1429d80ca2cfa14bc06517790a4603282d6851301945cc428180ca2c0213fc065182d098e0328a6c8473019415541b580ca06d211ac06517dd08c60328c18843702640f7852881c75104071420792060b22102cf691eae11c478e41fb840221da0eec06307e5076e30c8234820f0d6413140edace20bf4158861906a5011e018802f213a446406989e1220d00b6789800d21ce51ec1f4802d1e3e3b6c2dd8238801b00347348047043639da023c00d1cd2385421d822501fa39d47398e790d161adc33980471cda109c5fb8107199d011e24d8e14801b003400a8e76801b0e3c71f8e750ae2011c1018e690ac20dfc70a8637006658ec24d8e6d084a166c1cd87e91096189473c862b0c52395c73780ed001a00c4157884f28ea0a3a006c42507361fcc3b087e92082166c18d82a9001a1dec1ff84f308864fec982819a83ab00f447641b78b121c3426a81b710f62244ae19544836f1d543b686fd03824bd20ccc19b036a10b41364183802a0eba0c0c4e5033505f68dd919503924aba0bdd25f057d05c626f8e5c808b) (ReplayFast.packedGroup 6 0x8a4235817d28820a640da844101ce47f214cce310a5a0a640dc436f81ea021403280bf02b24724181821723560df41a791dd177e09fc5348c1106de2e6a1becec504c20d42181c1ff04cd0566133811102b20ad401b83510f9607fa05fc0f504ce02fc0ff42a1868a05f205fc0851f8a05842fd80f504ce01941a6890124a2467c00a82b5079a0d440da819b0452485c3114065817e01941be83030542021424989011372472402384ff0a16488c3d5406586060df415080f506aa124c9a7806514d10df615080bf010a03d41a68161022e0d64480951286070a840da80f504ce0d3400a819b2cbe11ac220844d01ce13fc06542a1810a043634188ab036902fe189808501ea033c18981cf114502161a6810d017e021406740bf810a00c407a800d017e03d40428267033600c4451800d060600540ba82a1066e0cc40be89ef0f06324c75742a1942e0a845e2430386fa07dc198882f0543286c987840683ef0a842e28bc4823b04740be4085833607dc04280f504ce1814059965f24aa116417e83030ee606d420283bb06860d1427f8c671ce50eee4e0800c860703d41338085069a13c40cc83cc83ef0d34086c32d00b2283a042c0f504ce07fc07a8267077a0efc00683bb048a0d3400a83c5010a043486f946520ba3fd42c292ad28821e2c14a93a721c504362e2837d00b20c0a042c0f504ce0ef4128800d048a1abc08680852882296c1a7846b0bd207dc43e87b51db64ab478f4085802a066c0da866508321134220803308d6117c04243c5855e0bf439e43bfa8ea04321dec0f504ce0ef4a3a804b2cb60abc060867f28450ef607a8c6683e307c40cd40f584ae03d419643a1a62605f207ac3a104fe2c0c2f680991bee0e84581827f14d207ac69e927517361d2c1a080f4874309fcb1783a104fe58bc08881ad16060ee660d918117350e86581834d065a283c02c81ef25da306a1cac0151c723f4c15c8f7e869b2f640c180188573099c122857119c507feb2f819a83ef510414a8536811f1d043a487b510c247347d982b905762eec047406b855e05f200cc19b0032099cb2f821703a22f6c384803f17460cac1988d7926ad00665ed825703ee06d41ca801915d607fc97f834c803307dc0da8d8f03f233c40e786e90dd64a5c00c806b036258841218455077e0b3c283406b802a18dc01b811d00d651040c8439584ae2bac5ed834d014e00fc00a8f668713592c8b5434d83a246045c241f7862600fc12b8bdb03a22bac0fb88948483086412080710f310c5e5838a6f173e34f4181428d89d6203a107c3e7041e0c740c58406810b20f4042807f0fad090e042807f004d083627582b083b30adc0be419f881e2e2433a87be81cf066c20281b481131c6ca23841c80030004500405f81d2067cb1781f902fa089431b80a726f600cc10685570a8a0de4044866d25c61a1c14680e706360034033802b08ce128467680c708c21084296880517b61fac39b83ff00be4362073c03301d20224971845d01ce0e8424240e7814e00cc106854501d20224971828d06f21a1c0cf81f902fa089431b842125c633b4230809304860b4c5ae408981d20de40198257014e58bc11286371796076425083170111024e1e28e30811300cc063807f084208342ab8ec526f606140be822501ce241420f831b001a00ac03388050fe61fac3b08737069a565c044954d22a2051c049434d87121cb482d834d1fc90e268708ff7069b0f7462c4089801a09dc2e294650111024e0499245046e1c345cd42378bda49142538b1081cf1084019820d0a8a4dec0be82250bc6039c2788491079613cc2188243046e0c6c006802b00ce0e543f487f30fde41043b08845069a1cb482c8fb50a410d3681a8cb9218d031e24284b5018d0c5e112806308460c4603f81b483b307e411286370ee6081c165806900de1bc437c921d0a5e1282074c1f902fa18dc0538cf10dd21b9c019820d04ae15141ea81d9123a03a4034892084e70bcc0858a6a83bf18140598454814f077c19f8477014e00cc65840a783be0cf419f8479014e11ac38d92e31d32511c5c683108267029c38d81df067a0cfcada81fd09da1c748d28cbf07e61a2459e40a78c6e029c0fe81df067a0cfc019820d0a8a163c9078161044a056c099847925c9029e1398225014e077c19f833d08f2163c019820d0a8a483c73e429fa1be3fd431f90b084e7077c19f8272814f077c19f8273044a077c19f847506ee029c41a4273999e10ec25141df83be18dc0d641df8c6e11e4235803327d659cc3d7830f25021bc437386f30d4a0dec0e582cf051e077c2be8273093a12441de83b9033509ce23c93eb27aa0894250416d8bde05f2062c85b02f9000615880010842283c67681b4812f1c2428c833b00bb11fc43c889f2411000604b800100ba26cc166899e812f171c4d9405d8e1a0c1400089f3133e34541a64001936603140b68001015a0e22000c9b302da031438685c7060a0fd433f88cb119a12bc4f989e7012a0a7c27e9567118228f418b80010fb616242c1809700ba1c943e6874104e6112a1fac9b3018a05b41c4ca110e1a0e221d9c58903ee585a1d8c7a525bd05b60b68a110e2e0ecc0b68a11192a26cc182825701ba0b16951817c82db26cc162816d069b095c4de416d860a460444a89e710de58240b642c59416)) (q (ReplayFast.packedGroup 6 0x19fc03182e105ba01b465281f680db0b8400a808b054e0e52031c4af05620c14508818b1409010601a804d09be13a431b831b001a01040a3806306520cb412b82bf06ca12ac3ef40638c6e0c6c026800d0082051c24d803507d209b4274806304ae0bfc04d80bb0ea21f841b2829680c70104026800d00a200d4112849b07d2150c13684df09d218dc18d802b099a091400a806304ae2ecc38884fd012a1f7c6008bf9124620a43e184351516320499f829f1fde156c2df872e80c70104026800d0c6e0c6c0a3803509be13a4112809b01761d3c3a888290fc2554c12b8bb7177e4cfc23d84a0808300d4026849b07d209b427484eb060a281404d8a0f0dfe095c4f940358c6e01340b082570082003407e831b02960ac41828001006a0fb41d4845b095e49e450240418c6e0134031806d19da095c0b0801508760104667406d80c651042b4804d2956242c2408468808300040208fc2806b013401a83e5087609b411c404d809a075c01d804d00c718dc251404d807616ec002404b801a0f6c07e4041863a19fc2e28406807700ec020803301ae012c18880628097010406b81a5009a0d3c12b82af041603d401983cf0c6e0894002866d019201b4055800f009609443eb888480970104b2f804b1d4612c407740ab802a392c06581030a5a1adc203406d806602ac03f806d09020e04063863c81af0104019801508ea0b9467f83fa809b01041128257019205f401d8637233a002c2a0945b009a06ec100883508e90136032830280830054020804d0191010601d80c9000a126424980f9048a16042c381a701ce19d4006802b1e321c0c1c280d70c523b6c10192ad00821e341b982131046213436983f91e2d03d646f8137045a58fa073d441052a17a42888e2910a63bba01dc03b03fd036e1a5817c8193095c0648ba306622f6c18980ce81932e8c0e880050cda009419584fd0fba1e6c064819b2cbe085c11e40c9800a19b4012803f033606d4b2f82170192493c195803f015a074406d8ba317aa2e141af95528193294c5d180050cda0094054819b2cbe085c0e89553065e09ec3ee403b8076032400280651b6a095c064806507320296067842a8077095c064803b02fa5104032839921ce029478840658066039a01dc2570192082403280cf0076039e03681dc8077003401d8399085500ee01783dd0075032612b80050cda13c4266947500ca12dc00680cf01ce00bc06483dd044a424a073c005002a039c2c490df02f6358405840e785620164154833105210326002866d005e162418e8f1080cb005411180188077424c1128f108037548498784c480130e5c9564005800a0024a2082af00360194133868b09c208942669653184200541d7834d03320ea4064800900ca001400d8267002a510434582af056a00eca238493152206641d4821709c21334b298c21075e0e3c189834d047a1e743cf880110521f841f18c8f095e24ec0bd40c9a8820abc15a838f016203242e282b101ce01647398e611c863ad471a81e31d65039ea2082b50d6e04042f481491c510326508805907c61ffc4138c8e8013006c002826700ca039c01983cf288e1a2c24082e50e460694019863709420c54059800903bd02c613b85c50555020e2968103053606e200dc00500ca0d3438d8377003618dc04187d10d0e1a2c74c845d1e6a22f426081e109da12b2049c19b0c3a06d2044c33d02f9020e00d80c900c9006e002837700ca1c6c00a801b072251042b48257288e1a2c22e833d220a3a64971895d0e0616da00dc065000a1c6c343865908ba3a643458377069a095c00d817d0016118445e81e10982106ca2c85b30022007600e810105363afa00ec2a70f61006e12b80650e361a1c32d845d288e0d34ade820b220a006c1e3801708ea3cd200dc0652b7a001419e837711c2117474c94470e360d3400a801b08ee08bc79a85b7010610443c2400b812614b2002c065075a0d34005871b19a2363c1bd81c9039a03d42b480c904ae1174119868b044a124ca2380bf0162022400e8005033502c62b485490d464a0403b80b102b206041028e228303507429383a500b217148eb8a6a82b3040475e82030cba03e2058c015048e267c0ac8fcf016238e20acc2471c4e052402c869b055903d6032800b0e360dec0e589311b1e039c31b80a708f2511c43180be81cf0d3400a804d83e23cd2010cb2f054e034a005c34d0042039c0268267048a394c00a8f3500163dac71280151dd6439c79e8041038a11341f88f6d0ac20a9435c817d0d023b441598f0b0c560aec32287350421002e72980151e6a03d400681590ab2386470781c5089a1e2471482a50d72002c0be86811c260acc7064159802a389a005c2a5001616f415d87c906620b9a07ac267048a394c00a83dd1e7e0f742ac90e71dbe15c4956878b0f6a21b442b858d0b8a3d041528536809b039c0108065075a12642499441137200ec2b481b109da511c74c80bf04020134a908047085a034c01881b10a123bc4788404d84ce2264183828310d21e0c12881e5004e01340ca40e78d160192042c3d925990086032868b04ce019404280212cbe0604025402180ca08942358463033618dc0f98021017f0f540ec40858936099c136819a80cb01940678085069a03d403280bf02b2099c00a830306de0d1c1a2822b05fa) (q (ReplayFast.packedGroup 6 0x574204ac267008201b4788402b802a00347918f1f1db600ac2af8f208057099c12282b9082a00ac0d340878f8e0042034c57b0471016e274809500d205a41ae825709be13ac2448087137a0da457e812909ba095c1b48281006600541e593030136116c667805b15e5021e26f825700d2025427584890646028c0198015043202ac043809901420aac199845b199e0c2c2e38efb1e62053c20d84db04dd02ae1828d3d0561021e10c832301561b7c2f6808702520bea055c21902d20c8c12680570f4e048c5b487cf059209a417b40698146025403484df173a13ac5cd87171726005426689e7262604a40be833505c252340b588e9172d028e04a806909be005427588fb0912095c2668b05181a09dc60d8a110252028c13b8b05013208c41b185ed05f22fcc0538015015605f42f78b7105b650dc788821700ee015c52b8187063502ae19a82e11e21028e094833d02fa07a493b8768812b01a4019801514d6025447d8a42812b00cc17482571452026417985ed09be29840348a6b25be08643d4882909d613a44cf8a69014604a499f805708f6059c0b782eb14c5022e2f683610e121a5420992de80d301a401982e904ae28a404c82f30bda171438484df14c2005427584e9133e29a405182f914b2022c34a8a43014e116c2a68a5d07de4a5490d408b8ca617b41b0856480d301a4275848880d313ac04a86af0116059412b806905020aac26f82fb00660ac409480ab05ae0e9419040ab8502116c17f8cf305120cf497f409580d213a413f84df05f6194c3838033099a05f4320809505620eac09482e105d902560a0820c811701a4155825705020264274827f067600541208289014e3cc419e8f2102fa0b84106406980d2137c045825706d20cec19486530bda0d842e2870909d60c1404a823d04320dc444a887310de20a4201933f0d2611ec9a7826e812b1e6c4388894811701a42e2833b0d5e137c04b84eb0066005404580951a063c8204ac37704ae005423b8479014e4dc423a858f06ae20d4157820b10ca04fa045c01500623cc480190a1005e0894b2590f080d3171438484e904ae2c0c93d832c80bf00cc24f804f8066082c01d8267009a0054130854d08b6013c9fb931500f624a41c5815f235650dc12a944718cd013e1308267036203840ab834323560954a2385a28077013c01982610002099c01d801502ca3c847138c67093e052403d8ed2809f00cc13384e9009900ce019804f2a7a014e027803304ae0e64027803303f200ec6c78cf10dd206bc00a81d302e605d4167822f083e50da027c349067e013c12b9310809f095c1a4817d006600ec00a9441009e001400882e100323cd41308001056216247b682a71da2064427b404f86920cfc1bc803303f2013c02980b500be1be422782cf17be264a02fd44112aa2f2a029c04f00660984274834902fa00ec09c82cb05921bc48808037092a35c4008805300be0b8460d85c504fd017e1a4817d067e0c1406e82b080a70054786829b1edd013e019826109d20d2419f803b083e0042019c04f07960014336863703f200cc02f95b306921ba4373805300fe073c74d819b09e210643eb405387960632027c04f006605fc02f95b30e461bac034839a809f18dc0fc803b00be0d2400c807f1d365884b0d804e8077014c01d838680a758bc03a801504ce40b411c80410a99007e02980ad003e02ac3b587dd0f36022c063405384ce032400f80ab0e2201342668155012a014c02880c704b648043b587db0f9a1f7c3e188290e22099c1228925124630045c78bfd15161e3c913857f0b0609a410e822717f21dcc5b28127086a10da063c01f2402031c52e40c9809a597c8d5902c818f007c05584cd0e2249840e0843701e248043b587dd0f361f7c4148267009a0b340458c0117c6137c5fc94d1268902ae3888141095e286c1718c670cfe33dc534951517364afc6ef87e30292063a02dc5c71dda0fa40bc8f48808748cc2be401f8556099c0268141095e0f2c26682bf073e1c4427484df065a0ca41718129247e0114640876b003e010c3ef87e30056016c414888b102e1d0499f95bb0c52156c1fb408b84ce280cb2f406184a200dc15a80612cf621da036c041005e00c402683cb048a00547988edd0ab24ab415c83970cf63c941f58f2a803701041228015003651040838359145600bc7988edd00123c9200dc04d29de022c036804d19da006a036c08b009a00bca778ced00da319c03d80d28117082c15780f527ee01348fb8ced18cd01ee46f813b045a0532036c031008201341e5824510ce052420a8edc80c7094c020801519fe004403185692882511c12985ff00f6181402694ef00d9018e12986050de61bac37c8041009a00543438cff00c6022c04e80ab061e54840cf8f25005e00c4b258edc8157074c167840100d9022e12986050de61be49de87291dee4724968806daa0e083a031c2530022010612b8063009a00d41f4803305ca1bcc66784210f5e11ac02082250c6e0f2c1228015081a33fc9de830f2a4200bc01880d31ff600ac0a488ed082a3fe2031c04d006a126c8168257008200d4019804d00c60fa411c807f03ba022c33f806c811700cc046890329e901b60268035008212bc1f48225194a083a031c04d079618dc020817d233a155c01a822500660fa411c807f03ba) (ReplayFast.packedGroup 6 0x3e61c181eb159200542668161121253bc1ce80f102fa06240c9402381720a3407d8015004603e454d8b9b003e04062e2810e81f3008c07c8101151e2dbca6a808a820304046668109a9de05f2080c01f0432022c92880e70caa29a207cd4ef0379008e13b8c0d16e22e74565809902564b7c00f87ad24a2008c53540c783fa031c39c40e7a32a4b2493640e586ea03f205cc0e515ca02e41b4828114ea039c189833f068228a458281eb0d86062c02e8aff15f2484457940e78202039457280b9014e29d400a80e714523cc419d80f8820329d40728ae501720a0400a85c501f323ec58240e781ca2b9405c80a7250502e653a80b915c603e44de8ee303fa05f40738b0302062b7408082d504d6007c0b0863725d23bfa081c13103ce056a080c0f915c602e44de80e705022bac58185892c5e15cc0d08ee302fa2b7416a826b002211e4145905a81cf19b407340f9817203e40199251137903e605c89bd01f200147e48b0281f303e4571866d160a0a04aa683250b8a53bc1d98aea81f307f48ec92250dd20dec1578356817302e45828a7501f22c0c140836902822b8c0808aeb0b1206dc33f82e1145205f4191834b005d0406571962f14520c8c02d80f9160642a4b178a2901f22c0c0a0834b02fa0b8412f85ba81f319b407c8a74817329d405c866d01f30014079c05b0d1502e61b481ef15c629d419282810b8a2c0c0798a2900ba062c5798af908b602e457540f38d5e2c0c5718a75064a0a042e28015028200cc0798349222242849b582db28ea2b72079cb0302fa03cc170953501f903ce398954c8173162402c8613017221e2077c89d10ea226c44585890c1d039e7e4800481cb0dac13340e182fa03cc17080d081af0d240be40d5869646ec0e580150dc5034607e80610635032eb1f840b10c903265dd8258818f018440740b5ab7a05f2059c363050e2efa030c0b50166014c06a8499022a018400a8a570336102422880c6816b06d4059c4eb00a7014c00f84e902fa020c4d980ad85c22b22041c4df0c6e126400f84330106116c55c4083802a18dc1e884cd01e226cc1c18ac115722afc09481ef14ae17ac04d81c302a5014e24c805309c202b4041826701660c52041c66d000a3a640be871b25c61a1c0f08659284a020a056c053016a057427080c90e3602b4971866d000a12640be8bbb0107020c55840c9816a080408940b580a6005474c95af0cda001431b849902fa13340648d8f012620240d980b50ded03264448541023612540298e9922fa042400a95af0cda0014a2384e1093205f426681a301be224c064809315620f4c07680828193068ca23866d000a05f438d92e311f203240418ab7135e2a2454b8aaf25b62ab2049c3d1070626cc5588acb01a22a92029c4cd00a6027c069405389e2126424a80932a2e014c06589b280a700540be80531b9e00dc5dd85e30106132c8e9801881a70f4425794a70be1032e1e8817d2a2e2ac460f8ac9036e0e0a064c3790c6a06aa063c105189902d61f481f0815b3a642bc4047808e0f2c00b809f002a066c0da81d7039e088ca909211023e228c1e880b50b1245ca04fc04d04cd011e04f83cb005e05842498015033606d40e782232392011c9118214813f0f2c08b81b50746222200bc077022e01dc0fe812f06f61bac1e5809f002e2d3a04fc1fd02b604b4091812f0e720f2c9aa8039099a0dec37387050ae60ea4a2d854b12360adc14981ad0266365490793d5094202b404f8f68815b031c05a80ac818f085407c40b59eca19d478e40ad800a2b2204fc4ff042a5354602809f0cf901de0fe837b0dd61b9c1e5803904ae02b40ad8739025a02d403b945b0a960a3c05f4077a39232640be83cb08b206d403b842d061e1cf414c40b58796066a056c3cb03360f2c05681fd06f61bac08a810516ee005c62640ad879600e4049c637002a024a052c6411941028e08b817c812b0a740bb81cb24fd018600a81f080bb1c242e1851900b90116274804480bf53844d64045803e0fac1f48061001a288425782671366091402f801f099a137c1c18ac907a22a3c5608aa506ca01145458de50fbe162c9a1405f80be05f4079831b234e4fc4977405f84ce0054104820b00bd018600a8c41294e0824105826700bf237c67b88d729564954485838104720b945b5403b802a3cc200fc06100b6099c01d801f00360c6c0068041048a00541e580a30856025402f8f1f1db63c847918355055e156c99485710b7e17141778eff126e1b92051c26700360104336804f9e3e3b6c791855b0571007e274805b04ce13ac030803b009e0c4c02f820b055e03d40208245002a0f2c633800d1e3e3b6c7908eff00563c8c2ad8203255a4ca42b885bf0c560dcc00f89111099017e01d805b09d6541c133806100820f2c266817d0a26085c11d879d0f421e7c3b387770fc2127c1c9802b285e2932027c20104ce018c00a8095017e4a4ca8a804f115205f2027c6a10412082c67b828505062264483930d01ca003c2be85548077016c02f8267008200ec2108245009e51041f480fe80bf016c275826700820184027910100be24c437a40a1801e0f22030c0a100b613ac133804100c213a402f40a180b6099c02080610076005424a855108b618c2030c05b09d60184052809480c34fc401b82670e520ad406f835100c2)))) (q (q (ReplayFast.packedGroup 6 0x242c05c4109852a1cf207fc245034103ee54f80b881f30a544ba40f7852a373a07ad65f017103b612284be81bf08b405c40d9852a529a066c245052a4c4205fcc4b02f902be14a94228157235c05c40a1a48205f204bd30f02f901f646f817c80eb56cc0be4073a95605f2033c29528f9017614a945c808b3b8c0be403d84fa05f201bc2b302f900d6105817c805308a405c400f841205f2000c05d0002007c0078061288200a401a867f008900d61338fc9193201cc53b81f523b24894a1192728053007c275804500ea0e0c6768d7b00fa2ae2007c00100ba0d3ca7780448003017434580970002001ca53867f07fa002412e400782fa058492893f70a8a028407691d928760bc40048a3b20a9000604b944107da0174133800d007a00a41288001006e037c0d481fb01b2068c0ce82cb001e560c4df400181fa0c6c07283050002116c4d98035000e3c4cb1e80f6805301743458097007a03f4133831300ce00a401b801119fe474ca2984c7110d00f6006944107da099c0a0816124a24fdc31b83510aae151405082291e2624341e5803d076e0f0c47640a19f8a0584133854704aa1cfca12409780ba1a2c133834f04160ad415780f502c2025c620809b87ce0024464409782c2039418289b300df00244cf406781ca597c037405d80ce13a4033801f04ce017414a84cd06a60c4c30384eb294e025c08c864f15920e0c56586410d0a2a9204bc295294e597c1c1807d0471019e345805d052a51041f6835924a206141a982670626025c0608251045210342d782952882019ca5383fd006a02aa033c00d01fa0c6c07b8066812f0a541a9835902ea099cb2f809700524fdc0d18541014251d45dd926f0de602ba04bd441094501be0378041012d01be00880e513650176676817d04ce02fc00f82af041603d4104805d00de31041c184df090a01f622d8ac9019a026c55f406f82fa082402e83cf04ce082c0ee806500de597c03e823880bb05f413380bf07d60abc10580f5003e09140848c4107060fa402e834324aa08e421080fe80bb0f4456583131442017407f40bf82fa0ad4251817d056a05843458267055e082c07a831301f202fa072c0e5063502fe1ce80be81f30104620800d01fa0c6c0a5800108b6025a06ec09f0be20f42066c3830dfe2a92061c249058102f600f809e81671344049409da3764a4ca95404b801a0f7c0254097860a0ac44d889ac811712bc06183d0809f07bc02740638e1a17b487440518ca604a4212404f86c202641104003813217b41b08709064e000c05e874b0e9a3df43e6851b08fa2204127812500c5000e19380990bda0d843848051009e1eb43ea889f0006093c031c6c1043d013e3bb81c70286477a01fc257011500762dd804e8013007400f81eb00c6002401a80b904ce49d401f80a70e96204411f83a924762e3a016c257004500260318007805a00540c2800704ce091400d8f211db6003478f800904963c4a003c01d003e00b40c2825700460504584868b0b76025c1bb86330a9e001a04bc02d003a007c04b833b1835025e795803102a23c42031c09704ae025c00e806308b60274016801f03d6061405c809924ea17b43a5925b004602fc7be814127e24654066868b0b76085c99b8316812f0074031845b005a007c0c2868b060200b400e801f08b61a2c059809d037e05945e08097175503360168015139205947b340bf96120584000409d803a0614b12801d08b600b400a823102ca033411a4063803a0614b12402d813a099c00e801f006a1a2c2dd827f005a007400f809d019e0c4c133803501560ad4a2083ed075216ec34581eb24f23002016c01d003e0274067831304ce00d405582b528820fb40c2806306a221a49fb80370d160054b2f929b0f7600b41038ba08157007c2dd868b02c22c2400082b113ee480422d8a06813b007400f8185019e0d2c12b80130282038a038c257017100fe0f5809924ea01c43a5401d807e027c38b8005009a00540c288fb003a4a4c36591bb27ce072c16780ab013a50dc7dc86751df2340a055c63708f2479405f401d830a00fc04f801511f6013405c809903d649d43a580710e2e0d841a583772622510400e847511d220d4091847d02d62e5a00ec17d013e005447d80050b7600440308bcb003900fe0028363009a02e404c81eb24ea00fc3a5875300e221e405595a1033606d49088231067606141d2877505ad00fe02680b903a200fc93d40ab813208dc144408b84ce004e04580231dc6510404581fd09d647dc31b80230ae63f242f081a1022a148c771801301f622242a0859e8117008c15889b30156022c4cf40ab860a00549518c9502fa23ec06e408b802a02e405588fb13cd008e0118113136602e415885ed060a02645088a0f0e12171408b947513be195404589e7014e255c07c4117856228442e285ed060a026400a8a090ca6022c4f380a7022e49f44ab899e822f28442e28709060a0cfc07c41138172008c15885ed060a026438d89b3003e1a343278a110e12171404589e711f203e6ae5899e80473f2401183d1003e058431b85bb04fd008e01180a701f2306c565801f0b7503e608980b90bda03e408b832d074e37da08bc5c5003e005408740f9822603e45104113822206b207ccac90706029c05c81fd25562ae407c94ef02fa031c54782d50b61) (q (ReplayFast.packedGroup 6 0x26400a85ed05f204043258bf302e20b0a014c3b904fd0086004801500410096000801300120092013c0c50001009600080fd002a009416280db14d20b6c04e8a38804b03f400a8025004e00a416d810f02ca00bc16385c516e100be00080750dd201f43c882cf25a200dc12193ca8053000407e801504fe306c2e28fc3222200dc19282591735009e0008a6b05e629a48c082db148605b451c40258002005406b802194d60bcc0808a68801b0004007800300e200840008009001a009401c899f056207e41628a11023a028426b400d80020014004800d09aa0b1400c40218002003c03880030002001400480150042009401c801b056227f41628a110b1217148b540258002035c04480db04e500860008005002a007c16280d70032165402c88030461003e1c18001002e01c401080130282000c564800f28a651d44d580e50c6e16ea007c001002e2b240388021002607bc0a0800301fa26ac01282c5001e2b2a012c00107a202642f68361002a28840128acb01b60272010c383000201c400b80210039005e3458003800201c4001805b000a19b40138029008a006400b808901fe005415580b106e2162431c40298002016c002866d006613c400d94750002001400a832b06120aac16d858921be0e8405840278002000c02d80050cda00cc0388009003e006c022801914d6005c044810b05e5007e0048005001b294c2ca82f280070004038800d003e0e0c00680011592004c0f7809907a217b401a8003058a2b2c0078a8f004e2a6c06481ac804f19541e8870d03de146c3a580ba801f000403a86e901ae02641e885ed001e1e4405b92d1006e321c03f93cf1571000e00083d115921c3400981ef013217b400a800301aa23ec5478a311536049c10d851d05ea015a001c00114420f44564870d002607bc04c81410bda0d8456592ab1572000c01289ab151e049c32a81351536020c053813c804b00041e8870d28ea05b456080511535000e0008acb14420f4438688e303de02642f6801500d602245188a9b0d2a039c001851d042e047c0658a8e803f0004038801f0706008600080710002026402283d10bda2ac45648acb002e0d8caa2959d01ae01ac044886f1442476454d87cd00aa2a3c95c80c301cd007e1c1801d93662ac40f78059003900362768ced156226cc0068059070500361c18001001a02d4510805503060f442f6836116ae1d2c3a98acb1efa21e4384862d26c2007c01892e30d662a3c15e8402803f000405a808908ba4b8c5468006803b0e0c1e885ed0132164c564401b80de0c12003c3831462013a000c015003a0f8401d801b000e0f2c000919f24a2058431b8fc9003e4a4c9128bbb237a0454788806d2875007e31b803b28862894083802f1e223b747958f25011e105a003c01d07c200ec00d809f02c249440788a21288618dc345800701a2009416c8f10800f007400d81610d1600ec41d85450aae18dc186944324a2027c1f08141285a001c65b810528ea353ca1d8125001a012c0148f13084e07540134007803a006c345803b000e03f200ec01b09d6007405e803b099a0f8400a801b003e00f4054802101ba50ec91291d9252602bc07a403d821a006a010c03b2cee2894010403b807604a400d403b803613ac00e80bd099a006c00f803b044a011c0a2806b03da476401e403b803600ec00a83e101ea01940da822308820a848d5403b803a006c18180650076028c8e49215017a13340f6803d9a8a037201dc01b003a007c05e80bf23b200f4035952100430dfc017401f817a2ac200ec4ed00370f8400d801f0122010c02f83cb0002019c0208021003a0032010c1170042171419b803a80cf006c048822300360364048819680bf027c06c808a8087007c3454021819e04644fc401f8036007c01080150002005405e80d9019e065a015c56b1365008600f801b017a1334069401f89d202f400d8053099a0f840158021003d00ae006838317a62ac2010d4472886197c13282cb0172024c06083670546008200fc05f00ce0b4200dc0150166000403983d7002a006c059800100860f8403980410056007c08e807b073a0c0478e407b808200ac08e801f01fa0fb41d4807b0c9609dc1da800914be2944522826280f7005434d402b803e0f2c072802a808702cc00d80150002033c00a8196803701cc1f0808d0082005405980010086006c0ed806d0136025c2dd91ce803701cc633808d07c2006c02080150166000403d81b0811b01cca9b404380e602cc1f0801f18820fa4021407399da02ca021c00f00fa02ac01a80730226246404680df008603ea059c0b3013e54dc04540b38236027c0c180b28237027c08d8f8a81eb03d40cd411b8306027c1f09447001e197cb29807b126202dc01e92d104d201ac0e5811b127209c451040b38166138434540d1aa263ab4152804b01a1001e14a8006817323c405c40e1852a0382026c04d017101de14a80768037006c05c4041808202e203dc0b900f605f2009c2450025008e122802280db01b405c4103852a040a029c29500a5018614a806081a30a5406840d581aa05f2063c295018d034e14a80d2804b009405c40e9852a03a2083c295020d04a6a6e817c81c70a540714125852a151a046c08d02f902de05b817c8237120405c4119852a0b7a08bc2950781045614a831e8227) (ReplayFast.packedGroup 5 0x2c00380090036004c00b801d003f58bc179401d8012494413140178002004c00d80172c5e08c2009c0010036001c004800b000a007400f80232c5e1784009402397b6133c5358a231819007e000800b003a07f400d80070012001400180fd05aa007cb1785e1020628e200fc00114d62dc40888120803b000400d8007000a013400b962f17b61654508401b800e002c00280030c82006c0e8800328863ab200dc003000e1abc00580150b8a510c0428018802f001c004804d003e267a005c001000e00cc0268009003e006c0058a6b0bc20bcc00080090066004e002804d14a6290c1d895a080170004003803300120bcc0008003000e00143208707066e002401984cd009a171452980ef00c61b741c6400787060004003800b000601c400980170046510c1f680012886050400a8ac915960074170962f0e2e514c07280f7076a18dc03440238002005c00380710026002c00184cd003b00045648acb01c258bc51040178d1613a4003c0010016001c00b85731595001e000800706ee234c00e8017000e03f4000800315920b540638a8e803b000400b8377000e01c4005800300c2000404c83d10bda0d845648acb15625514b17834110de2884518805508fa048c0ad40178002005c003c68b0016001c1d68aca800f0004038800b09da000438d92e32b7200045658ab113662da4b17834100b2001a005c001003a009400586af002a000c03880230282009ca299475183e1a6a013c0010006002c012801d0d5e01c40118027015a03f2013c001000601842b58a2101d206c200ec00100e200940058003003a01dc55840258002002c0128d8f14423344357800300e2008c2b580530d15009600080030016363c510833928860094a898ab0804b0004001800b1b1e288466880610055002e0008003004a002c35780710046050401384cd28a651d460f80e50c6e16ec564402780020f4403885ed06c2009435780230006002c1bc8ac9004e0384a3a8a2111f23332013c00115922b04070827914421a5447c8a9a804b00041bb8003288600940388ab1004e0f340b0830d233e058c7bd819b08a6488426086372cf203b403c40278002002c0128ab100e2138c1e880031592029456040258002002c00bc01d00e1002e34584e90d162ac4000837900061a1c32d95b9288e0184a2183770d5e002c449808100ba14d2007c141001b00b400040038006003c006801680433f0c0724017800200541d0801501621a2c087832c801b0004007800300e2005c0068001002a0e8400080250026008406b8027005208c4144811d064a03aa014c00102820084013802900ea1ba438280d703de))) (q (ReplayFast.packedGroup 4 0x40c184801d06da042400f401d80020024003804d000a003400c801b01fa003c18285e1007219b407f858906e20864819400f89aa0caa006c00904ee0034003800500060cdc32085c5001d0066000800700060184002866d009a002400c82770036007418281fd0ae6178407f8103193203e41848371003f001c0248002803b0004003803300121334002800301c20ba200dc001000e0014004800305c20b5418281fd0bc2040c1844019800e001400186af066e19042e2800d001f09d42c48018801b000400380050012000c17082d5060a031c184400b85c2004a004c00d000e00240058001003e08c2005c001001e1c340038009001a002c02d800300e2004c04c85ed028207bc17082f901ca18dc00d962f01c5006e000805b01fa19b400a8a6b17e6006c32540178282004e01f8000801f00040038009001a003c60d962f14d1003e000800b01e6001a006c6af000e002c0018009001a005c320800f000219b4003805b002a000c15882e100260bcc0b280fd01ca0c6431b801b873a0254043401780020034003800b00b61a2c13f4013802a000c17090e2801b00040388001000e171438486af0016016c00a80990bda00340f782f90026008431b889525da21bc0a88f7d24e20042009c015000603f480894431d5e0e2489d400b8002) (q (ReplayFast.packedGroup 2 0x23ec066400b800a002c001400d8002001c002805b0012000c00680fd00e2004c07286370d1610a4a218aa300220ea41da8217163e0d6a006c005002e0024001830505a60004003800500b600241968d630611001600482ab0002006400380050cda01340048003001a006c07e800f060a07f401c85e101fe) (ReplayFast.packedGroup 0 0x40038005001a002c02d801301ca18dc00180710012005408780110162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36970 : (runProg 6 (evenMask 217) (s36970,get4 s36970 0) p36970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h48 h82 h84 h86 h88 h104 h106 h110 h112 h122
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s36970 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R (R Z7350 u83 83) u116 116),(R u1 Z3 1)⟩,⟨(R Z810 u112 112),(R (R Z5025 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1896,(R (R Z5833 u48 48) u112 112),Z1896,Z1896⟩,⟨(R u127 Z2849 127),(R (R Z6706 u116 116) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z284,Z3847,(R Z7620 u116 116),Z284⟩,⟨Z1265,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1265,Z1265⟩,⟨(R Z2107 u42 42),(R Z6058 u6 6),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3094,(R Z6833 u68 68),Z3094,Z3094⟩⟩,⟨⟨Z486,(R (R Z4456 u48 48) u112 112),(R Z7708 u110 110),Z486⟩,⟨Z1480,(R (R Z5503 u48 48) u112 112),Z1480,Z1480⟩,⟨Z2318,(R Z6276 u83 83),Z2318,Z2318⟩,⟨(R u127 Z3261 127),(R Z6960 u6 6),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4890 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5663,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2655,Z6535,Z2655,Z2655⟩,⟨Z3464,(R (R Z7067 u83 83) u122 122),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3703,Z7414,(R u65 Z28 65)⟩,⟨Z1044,(R (R (R Z5084 u48 48) u86 86) u112 112),Z1044,Z1044⟩,⟨Z1924,(R Z5890 u83 83),Z1924,Z1924⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6726 u6 6) u68 68),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3879,(R Z7641 u92 92),(R u15 Z320 15)⟩,⟨Z1298,(R Z5363 u86 86),Z1298,Z1298⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z6086 u6 6) u110 110),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u127 Z3154 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z506,Z4628,Z7733,Z506⟩,⟨Z1507,(R (R Z5538 u48 48) u112 112),Z1507,Z1507⟩,⟨(R Z2373 u42 42),(R Z6402 u92 92),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3317,(R (R Z6980 u6 6) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z708,Z4918,Z708,Z708⟩,⟨(R u106 Z1753 106),Z5708,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2718 49),Z6572,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3533,(R Z7116 u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3742,Z7451,(R u1 Z91 1)⟩,⟨(R (R Z1100 u6 6) u24 24),Z5128,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R Z1975 u110 110),(R Z5990 u68 68),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2978,(R (R Z6768 u68 68) u83 83),Z2978,Z2978⟩⟩,⟨⟨(R u88 Z382 88),Z4032,(R (R Z7663 u92 92) u110 110),(R u88 Z382 88)⟩,⟨Z1356,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1356,Z1356⟩,⟨Z2235,Z6120,Z2235,Z2235⟩,⟨Z3200,(R (R Z6889 u6 6) u92 92),Z3200,Z3200⟩⟩,⟨⟨Z565,Z4740,(R (R Z7765 u110 110) u122 122),Z565⟩,⟨Z1530,(R (R Z5582 u48 48) u112 112),Z1530,Z1530⟩,⟨(R u113 Z2525 113),(R Z6456 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,(R (R Z7000 u6 6) u122 122),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z735 15),Z4966,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1812,(R (R Z5749 u48 48) u112 112),Z1812,Z1812⟩,⟨Z2764,Z6624,Z2764,Z2764⟩,⟨Z3572,(R Z7142 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3800,Z7579,(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5179 u48 48) u112 112),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u104 Z2062 104),(R (R Z6026 u68 68) u122 122),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3056 127),(R (R Z6814 u68 68) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4296 u86 86),(R (R (R Z7686 u92 92) u116 116) u122 122),(R u65 Z440 65)⟩,⟨Z1410,Z5443,Z1410,Z1410⟩,⟨(R u106 Z2271 106),Z6163,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u63 Z3241 63),(R (R Z6923 u6 6) u83 83),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R (R Z4834 u48 48) u112 112),(R (R Z7837 u110 110) u116 116),(R (R Z615 u68 68) u92 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5621 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z6492 u92 92) u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R Z7029 u6 6),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z754 79),Z4988,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1839 u40 40),Z5788,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2804 u86 86),(R Z6679 u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3617,(R (R Z7304 u83 83) u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3666,(R (R Z7358 u83 83) u110 110),(R u1 Z7 1)⟩,⟨(R u84 (R u82 Z904 82) 84),(R (R Z5043 u48 48) u112 112),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1901,(R (R Z5857 u48 48) u112 112),Z1901,Z1901⟩,⟨Z2859,(R Z6711 u122 122),Z2859,Z2859⟩⟩,⟨⟨Z295,Z3859,(R (R Z7627 u110 110) u116 116),Z295⟩,⟨Z1274,(R Z5342 u86 86),Z1274,Z1274⟩,⟨(R u106 Z2113 106),(R Z6063 u6 6),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z3120 u92 92) u122 122),(R Z6837 u68 68),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R u106 Z492 106),Z4484,(R Z7720 u116 116),(R u106 Z492 106)⟩,⟨Z1494,Z5510,Z1494,Z1494⟩,⟨(R Z2342 u110 110),(R (R Z6290 u83 83) u122 122),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3266 63),(R (R Z6967 u6 6) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z678,(R (R Z4900 u48 48) u112 112),Z678,Z678⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5671,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2664,Z6547,Z2664,Z2664⟩,⟨Z3500,(R Z7079 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R Z7423 u92 92),Z35⟩,⟨Z1063,(R (R Z5098 u48 48) u112 112),Z1063,Z1063⟩,⟨Z1941,(R (R Z5955 u6 6) u68 68),Z1941,Z1941⟩,⟨(R u49 Z2920 49),(R (R (R Z6730 u6 6) u68 68) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3883,(R Z7646 u92 92),(R u79 Z335 79)⟩,⟨Z1307,(R Z5372 u86 86),Z1307,Z1307⟩,⟨Z2210,(R (R Z6091 u6 6) u116 116),Z2210,Z2210⟩,⟨(R u127 Z3165 127),(R (R Z6860 u68 68) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4640,Z7739,(R u15 Z519 15)⟩,⟨Z1511,Z5542,Z1511,Z1511⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6412,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3322,(R Z6986 u6 6),Z3322,Z3322⟩⟩,⟨⟨Z718,(R Z4939 u86 86),Z718,Z718⟩,⟨Z1765,Z5719,Z1765,Z1765⟩,⟨(R u113 Z2732 113),(R Z6591 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3539,Z7120,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R Z7479 u110 110),(R u1 Z104 1)⟩,⟨Z1142,Z5138,Z1142,Z1142⟩,⟨(R Z2001 u40 40),(R Z5999 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2989 u42 42),(R Z6783 u68 68),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u104 Z394 104),Z4084,(R Z7673 u92 92),(R u104 Z394 104)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R (R Z5413 u48 48) u86 86) u112 112),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2240,Z6128,Z2240,Z2240⟩,⟨(R (R Z3224 u110 110) u122 122),(R Z6893 u6 6),(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩⟩,⟨⟨Z579,Z4767,(R Z7773 u116 116),Z579⟩,⟨Z1538,Z5596,Z1538,Z1538⟩,⟨(R u113 Z2530 113),(R Z6470 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R Z7007 u6 6),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),Z4970,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z5758,Z1817,Z1817⟩,⟨Z2773,(R Z6660 u110 110),Z2773,Z2773⟩,⟨Z3581,Z7165,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3816,(R Z7587 u122 122),(R u65 Z221 65)⟩,⟨Z1235,(R (R Z5188 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u104 Z2069 104),(R Z6031 u6 6),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u127 Z3063 127),(R (R Z6819 u68 68) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4320,Z7691,(R u65 Z449 65)⟩,⟨(R Z1418 u20 20),Z5464,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u106 Z2282 106),(R Z6234 u83 83),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u127 Z3249 127),(R (R (R Z6928 u6 6) u83 83) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4849,(R (R Z7845 u110 110) u122 122),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5639 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6510,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3436,(R (R (R Z7033 u6 6) u110 110) u122 122),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z759 15),Z5000,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1849 104),(R (R Z5803 u48 48) u112 112),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u63 Z2811 63),Z6684,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3632,(R (R Z7331 u83 83) u122 122),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R Z7390 u83 83),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R (R Z5053 u48 48) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1911,(R (R Z5864 u48 48) u112 112),Z1911,Z1911⟩,⟨(R Z2881 u24 24),(R (R Z6716 u6 6) u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z299 u86 86),Z3864,(R Z7632 u122 122),(R Z299 u86 86)⟩,⟨(R Z1286 u81 81),(R Z5350 u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2135,(R Z6071 u6 6),Z2135,Z2135⟩,⟨Z3124,(R (R Z6844 u68 68) u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4539 u48 48) u112 112),Z7725,(R u106 Z498 106)⟩,⟨Z1499,Z5519,Z1499,Z1499⟩,⟨Z2347,Z6310,Z2347,Z2347⟩,⟨(R u63 Z3273 63),(R (R Z6971 u6 6) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4905 u86 86),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1724,Z5686,Z1724,Z1724⟩,⟨(R Z2671 u20 20),(R Z6559 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3517,(R Z7106 u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,(R (R Z7430 u92 92) u110 110),(R u65 Z66 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5106,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u104 Z1954 104),(R (R Z5966 u68 68) u83 83),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u49 Z2932 49),(R Z6738 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3980,(R Z7650 u92 92),(R u79 Z344 79)⟩,⟨Z1320,(R (R (R Z5378 u48 48) u86 86) u112 112),Z1320,Z1320⟩,⟨Z2217,(R Z6096 u6 6),Z2217,Z2217⟩,⟨Z3182,(R (R Z6877 u68 68) u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4696 u48 48) u112 112),(R Z7745 u116 116),(R u79 Z544 79)⟩,⟨Z1515,(R (R Z5555 u48 48) u112 112),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6438 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,(R Z6990 u6 6),Z3326,Z3326⟩⟩,⟨⟨(R Z722 u110 110),(R Z4944 u86 86),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1788,Z5724,Z1788,Z1788⟩,⟨(R u113 Z2743 113),(R Z6599 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,Z7126,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z146,Z3771,(R Z7567 u92 92),Z146⟩,⟨(R u88 Z1158 88),Z5147,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2007 104),(R (R Z6015 u68 68) u110 110),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3019 63),(R (R Z6790 u68 68) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4152,(R (R Z7678 u92 92) u110 110),(R u1 Z408 1)⟩,⟨Z1395,Z5421,Z1395,Z1395⟩,⟨Z2251,Z6150,Z2251,Z2251⟩,⟨(R (R Z3228 u110 110) u122 122),(R (R Z6898 u6 6) u116 116),(R (R Z3228 u110 110) u122 122),(R (R Z3228 u110 110) u122 122)⟩⟩,⟨⟨Z585,(R (R (R Z4795 u48 48) u86 86) u112 112),(R Z7794 u116 116),Z585⟩,⟨(R Z1547 u86 86),Z5600,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2535 113),(R (R Z6478 u92 92) u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,(R (R Z7013 u6 6) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z746 79),Z4977,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1822,(R (R Z5775 u48 48) u112 112),Z1822,Z1822⟩,⟨Z2781,Z6666,Z2781,Z2781⟩,⟨Z3593,(R (R Z7169 u110 110) u122 122),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3827,(R Z7593 u110 110),(R u65 Z232 65)⟩,⟨Z1242,(R Z5314 u86 86),Z1242,Z1242⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z6043 u6 6),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨Z3083,(R (R Z6824 u68 68) u92 92),Z3083,Z3083⟩⟩,⟨⟨Z459,Z4360,Z7695,Z459⟩,⟨Z1452,Z5475,Z1452,Z1452⟩,⟨(R Z2293 u112 112),(R (R Z6248 u83 83) u92 92),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u127 Z3253 127),(R Z6933 u6 6),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4859,(R (R Z7849 u110 110) u116 116),(R u79 Z645 79)⟩,⟨Z1629,(R (R Z5649 u48 48) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R Z6520 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,(R Z7055 u83 83),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z764 15),Z5004,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1873,(R (R Z5812 u48 48) u112 112),Z1873,Z1873⟩,⟨(R u63 Z2821 63),(R (R Z6691 u110 110) u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3639,(R (R Z7338 u83 83) u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,(R (R Z7397 u83 83) u122 122),(R u65 Z23 65)⟩,⟨Z1025,(R Z5074 u86 86),Z1025,Z1025⟩,⟨Z1919,(R (R Z5870 u48 48) u112 112),Z1919,Z1919⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6721 u6 6) u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3875,(R Z7637 u92 92),(R u15 Z308 15)⟩,⟨Z1291,(R Z5354 u86 86),Z1291,Z1291⟩,⟨(R u106 Z2177 106),(R Z6080 u6 6),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u63 Z3140 63),(R Z6848 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z502,Z4572,(R (R Z7729 u110 110) u122 122),Z502⟩,⟨Z1503,(R (R Z5528 u48 48) u112 112),Z1503,Z1503⟩,⟨Z2368,(R Z6338 u116 116),Z2368,Z2368⟩,⟨(R u127 Z3295 127),(R (R Z6976 u6 6) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z697 u6 6),Z4910,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1736 u42 42),(R (R Z5702 u48 48) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2701 49),Z6564,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3527,(R Z7110 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,Z7444,(R u65 Z70 65)⟩,⟨Z1085,(R (R Z5123 u48 48) u112 112),Z1085,Z1085⟩,⟨(R u104 Z1962 104),(R Z5980 u68 68),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2956 113),(R Z6746 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z4004,(R (R Z7657 u92 92) u116 116),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1341,(R (R (R Z5386 u48 48) u86 86) u112 112),Z1341,Z1341⟩,⟨Z2224,(R Z6106 u83 83),Z2224,Z2224⟩,⟨Z3195,(R (R (R Z6882 u68 68) u116 116) u122 122),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4720 u48 48) u112 112),(R Z7760 u116 116),(R u79 Z555 79)⟩,⟨Z1519,(R (R Z5573 u48 48) u112 112),Z1519,Z1519⟩,⟨(R u49 Z2514 49),(R Z6452 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3333,(R Z6996 u6 6),Z3333,Z3333⟩⟩,⟨⟨(R u15 Z728 15),Z4953,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1799,(R (R Z5743 u48 48) u112 112),Z1799,Z1799⟩,⟨Z2753,(R Z6616 u110 110),Z2753,Z2753⟩,⟨Z3560,(R Z7133 u110 110),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z159,Z3794,(R (R Z7574 u92 92) u110 110),Z159⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5161 u48 48) u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2029,(R (R Z6020 u68 68) u116 116),Z2029,Z2029⟩,⟨(R u127 Z3045 127),(R Z6807 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4260 u86 86),(R (R (R Z7682 u92 92) u110 110) u116 116),(R u1 Z423 1)⟩,⟨Z1401,Z5431,Z1401,Z1401⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6158 u116 116),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u63 Z3234 63),(R (R Z6919 u6 6) u83 83),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z604,Z4816,(R (R Z7812 u110 110) u116 116),Z604⟩,⟨(R Z1552 u86 86),Z5607,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2542 49),(R Z6486 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3413,(R (R Z7024 u6 6) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z750 79),Z4981,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1832,(R (R Z5784 u48 48) u112 112),Z1832,Z1832⟩,⟨Z2796,(R Z6674 u110 110),Z2796,Z2796⟩,⟨Z3613,(R (R Z7295 u83 83) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z244,Z3831,(R Z7602 u116 116),Z244⟩,⟨Z1259,(R Z5328 u86 86),Z1259,Z1259⟩,⟨(R (R u104 Z2082 104) u112 112),(R (R Z6053 u6 6) u92 92),(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨Z3090,(R (R (R Z6828 u68 68) u92 92) u122 122),Z3090,Z3090⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4408 u48 48) u112 112),(R Z7701 u110 110),(R Z482 u42 42)⟩,⟨Z1470,(R (R Z5484 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2303,(R Z6259 u83 83),Z2303,Z2303⟩,⟨(R u127 Z3257 127),(R (R Z6943 u6 6) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4872 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1647 88),Z5654,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2632 113),Z6526,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R Z7059 u83 83),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z787 79),Z5011,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1891,(R (R Z5824 u48 48) u112 112),Z1891,Z1891⟩,⟨(R u127 Z2837 127),(R (R Z6700 u110 110) u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3645,(R Z7343 u83 83),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R Z7351 u83 83),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5027,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,(R (R Z5834 u48 48) u112 112),Z1897,Z1897⟩,⟨(R u127 Z2850 127),(R (R Z6707 u116 116) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z288,Z3848,Z7621,Z288⟩,⟨Z1267,(R Z5337 u86 86),Z1267,Z1267⟩,⟨(R Z2108 u42 42),(R Z6059 u6 6),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3096,(R Z6834 u68 68),Z3096,Z3096⟩⟩,⟨⟨Z488,Z4460,(R Z7709 u116 116),Z488⟩,⟨Z1481,(R (R Z5504 u48 48) u112 112),Z1481,Z1481⟩,⟨Z2319,(R (R Z6280 u83 83) u110 110),Z2319,Z2319⟩,⟨(R u127 Z3263 127),(R Z6961 u6 6),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,(R (R Z4894 u48 48) u112 112),Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5666,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2658,Z6539,Z2658,Z2658⟩,⟨Z3465,(R Z7070 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3704,Z7417,(R u65 Z30 65)⟩,⟨Z1046,(R Z5086 u86 86),Z1046,Z1046⟩,⟨Z1929,(R Z5938 u110 110),Z1929,Z1929⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R (R Z6727 u6 6) u68 68) u110 110),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3880,(R (R Z7642 u92 92) u122 122),(R u79 Z328 79)⟩,⟨Z1300,(R Z5364 u86 86),Z1300,Z1300⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R Z6087 u6 6) u110 110),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R u127 Z3162 127),(R Z6854 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,(R (R Z4633 u48 48) u112 112),Z7736,Z512⟩,⟨Z1508,Z5539,Z1508,Z1508⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z6404 u92 92),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3318,(R (R (R Z6981 u6 6) u92 92) u122 122),Z3318,Z3318⟩⟩,⟨⟨Z709,Z4919,Z709,Z709⟩,⟨(R u106 Z1755 106),(R (R Z5713 u48 48) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2719 49),Z6579,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3534,(R (R Z7117 u92 92) u122 122),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3745,(R Z7452 u122 122),(R u1 Z92 1)⟩,⟨(R (R (R Z1102 u6 6) u18 18) u24 24),(R (R Z5134 u48 48) u112 112),(R (R (R Z1102 u6 6) u18 18) u24 24),(R (R (R Z1102 u6 6) u18 18) u24 24)⟩,⟨Z1977,(R Z5991 u68 68),Z1977,Z1977⟩,⟨(R Z2986 u42 42),(R (R (R Z6775 u68 68) u83 83) u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4033 u48 48) u112 112),(R (R Z7664 u92 92) u116 116),(R u104 Z383 104)⟩,⟨Z1364,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1364,Z1364⟩,⟨Z2236,(R Z6122 u92 92),Z2236,Z2236⟩,⟨Z3201,(R Z6890 u6 6),Z3201,Z3201⟩⟩,⟨⟨Z567,(R (R Z4747 u48 48) u112 112),(R Z7766 u116 116),Z567⟩,⟨Z1532,(R (R Z5583 u48 48) u112 112),Z1532,Z1532⟩,⟨(R u113 Z2526 113),(R Z6458 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z7004 u6 6),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z738 15),Z4967,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1813,Z5750,Z1813,Z1813⟩,⟨Z2767,(R Z6627 u122 122),Z2767,Z2767⟩,⟨Z3575,Z7143,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3810,(R Z7584 u110 110),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5183 u48 48) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u104 Z2063 104),(R (R Z6027 u68 68) u122 122),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3057 127),(R (R Z6815 u68 68) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4299 u48 48) u86 86) u112 112),(R (R Z7687 u92 92) u122 122),(R u65 Z441 65)⟩,⟨Z1413,(R (R Z5450 u48 48) u112 112),Z1413,Z1413⟩,⟨(R u106 Z2272 106),Z6164,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u63 Z3244 63),(R (R Z6924 u6 6) u83 83),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z4836,(R Z7840 u116 116),(R (R Z616 u68 68) u92 92)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5623,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),Z6494,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,(R (R Z7030 u6 6) u122 122),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z755 79),Z4989,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1840 u40 40),(R (R Z5792 u48 48) u112 112),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z2805 u86 86),(R Z6680 u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3618,(R (R Z7306 u83 83) u122 122),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R (R Z7359 u83 83) u116 116),(R u1 Z9 1)⟩,⟨(R u84 (R u82 Z905 82) 84),(R (R Z5047 u48 48) u112 112),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1905,(R (R Z5858 u48 48) u112 112),Z1905,Z1905⟩,⟨Z2860,(R Z6712 u122 122),Z2860,Z2860⟩⟩,⟨⟨(R Z296 u86 86),Z3860,(R (R Z7629 u110 110) u122 122),(R Z296 u86 86)⟩,⟨(R Z1282 u81 81),(R Z5343 u86 86),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u106 Z2115 106),(R Z6064 u6 6),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R Z6838 u68 68) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u106 Z495 106),Z4492,Z7721,(R u106 Z495 106)⟩,⟨Z1495,Z5511,Z1495,Z1495⟩,⟨(R Z2343 u110 110),(R (R Z6292 u83 83) u122 122),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3268 63),(R (R Z6968 u6 6) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z684,Z4901,Z684,Z684⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5676 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2668,(R Z6555 u110 110),Z2668,Z2668⟩,⟨Z3503,(R Z7095 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R Z7424 u92 92),(R u1 Z37 1)⟩,⟨Z1064,Z5103,Z1064,Z1064⟩,⟨(R (R Z1947 u6 6) u40 40),(R (R Z5956 u6 6) u68 68),(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,⟨(R u49 Z2921 49),(R Z6735 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3884,(R Z7647 u92 92),(R u79 Z340 79)⟩,⟨(R Z1310 u18 18),(R Z5373 u86 86),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2211,(R (R Z6092 u6 6) u116 116),Z2211,Z2211⟩,⟨(R u127 Z3166 127),(R (R Z6870 u68 68) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4648,(R Z7740 u122 122),(R u15 Z531 15)⟩,⟨Z1512,(R (R Z5547 u48 48) u112 112),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6430,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3323,(R Z6987 u6 6),Z3323,Z3323⟩⟩,⟨⟨(R Z719 u110 110),(R Z4940 u86 86),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1770,(R (R Z5721 u48 48) u112 112),Z1770,Z1770⟩,⟨(R u113 Z2733 113),(R Z6592 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3540,Z7123,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R Z7480 u116 116),(R u65 Z127 65)⟩,⟨Z1148,Z5139,Z1148,Z1148⟩,⟨(R Z2002 u40 40),(R Z6000 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2990 u42 42),(R Z6784 u68 68),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4105 u48 48) u112 112),(R (R Z7674 u92 92) u110 110),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R (R Z5414 u48 48) u86 86) u112 112),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2241,Z6130,Z2241,Z2241⟩,⟨(R Z3225 u122 122),(R Z6895 u6 6),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z580,(R Z4788 u86 86),(R Z7788 u116 116),Z580⟩,⟨Z1539,Z5597,Z1539,Z1539⟩,⟨(R u113 Z2531 113),(R Z6472 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R (R Z7008 u6 6) u122 122),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),Z4971,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1818,Z5759,Z1818,Z1818⟩,⟨Z2774,(R Z6662 u116 116),Z2774,Z2774⟩,⟨Z3582,(R Z7166 u122 122),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3820,Z7588,(R u65 Z225 65)⟩,⟨Z1236,(R (R Z5189 u48 48) u112 112),Z1236,Z1236⟩,⟨(R u104 Z2072 104),(R Z6032 u6 6),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3068,(R (R Z6820 u68 68) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),Z4332,Z7692,(R u65 Z450 65)⟩,⟨(R Z1419 u20 20),(R (R Z5469 u48 48) u112 112),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u106 Z2283 106),(R Z6242 u83 83),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u127 Z3250 127),(R (R (R Z6929 u6 6) u83 83) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4855 u48 48) u112 112),(R Z7846 u116 116),(R u15 Z622 15)⟩,⟨Z1606,Z5646,Z1606,Z1606⟩,⟨Z2594,Z6512,Z2594,Z2594⟩,⟨Z3437,(R (R Z7034 u6 6) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z760 15),Z5001,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1855 104),Z5805,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u63 Z2814 63),(R Z6686 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3633,(R (R Z7332 u83 83) u92 92),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R (R Z7391 u83 83) u122 122),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),Z5054,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1912,(R (R Z5865 u48 48) u112 112),Z1912,Z1912⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6718 u6 6) u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3866,(R Z7633 u92 92),Z300⟩,⟨(R Z1287 u81 81),(R Z5351 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u106 Z2164 106),(R Z6072 u6 6),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u63 Z3127 63),(R (R Z6845 u68 68) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z499,(R (R Z4540 u48 48) u112 112),(R Z7726 u122 122),Z499⟩,⟨Z1500,Z5520,Z1500,Z1500⟩,⟨Z2356,Z6326,Z2356,Z2356⟩,⟨(R u127 Z3291 127),(R (R Z6972 u6 6) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z694,Z4906,Z694,Z694⟩,⟨(R Z1733 u42 42),(R (R Z5694 u48 48) u112 112),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2672 u20 20),(R Z6560 u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3519,(R Z7107 u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3729,(R (R Z7431 u92 92) u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5111 u48 48) u112 112),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1956,(R (R Z5968 u68 68) u83 83),Z1956,Z1956⟩,⟨(R u113 Z2952 113),(R Z6739 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3988 u86 86),(R (R Z7651 u92 92) u122 122),(R u79 Z346 79)⟩,⟨(R u82 Z1322 82),(R Z5379 u86 86),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2218,(R (R Z6098 u6 6) u122 122),Z2218,Z2218⟩,⟨Z3186,(R (R (R Z6878 u68 68) u110 110) u116 116),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4712 u48 48) u112 112),(R Z7747 u122 122),(R u79 Z545 79)⟩,⟨Z1516,Z5556,Z1516,Z1516⟩,⟨(R u49 Z2509 49),(R Z6440 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,(R (R Z6991 u6 6) u122 122),Z3327,Z3327⟩⟩,⟨⟨(R Z723 u110 110),(R (R (R Z4948 u48 48) u86 86) u112 112),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1789,(R (R Z5728 u48 48) u112 112),Z1789,Z1789⟩,⟨(R u113 Z2744 113),Z6611,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3555,(R Z7127 u122 122),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z152,Z3773,(R Z7568 u92 92),Z152⟩,⟨(R u88 Z1159 88),(R (R Z5153 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2009 104),(R (R Z6016 u68 68) u110 110),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3024 63),(R Z6791 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4173 u48 48) u112 112),(R (R Z7679 u92 92) u116 116),(R u1 Z411 1)⟩,⟨Z1397,Z5422,Z1397,Z1397⟩,⟨Z2252,Z6152,Z2252,Z2252⟩,⟨(R (R Z3229 u110 110) u122 122),(R Z6899 u6 6),(R (R Z3229 u110 110) u122 122),(R (R Z3229 u110 110) u122 122)⟩⟩,⟨⟨Z588,(R (R Z4809 u48 48) u112 112),(R (R Z7795 u116 116) u122 122),Z588⟩,⟨(R Z1548 u86 86),(R (R Z5604 u48 48) u112 112),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2537 113),(R (R Z6480 u92 92) u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,(R Z7014 u6 6),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z747 79),Z4978,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1826,Z5777,Z1826,Z1826⟩,⟨Z2787,Z6667,Z2787,Z2787⟩,⟨Z3594,(R Z7170 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3828,(R Z7594 u116 116),(R u65 Z237 65)⟩,⟨Z1254,(R Z5317 u86 86),Z1254,Z1254⟩,⟨(R u104 Z2079 104),(R Z6050 u6 6),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3085,(R (R (R Z6825 u68 68) u92 92) u110 110),Z3085,Z3085⟩⟩,⟨⟨Z471,Z4376,(R Z7696 u122 122),Z471⟩,⟨Z1464,(R (R Z5477 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2295,(R Z6250 u83 83),Z2295,Z2295⟩,⟨(R u127 Z3254 127),(R (R Z6934 u6 6) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4864 u48 48) u112 112),(R (R (R Z7850 u110 110) u116 116) u122 122),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),Z5650,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2607 49),(R Z6521 u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3454,(R (R Z7056 u83 83) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5008 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1874,(R (R Z5813 u48 48) u112 112),Z1874,Z1874⟩,⟨(R u63 Z2826 63),(R (R Z6692 u110 110) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,(R (R (R Z7339 u83 83) u92 92) u110 110),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R Z7411 u92 92),(R u65 Z24 65)⟩,⟨Z1026,(R Z5076 u86 86),Z1026,Z1026⟩,⟨Z1920,(R (R Z5871 u48 48) u112 112),Z1920,Z1920⟩,⟨(R u104 Z2888 104),(R (R Z6722 u6 6) u68 68),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3876,(R Z7638 u92 92),(R u15 Z309 15)⟩,⟨Z1292,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1292,Z1292⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6082 u6 6),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u127 Z3151 127),(R Z6850 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4576 u48 48) u112 112),(R Z7730 u116 116),(R u106 Z503 106)⟩,⟨Z1504,Z5531,Z1504,Z1504⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z6339 u116 116),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u127 Z3297 127),(R (R Z6977 u6 6) u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z702,Z4912,Z702,Z702⟩,⟨(R Z1737 u42 42),(R (R Z5703 u48 48) u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2706 49),(R Z6566 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3528,(R Z7113 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3737,Z7445,(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R (R Z1097 u6 6) u18 18) u24 24),Z5125,(R (R (R Z1097 u6 6) u18 18) u24 24),(R (R (R Z1097 u6 6) u18 18) u24 24)⟩,⟨(R u104 Z1963 104),(R (R Z5982 u68 68) u92 92),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2958 113),(R (R Z6747 u68 68) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z4012,(R Z7658 u92 92),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1343,(R Z5388 u86 86),Z1343,Z1343⟩,⟨Z2225,(R Z6108 u83 83),Z2225,Z2225⟩,⟨Z3196,(R (R Z6883 u68 68) u122 122),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),Z4728,Z7761,(R u79 Z556 79)⟩,⟨Z1520,(R (R Z5577 u48 48) u112 112),Z1520,Z1520⟩,⟨(R u49 Z2515 49),(R Z6453 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3335,(R (R Z6997 u6 6) u110 110),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z730 15),Z4954,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1800,Z5746,Z1800,Z1800⟩,⟨Z2755,(R Z6619 u116 116),Z2755,Z2755⟩,⟨Z3561,(R Z7134 u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3795,(R (R Z7575 u92 92) u116 116),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5164,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 Z2057 104),(R Z6022 u68 68),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u127 Z3049 127),(R Z6808 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4264 u86 86),(R (R Z7683 u92 92) u110 110),(R u1 Z426 1)⟩,⟨Z1404,Z5432,Z1404,Z1404⟩,⟨(R Z2266 u42 42),(R Z6159 u116 116),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3235 63),(R (R (R Z6920 u6 6) u83 83) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z4822 u48 48) u112 112),(R Z7815 u116 116),(R (R Z612 u68 68) u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5608,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6488 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3415,(R (R Z7026 u6 6) u122 122),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z751 79),Z4982,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1833,(R (R Z5785 u48 48) u112 112),Z1833,Z1833⟩,⟨(R Z2801 u86 86),(R Z6675 u110 110),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3614,(R Z7297 u83 83),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z275,Z3832,Z7606,Z275⟩,⟨Z1260,(R Z5329 u86 86),Z1260,Z1260⟩,⟨Z2083,(R (R Z6054 u6 6) u92 92),Z2083,Z2083⟩,⟨Z3091,(R Z6829 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R Z483 u42 42),Z4424,(R Z7702 u116 116),(R Z483 u42 42)⟩,⟨Z1471,Z5486,Z1471,Z1471⟩,⟨Z2304,(R Z6260 u83 83),Z2304,Z2304⟩,⟨(R u127 Z3258 127),(R Z6944 u6 6),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4874,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1655 u92 92),(R (R Z5659 u48 48) u112 112),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2634 113),Z6528,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,(R Z7063 u83 83),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z789 79),Z5012,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1892,Z5826,Z1892,Z1892⟩,⟨(R u127 Z2840 127),(R Z6702 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3647,(R Z7344 u83 83),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R Z7354 u83 83),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5032 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1899,(R (R Z5853 u48 48) u112 112),Z1899,Z1899⟩,⟨(R u127 Z2852 127),(R (R Z6708 u116 116) u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z291,Z3849,(R Z7623 u110 110),Z291⟩,⟨Z1268,(R Z5339 u86 86),Z1268,Z1268⟩,⟨(R u106 Z2110 106),(R Z6060 u6 6),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z6835 u68 68) u110 110),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u106 Z489 106),Z4468,Z7710,(R u106 Z489 106)⟩,⟨Z1482,(R (R Z5505 u48 48) u112 112),Z1482,Z1482⟩,⟨Z2321,(R (R Z6282 u83 83) u116 116),Z2321,Z2321⟩,⟨Z3264,(R Z6965 u6 6),Z3264,Z3264⟩⟩,⟨⟨Z671,(R (R Z4898 u48 48) u112 112),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5668 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2659,Z6540,Z2659,Z2659⟩,⟨Z3467,Z7072,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,(R Z7420 u116 116),(R u65 Z32 65)⟩,⟨Z1048,(R Z5087 u86 86),Z1048,Z1048⟩,⟨Z1930,(R Z5942 u116 116),Z1930,Z1930⟩,⟨Z2912,(R (R (R Z6728 u6 6) u68 68) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z331 79),Z3881,(R Z7643 u92 92),(R u79 Z331 79)⟩,⟨Z1301,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1301,Z1301⟩,⟨Z2189,(R (R Z6088 u6 6) u110 110),Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R (R Z6855 u68 68) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4635 u48 48) u112 112),(R Z7737 u110 110),(R u15 Z517 15)⟩,⟨Z1509,Z5540,Z1509,Z1509⟩,⟨Z2401,Z6406,Z2401,Z2401⟩,⟨Z3319,(R Z6982 u6 6),Z3319,Z3319⟩⟩,⟨⟨Z711,Z4920,Z711,Z711⟩,⟨(R u106 Z1756 106),Z5715,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2727 113),(R Z6587 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3536,Z7118,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3746,(R Z7458 u116 116),(R u1 Z100 1)⟩,⟨Z1129,Z5136,Z1129,Z1129⟩,⟨Z1990,(R Z5992 u68 68),Z1990,Z1990⟩,⟨Z2987,(R Z6780 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4036 u48 48) u112 112),(R Z7665 u92 92),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1366,(R Z5411 u86 86),Z1366,Z1366⟩,⟨Z2237,(R Z6124 u92 92),Z2237,Z2237⟩,⟨Z3212,(R Z6891 u6 6),Z3212,Z3212⟩⟩,⟨⟨Z573,Z4749,(R (R Z7767 u116 116) u122 122),Z573⟩,⟨Z1533,Z5585,Z1533,Z1533⟩,⟨(R u113 Z2527 113),(R Z6462 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3355,(R (R Z7005 u6 6) u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z739 15),Z4968,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1814,Z5752,Z1814,Z1814⟩,⟨Z2768,(R Z6628 u122 122),Z2768,Z2768⟩,⟨Z3578,Z7147,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3813,(R Z7585 u116 116),(R u1 Z212 1)⟩,⟨(R u88 Z1228 88),Z5186,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u104 Z2066 104),(R (R Z6028 u68 68) u122 122),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3061 127),(R (R Z6817 u68 68) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4300 u48 48) u86 86) u112 112),Z7688,(R u65 Z446 65)⟩,⟨(R Z1415 u20 20),(R (R Z5460 u48 48) u112 112),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2276,(R Z6166 u122 122),Z2276,Z2276⟩,⟨(R u63 Z3247 63),(R (R Z6926 u6 6) u83 83),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z4839,(R (R Z7843 u110 110) u116 116),(R (R Z617 u68 68) u92 92)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5628 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),Z6502,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3433,(R (R (R Z7031 u6 6) u110 110) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z757 79),Z4990,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1845 104),Z5793,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2806,Z6682,Z2806,Z2806⟩,⟨Z3619,(R (R Z7320 u83 83) u92 92),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R Z7360 u83 83),(R u1 Z12 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R Z5051 u48 48) u112 112),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1906,(R (R Z5859 u48 48) u112 112),Z1906,Z1906⟩,⟨Z2870,(R (R Z6713 u6 6) u68 68),Z2870,Z2870⟩⟩,⟨⟨(R Z297 u86 86),Z3861,(R Z7630 u116 116),(R Z297 u86 86)⟩,⟨(R Z1283 u81 81),(R Z5346 u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u106 Z2116 106),(R Z6067 u6 6),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6839 u68 68),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z496,(R (R Z4500 u48 48) u112 112),(R Z7723 u110 110),Z496⟩,⟨Z1496,Z5512,Z1496,Z1496⟩,⟨(R Z2344 u110 110),(R Z6302 u92 92),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3269 63),(R Z6969 u6 6),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z690,Z4902,Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5679,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2669 u20 20),(R Z6556 u110 110),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3505,Z7096,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R Z7426 u92 92),(R u1 Z39 1)⟩,⟨Z1065,Z5104,Z1065,Z1065⟩,⟨(R u104 Z1951 104),(R Z5958 u68 68),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2927 49),(R (R Z6736 u68 68) u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3885,(R (R Z7648 u92 92) u110 110),(R u79 Z341 79)⟩,⟨(R Z1314 u18 18),(R Z5376 u86 86),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2212,(R Z6094 u6 6),Z2212,Z2212⟩,⟨Z3175,(R (R Z6875 u68 68) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4680 u48 48) u112 112),Z7742,(R u79 Z539 79)⟩,⟨Z1513,Z5548,Z1513,Z1513⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6432,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,(R (R Z6988 u6 6) u110 110),Z3324,Z3324⟩⟩,⟨⟨(R Z720 u110 110),(R Z4941 u86 86),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1786,Z5722,Z1786,Z1786⟩,⟨(R u113 Z2738 113),Z6595,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R Z7124 u110 110),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R Z7486 u116 116),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),(R (R Z5144 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2004 104),(R Z6010 u68 68),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2991 u42 42),(R Z6787 u68 68),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4107 u48 48) u112 112),(R Z7676 u92 92),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1390 u92 92),(R Z5415 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2242,Z6140,Z2242,Z2242⟩,⟨(R (R Z3226 u110 110) u122 122),(R Z6896 u6 6),(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩⟩,⟨⟨Z581,(R Z4789 u86 86),Z7789,Z581⟩,⟨Z1542,Z5598,Z1542,Z1542⟩,⟨(R u113 Z2532 113),(R Z6474 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3393,(R Z7011 u6 6),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4975 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1820,Z5760,Z1820,Z1820⟩,⟨Z2776,(R Z6663 u116 116),Z2776,Z2776⟩,⟨Z3589,(R (R Z7167 u110 110) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3823,Z7589,(R u65 Z226 65)⟩,⟨Z1239,Z5191,Z1239,Z1239⟩,⟨(R u104 Z2075 104),(R (R Z6038 u6 6) u83 83),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3071,(R (R Z6821 u68 68) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),Z4340,(R Z7693 u110 110),(R u65 Z452 65)⟩,⟨(R Z1420 u20 20),Z5471,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u106 Z2284 106),(R Z6244 u83 83),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u127 Z3251 127),(R (R Z6930 u6 6) u83 83),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4856,(R (R Z7847 u116 116) u122 122),(R u15 Z630 15)⟩,⟨(R Z1627 u24 24),(R (R Z5647 u48 48) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2595 49),Z6514,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3439,(R (R (R Z7035 u6 6) u116 116) u122 122),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z761 15),Z5002,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z5807 u48 48) u112 112),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u63 Z2815 63),(R Z6687 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3635,(R (R Z7333 u83 83) u92 92),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R (R (R Z7392 u83 83) u110 110) u116 116),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),Z5055,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1917,Z5868,Z1917,Z1917⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6719 u6 6) u68 68) u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3868,(R Z7634 u92 92),(R u15 Z302 15)⟩,⟨Z1288,(R Z5352 u86 86),Z1288,Z1288⟩,⟨(R u106 Z2166 106),(R Z6078 u6 6),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u63 Z3128 63),(R Z6846 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4560,(R (R Z7727 u110 110) u116 116),(R u106 Z500 106)⟩,⟨Z1501,Z5521,Z1501,Z1501⟩,⟨Z2357,Z6330,Z2357,Z2357⟩,⟨(R u127 Z3292 127),(R (R Z6973 u6 6) u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z695 u6 6),Z4907,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1734 u42 42),Z5697,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2673 u20 20),Z6562,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3521,(R Z7108 u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3730,(R (R Z7433 u92 92) u122 122),(R u65 Z68 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5114,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1957,(R Z5970 u68 68),Z1957,Z1957⟩,⟨(R u113 Z2953 113),(R (R Z6744 u68 68) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,Z3992,(R Z7655 u92 92),Z349⟩,⟨(R u82 Z1331 82),(R Z5380 u86 86),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2219,(R (R Z6099 u6 6) u122 122),Z2219,Z2219⟩,⟨Z3188,(R (R (R Z6880 u68 68) u110 110) u122 122),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4716 u48 48) u112 112),(R Z7755 u110 110),(R u79 Z550 79)⟩,⟨Z1517,Z5558,Z1517,Z1517⟩,⟨(R u49 Z2510 49),Z6442,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,(R Z6992 u6 6),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z726 15),(R Z4950 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1796,Z5730,Z1796,Z1796⟩,⟨(R u113 Z2745 113),Z6612,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3557,Z7128,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z154,Z3774,(R Z7572 u92 92),Z154⟩,⟨(R Z1181 u83 83),Z5155,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u104 Z2010 104),(R (R Z6018 u68 68) u116 116),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3025 63),(R (R Z6792 u68 68) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4175 u48 48) u112 112),(R Z7680 u92 92),(R u1 Z414 1)⟩,⟨Z1398,(R (R Z5427 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2262,(R Z6155 u110 110),Z2262,Z2262⟩,⟨(R u63 Z3232 63),(R (R Z6900 u6 6) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z590,Z4813,(R Z7805 u116 116),Z590⟩,⟨(R Z1550 u86 86),Z5605,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6482 u92 92) u116 116),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3399,(R (R Z7015 u6 6) u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z748 79),Z4979,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1827,(R (R Z5779 u48 48) u112 112),Z1827,Z1827⟩,⟨Z2790,(R Z6670 u122 122),Z2790,Z2790⟩,⟨Z3595,(R (R Z7171 u116 116) u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3829,Z7595,(R u65 Z238 65)⟩,⟨Z1256,(R (R (R Z5323 u48 48) u86 86) u112 112),Z1256,Z1256⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z6051 u6 6),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨Z3086,(R (R (R Z6826 u68 68) u92 92) u116 116),Z3086,Z3086⟩⟩,⟨⟨Z480,Z4384,Z7697,Z480⟩,⟨Z1465,Z5478,Z1465,Z1465⟩,⟨Z2300,(R Z6254 u83 83),Z2300,Z2300⟩,⟨(R u127 Z3255 127),(R Z6936 u6 6),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4866,(R (R Z7852 u116 116) u122 122),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),Z5652,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2609 49),(R Z6522 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3455,(R Z7057 u83 83),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z785 79),Z5009,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1875,Z5814,Z1875,Z1875⟩,⟨Z2829,(R Z6695 u110 110),Z2829,Z2829⟩,⟨Z3642,(R (R Z7341 u83 83) u92 92),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3699,Z7412,(R u65 Z25 65)⟩,⟨Z1032,(R Z5077 u86 86),Z1032,Z1032⟩,⟨Z1922,Z5872,Z1922,Z1922⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6723 u6 6) u68 68),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z315 15),Z3877,(R (R Z7639 u92 92) u110 110),(R u15 Z315 15)⟩,⟨Z1294,(R Z5361 u86 86),Z1294,Z1294⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6083 u6 6),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u127 Z3152 127),(R Z6851 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4580,(R (R Z7731 u116 116) u122 122),(R u106 Z504 106)⟩,⟨Z1505,Z5532,Z1505,Z1505⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6340 u116 116),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u127 Z3299 127),(R (R (R Z6978 u6 6) u92 92) u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z703,Z4913,Z703,Z703⟩,⟨(R u106 Z1749 106),(R (R Z5704 u48 48) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2707 49),(R Z6567 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3530,(R (R Z7114 u92 92) u110 110),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z7448,Z88⟩,⟨(R (R Z1098 u18 18) u24 24),Z5126,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u104 Z1966 104),(R (R Z5984 u68 68) u92 92),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2961 u122 122),(R (R Z6764 u68 68) u83 83),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4020,(R (R Z7659 u92 92) u122 122),(R (R Z378 u24 24) u40 40)⟩,⟨Z1350,(R Z5389 u86 86),Z1350,Z1350⟩,⟨Z2229,Z6110,Z2229,Z2229⟩,⟨Z3197,(R (R Z6885 u6 6) u83 83),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),Z4737,(R Z7762 u122 122),(R u79 Z557 79)⟩,⟨Z1527,Z5580,Z1527,Z1527⟩,⟨(R u49 Z2518 49),(R Z6454 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3337,(R (R Z6998 u6 6) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4962 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1808,(R (R Z5747 u48 48) u112 112),Z1808,Z1808⟩,⟨Z2756,(R Z6620 u116 116),Z2756,Z2756⟩,⟨Z3563,Z7135,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3797,(R Z7576 u92 92),(R Z165 u20 20)⟩,⟨(R u88 Z1218 88),(R (R Z5168 u48 48) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2059 104),(R Z6023 u68 68),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z3050 127),(R Z6809 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4276 u86 86),(R (R (R Z7684 u92 92) u110 110) u122 122),(R u65 Z434 65)⟩,⟨Z1406,(R (R Z5439 u48 48) u112 112),Z1406,Z1406⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6160 u116 116),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u63 Z3237 63),(R (R Z6921 u6 6) u83 83),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z613 u68 68),Z4827,(R (R Z7816 u116 116) u122 122),(R Z613 u68 68)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5613 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z6490 u92 92) u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,(R (R Z7027 u6 6) u110 110),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z752 79),Z4983,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1834,Z5786,Z1834,Z1834⟩,⟨(R Z2802 u86 86),(R Z6676 u110 110),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3615,(R Z7298 u83 83),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z277,Z3842,(R Z7611 u122 122),Z277⟩,⟨Z1262,(R Z5330 u86 86),Z1262,Z1262⟩,⟨Z2096,(R (R Z6055 u6 6) u92 92),Z2096,Z2096⟩,⟨Z3092,(R Z6830 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R Z484 u42 42),Z4432,Z7703,(R Z484 u42 42)⟩,⟨Z1478,(R (R Z5495 u48 48) u112 112),Z1478,Z1478⟩,⟨Z2313,(R Z6264 u83 83),Z2313,Z2313⟩,⟨(R u127 Z3259 127),(R (R Z6945 u6 6) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4879 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1659,Z5661,Z1659,Z1659⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6530 u122 122),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3462,(R (R Z7065 u83 83) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z5017 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1893,(R (R Z5828 u48 48) u112 112),Z1893,Z1893⟩,⟨(R u127 Z2846 127),(R Z6703 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3649,(R Z7347 u83 83),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R Z7357 u83 83),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5034,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1900,Z5855,Z1900,Z1900⟩,⟨Z2855,(R Z6710 u122 122),Z2855,Z2855⟩⟩,⟨⟨(R Z294 u86 86),Z3854,(R Z7624 u116 116),(R Z294 u86 86)⟩,⟨Z1273,(R Z5341 u86 86),Z1273,Z1273⟩,⟨(R u106 Z2112 106),(R Z6062 u6 6),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R Z6836 u68 68) u116 116),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z491,Z4476,(R Z7719 u110 110),Z491⟩,⟨Z1490,Z5508,Z1490,Z1490⟩,⟨Z2341,(R Z6286 u83 83),Z2341,Z2341⟩,⟨(R u63 Z3265 63),(R Z6966 u6 6),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z677,(R (R Z4899 u48 48) u112 112),Z677,Z677⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5670,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2661,Z6546,Z2661,Z2661⟩,⟨Z3498,Z7073,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3716,(R Z7422 u122 122),(R (R u65 Z34 65) u81 81)⟩,⟨Z1049,Z5094,Z1049,Z1049⟩,⟨Z1932,(R (R Z5954 u6 6) u68 68),Z1932,Z1932⟩,⟨(R u49 Z2914 49),(R (R Z6729 u6 6) u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3882,(R Z7644 u92 92),(R u79 Z334 79)⟩,⟨Z1304,(R Z5371 u86 86),Z1304,Z1304⟩,⟨Z2191,(R (R Z6090 u6 6) u116 116),Z2191,Z2191⟩,⟨(R u127 Z3164 127),(R (R Z6859 u68 68) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4636 u48 48) u112 112),(R Z7738 u116 116),(R u15 Z518 15)⟩,⟨Z1510,Z5541,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6410,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z6984 u6 6),Z3320,Z3320⟩⟩,⟨⟨Z714,(R Z4938 u86 86),Z714,Z714⟩,⟨Z1761,Z5716,Z1761,Z1761⟩,⟨(R u113 Z2731 113),(R Z6588 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3538,Z7119,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R Z7476 u116 116),(R u1 Z101 1)⟩,⟨Z1141,Z5137,Z1141,Z1141⟩,⟨Z1993,(R Z5995 u68 68),Z1993,Z1993⟩,⟨(R Z2988 u42 42),(R (R Z6781 u68 68) u92 92),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u88 Z393 88),Z4040,(R (R Z7666 u92 92) u122 122),(R u88 Z393 88)⟩,⟨Z1383,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1383,Z1383⟩,⟨Z2238,Z6126,Z2238,Z2238⟩,⟨Z3218,(R Z6892 u6 6),Z3218,Z3218⟩⟩,⟨⟨Z576,(R (R Z4764 u48 48) u112 112),(R Z7768 u122 122),Z576⟩,⟨Z1536,Z5587,Z1536,Z1536⟩,⟨(R u113 Z2528 113),(R Z6464 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,(R (R Z7006 u6 6) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z741 15),Z4969,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1815,(R (R Z5757 u48 48) u112 112),Z1815,Z1815⟩,⟨Z2769,(R Z6659 u110 110),Z2769,Z2769⟩,⟨Z3579,(R Z7149 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3814,Z7586,(R u1 Z213 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5187 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u104 Z2068 104),(R Z6030 u6 6),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u127 Z3062 127),(R (R Z6818 u68 68) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4316,Z7689,(R u65 Z447 65)⟩,⟨(R Z1416 u20 20),Z5463,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2277,(R Z6168 u122 122),Z2277,Z2277⟩,⟨(R u127 Z3248 127),(R (R Z6927 u6 6) u83 83),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,(R (R Z4845 u48 48) u112 112),(R Z7844 u110 110),Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5630,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6504,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3434,(R (R Z7032 u6 6) u110 110),Z3434,Z3434⟩⟩,⟨⟨Z758,(R (R Z4998 u48 48) u112 112),Z758,Z758⟩,⟨Z1846,Z5802,Z1846,Z1846⟩,⟨(R u63 Z2808 63),Z6683,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3620,(R Z7322 u83 83),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R (R Z7361 u83 83) u122 122),(R u1 Z15 1)⟩,⟨Z935,(R (R Z5052 u48 48) u112 112),Z935,Z935⟩,⟨Z1907,(R (R Z5863 u48 48) u112 112),Z1907,Z1907⟩,⟨(R Z2880 u40 40),(R (R (R Z6715 u6 6) u68 68) u83 83),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z298 u86 86),Z3863,(R (R Z7631 u116 116) u122 122),(R Z298 u86 86)⟩,⟨(R Z1285 u81 81),(R (R (R Z5348 u48 48) u86 86) u112 112),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2125,(R Z6068 u6 6),Z2125,Z2125⟩,⟨(R (R (R Z3123 u92 92) u116 116) u122 122),(R Z6843 u68 68),(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z497,Z4504,(R Z7724 u116 116),Z497⟩,⟨Z1497,(R (R Z5517 u48 48) u112 112),Z1497,Z1497⟩,⟨(R Z2345 u110 110),(R Z6304 u92 92),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3271 63),(R (R Z6970 u6 6) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z692 u6 6),Z4903,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1712,(R (R Z5683 u48 48) u112 112),Z1712,Z1712⟩,⟨(R Z2670 u20 20),(R Z6558 u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3506,Z7097,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3725,(R Z7429 u92 92),(R u1 Z44 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5105,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u104 Z1953 104),(R Z5959 u68 68),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u49 Z2930 49),(R Z6737 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3886,(R (R Z7649 u92 92) u116 116),(R u79 Z343 79)⟩,⟨(R u82 Z1319 82),(R Z5377 u86 86),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2214,(R Z6095 u6 6),Z2214,Z2214⟩,⟨Z3177,(R Z6876 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z543 79),Z4684,Z7743,(R u79 Z543 79)⟩,⟨Z1514,Z5550,Z1514,Z1514⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6436 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,(R (R Z6989 u6 6) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z721 u110 110),(R Z4942 u86 86),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1787,Z5723,Z1787,Z1787⟩,⟨(R u113 Z2739 113),Z6596,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3543,(R Z7125 u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3769,(R (R Z7487 u116 116) u122 122),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1154 u24 24),Z5146,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2006 104),(R Z6012 u68 68),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3018,(R Z6788 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z406,(R (R Z4108 u48 48) u112 112),(R (R Z7677 u92 92) u122 122),Z406⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5417 u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2250,Z6146,Z2250,Z2250⟩,⟨(R Z3227 u110 110),(R (R Z6897 u6 6) u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z582,(R Z4791 u86 86),(R (R Z7791 u110 110) u116 116),Z582⟩,⟨Z1545,Z5599,Z1545,Z1545⟩,⟨(R u113 Z2534 113),(R Z6476 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3394,(R (R Z7012 u6 6) u110 110),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z745 79),Z4976,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1821,(R (R Z5764 u48 48) u112 112),Z1821,Z1821⟩,⟨Z2778,(R Z6664 u116 116),Z2778,Z2778⟩,⟨Z3591,(R Z7168 u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3826,Z7592,(R u65 Z227 65)⟩,⟨Z1241,Z5192,Z1241,Z1241⟩,⟨(R (R u104 Z2077 104) u112 112),(R (R Z6040 u6 6) u83 83),(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨Z3082,(R (R Z6823 u68 68) u92 92),Z3082,Z3082⟩⟩,⟨⟨Z455,(R (R Z4356 u48 48) u112 112),(R Z7694 u116 116),Z455⟩,⟨Z1447,Z5473,Z1447,Z1447⟩,⟨Z2288,(R (R Z6246 u83 83) u92 92),Z2288,Z2288⟩,⟨(R u127 Z3252 127),(R (R (R Z6931 u6 6) u83 83) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4857,(R Z7848 u122 122),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),(R (R Z5648 u48 48) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6518 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,(R (R Z7036 u6 6) u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z763 15),Z5003,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,(R (R Z5811 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u63 Z2820 63),(R Z6688 u122 122),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3637,(R (R Z7334 u83 83) u92 92),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R (R (R Z7394 u83 83) u110 110) u122 122),(R u65 Z21 65)⟩,⟨Z1023,Z5056,Z1023,Z1023⟩,⟨Z1918,(R (R Z5869 u48 48) u112 112),Z1918,Z1918⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6720 u6 6) u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3874,(R Z7635 u92 92),(R u15 Z305 15)⟩,⟨Z1289,(R Z5353 u86 86),Z1289,Z1289⟩,⟨(R u106 Z2171 106),(R Z6079 u6 6),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3137 63),(R (R Z6847 u68 68) u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4568,(R Z7728 u110 110),(R u106 Z501 106)⟩,⟨Z1502,Z5522,Z1502,Z1502⟩,⟨Z2358,Z6331,Z2358,Z2358⟩,⟨(R u127 Z3294 127),(R (R Z6974 u6 6) u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z696 u6 6),Z4908,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1735,(R (R Z5698 u48 48) u112 112),Z1735,Z1735⟩,⟨Z2700,Z6563,Z2700,Z2700⟩,⟨Z3524,(R Z7109 u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3733,Z7439,(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1075 u81 81),Z5116,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1960,(R Z5978 u68 68),Z1960,Z1960⟩,⟨(R u113 Z2955 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,Z4000,(R (R Z7656 u92 92) u110 110),Z353⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5381 u86 86),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2223,(R (R Z6100 u6 6) u122 122),Z2223,Z2223⟩,⟨Z3194,(R (R Z6881 u68 68) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4719 u48 48) u112 112),(R Z7759 u110 110),(R u79 Z551 79)⟩,⟨Z1518,(R (R Z5562 u48 48) u112 112),Z1518,Z1518⟩,⟨(R u49 Z2511 49),(R Z6450 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3331,(R Z6993 u6 6),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z727 15),(R Z4951 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1798,(R (R Z5739 u48 48) u112 112),Z1798,Z1798⟩,⟨Z2750,(R Z6615 u110 110),Z2750,Z2750⟩,⟨Z3559,Z7129,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z156,Z3793,(R Z7573 u92 92),Z156⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5156,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u104 Z2013 104),(R (R Z6019 u68 68) u116 116),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3037 63),(R (R Z6806 u68 68) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4176 u48 48) u112 112),(R (R Z7681 u92 92) u122 122),(R u1 Z415 1)⟩,⟨Z1400,Z5430,Z1400,Z1400⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6156 u110 110),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u63 Z3233 63),(R (R Z6917 u6 6) u83 83),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z595,Z4815,(R Z7809 u116 116),Z595⟩,⟨(R Z1551 u86 86),Z5606,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2541,(R (R Z6484 u92 92) u116 116),Z2541,Z2541⟩,⟨Z3412,(R (R Z7023 u6 6) u110 110),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z749 79),Z4980,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1828,(R (R Z5783 u48 48) u112 112),Z1828,Z1828⟩,⟨Z2793,(R Z6672 u122 122),Z2793,Z2793⟩,⟨Z3596,(R Z7172 u122 122),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3830,(R Z7596 u122 122),(R u65 Z239 65)⟩,⟨Z1257,(R Z5327 u86 86),Z1257,Z1257⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z6052 u6 6),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z3087,(R (R Z6827 u68 68) u92 92),Z3087,Z3087⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4407 u48 48) u112 112),Z7699,(R Z481 u42 42)⟩,⟨Z1468,Z5479,Z1468,Z1468⟩,⟨Z2302,(R Z6256 u83 83),Z2302,Z2302⟩,⟨(R u127 Z3256 127),(R Z6941 u6 6),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4870,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1646 88),Z5653,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2610 49),(R Z6524 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,(R Z7058 u83 83),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z786 79),Z5010,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1885,Z5816,Z1885,Z1885⟩,⟨(R u127 Z2834 127),(R Z6696 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3644,(R (R (R Z7342 u83 83) u92 92) u122 122),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3701,Z7413,(R u65 Z27 65)⟩,⟨Z1038,(R Z5078 u86 86),Z1038,Z1038⟩,⟨Z1923,(R Z5878 u6 6),Z1923,Z1923⟩,⟨(R u88 Z2900 88),(R (R Z6725 u6 6) u68 68),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z318 15),Z3878,(R (R Z7640 u92 92) u116 116),(R u15 Z318 15)⟩,⟨Z1295,(R Z5362 u86 86),Z1295,Z1295⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6084 u6 6),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u127 Z3153 127),(R (R Z6852 u68 68) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4608 u48 48) u112 112),(R Z7732 u122 122),(R u106 Z505 106)⟩,⟨Z1506,Z5533,Z1506,Z1506⟩,⟨(R (R Z2371 u42 42) u48 48),Z6343,(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,⟨(R Z3316 u112 112),(R (R (R Z6979 u6 6) u92 92) u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z705,(R (R Z4917 u48 48) u112 112),Z705,Z705⟩,⟨(R u106 Z1752 106),Z5707,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2713 49),Z6571,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3531,(R (R Z7115 u92 92) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3741,(R Z7450 u116 116),(R u1 Z89 1)⟩,⟨(R (R (R Z1099 u6 6) u18 18) u24 24),Z5127,(R (R (R Z1099 u6 6) u18 18) u24 24),(R (R (R Z1099 u6 6) u18 18) u24 24)⟩,⟨Z1969,(R Z5986 u68 68),Z1969,Z1969⟩,⟨Z2966,(R (R (R Z6767 u68 68) u83 83) u92 92),Z2966,Z2966⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z4028,(R Z7662 u92 92),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1355,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1355,Z1355⟩,⟨Z2230,Z6112,Z2230,Z2230⟩,⟨Z3199,(R Z6888 u6 6),Z3199,Z3199⟩⟩,⟨⟨Z562,Z4738,(R (R Z7763 u110 110) u116 116),Z562⟩,⟨Z1529,(R (R Z5581 u48 48) u112 112),Z1529,Z1529⟩,⟨(R u49 Z2524 49),(R Z6455 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3341,(R Z6999 u6 6),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z732 15),Z4964,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1809,(R (R Z5748 u48 48) u112 112),Z1809,Z1809⟩,⟨Z2757,Z6623,Z2757,Z2757⟩,⟨Z3566,(R Z7136 u122 122),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z194,Z3799,(R (R Z7577 u92 92) u122 122),Z194⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5171,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u104 Z2060 104),(R Z6024 u68 68),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z3051 127),(R Z6813 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4292 u86 86),(R (R Z7685 u92 92) u116 116),(R u65 Z437 65)⟩,⟨Z1407,Z5442,Z1407,Z1407⟩,⟨(R u106 Z2270 106),Z6162,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u63 Z3238 63),(R (R Z6922 u6 6) u83 83),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z614 u92 92),Z4828,(R Z7834 u116 116),(R Z614 u92 92)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5615,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z6491 u92 92) u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R (R Z7028 u6 6) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4987 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1838,Z5787,Z1838,Z1838⟩,⟨(R Z2803 u86 86),(R Z6678 u116 116),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3616,(R Z7302 u83 83),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z282,Z3843,(R Z7619 u110 110),Z282⟩,⟨Z1264,(R Z5331 u86 86),Z1264,Z1264⟩,⟨(R Z2104 u42 42),(R (R Z6056 u6 6) u92 92),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3093,(R Z6831 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R Z485 u42 42),Z4448,Z7707,(R Z485 u42 42)⟩,⟨Z1479,(R (R Z5499 u48 48) u112 112),Z1479,Z1479⟩,⟨Z2315,(R Z6272 u83 83),Z2315,Z2315⟩,⟨(R u127 Z3260 127),(R (R Z6959 u6 6) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4881,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5662,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,(R Z6532 u122 122),Z2652,Z2652⟩,⟨Z3463,(R Z7066 u83 83),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z792 79),Z5019,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1894,(R (R Z5832 u48 48) u112 112),Z1894,Z1894⟩,⟨(R u127 Z2847 127),(R Z6704 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3652,(R (R Z7349 u83 83) u110 110),Z3652,Z3652⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36970 ok36970)
