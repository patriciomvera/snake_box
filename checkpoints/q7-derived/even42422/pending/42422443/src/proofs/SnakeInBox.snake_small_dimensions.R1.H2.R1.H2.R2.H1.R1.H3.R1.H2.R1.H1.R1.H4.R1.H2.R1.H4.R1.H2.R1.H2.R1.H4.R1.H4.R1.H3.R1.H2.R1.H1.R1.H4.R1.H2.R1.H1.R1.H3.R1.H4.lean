import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s21749 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014320695902262) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 8265096203806836424750) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 8560090972305744085012) (lf 64327135158341) (lf 64327135158341)) (lf 136905775554745)) (node (node (lf 2885902347) (lf 927833891879370768) (lf 2885902347) (lf 2885902347)) (node (lf 133602945163411) (lf 1098953083654496264) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398294557) (lf 990882084149493796) (lf 51133398294557) (lf 51133398294557)) (lf 17249018081)) (node (node (lf 1946361877) (lf 7600833261072361553944) (lf 1946361877) (lf 1946361877)) (node (lf 4094124077) (lf 6051162634893771505672) (lf 4094124077) (lf 4094124077)) (node (lf 7852564517) (lf 1098979471933243440) (lf 7852564517) (lf 7852564517)) (lf 3211601)) (node (node (lf 1319063) (lf 1135026961187029020) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 909804095509233676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 990900775847247932) (lf 16040943791) (lf 16040943791)) (lf 107212584484888))) (node (node (node (lf 1335443) (lf 1008922875703066708) (lf 1335443) (lf 1335443)) (node (lf 33538393350187) (lf 9150666024534118629430) (lf 33538393350187) (lf 33538393350187)) (node (lf 16443482325) (lf 7453367392674450538516) (lf 16443482325) (lf 16443482325)) (lf 16980599019)) (node (node (lf 95117487743115) (lf 9297933711458680799248) (lf 95117487743115) (lf 95117487743115)) (node (lf 7852154901) (lf 1098959680724262932) (lf 7852154901) (lf 7852154901)) (node (lf 139103053766869) (lf 8560280132286187012132) (lf 139103053766869) (lf 139103053766869)) (lf 3375385)) (node (node (lf 12282159251) (lf 8855274908481676066840) (lf 12282159251) (lf 12282159251)) (node (lf 17181376672) (lf 765686710691774472) (lf 17181376672) (lf 17181376672)) (node (lf 16040911047) (lf 990902974870536240) (lf 16040911047) (lf 16040911047)) (lf 3490145)) (node (node (lf 1319057) (lf 954858789789138990) (lf 1319057) (lf 1319057)) (node (lf 892941) (lf 909804095509331980) (lf 892941) (lf 892941)) (node (lf 7852679251) (lf 8560199085085080240196) (lf 7852679251) (lf 7852679251)) (lf 13087604764))) (node (node (node (lf 13221568645) (lf 1117015863829921888) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723173) (lf 9150666037728258162766) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798001593970114710) (lf 8560280123490093989908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609606975708)) (node (node (lf 11745222795) (lf 8855364976076177129488) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 111057050353724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843297) (lf 91266713354278) (lf 1843297) (lf 1843297)) (lf 3326245)) (node (node (lf 10268893333) (lf 9150666008041444212760) (lf 10268893333) (lf 10268893333)) (node (lf 47834057990151) (lf 8560199052099731406856) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803301) (lf 1098976173398392882) (lf 136905372803301) (lf 136905372803301)) (lf 3449251)) (node (node (lf 125905424130181) (lf 7895990184446622285868) (lf 125905424130181) (lf 125905424130181)) (node (lf 794703) (lf 990868891083964428) (lf 794703) (lf 794703)) (node (lf 8121131093) (lf 8560280153176907939914) (lf 8121131093) (lf 8121131093)) (lf 107213927809068))) (node (node (node (lf 11208417415) (lf 9150269686876188377104) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 9150593984532266614870) (lf 131403384971407) (lf 131403384971407)) (node (lf 104575551798932480008470554) (lf 1044925280483147812) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 2056439)) (node (node (lf 87970662170760) (lf 9298239956233342550032) (lf 87970662170760) (lf 87970662170760)) (node (lf 16711622839) (lf 945866978798223434) (lf 16711622839) (lf 16711622839)) (node (lf 1990887) (lf 891806189405831210) (lf 1990887) (lf 1990887)) (lf 3440955)) (node (node (lf 14698373275) (lf 1116988373152940060) (lf 14698373275) (lf 14698373275)) (node (lf 1630345) (lf 738667308729532428) (lf 1630345) (lf 1630345)) (node (lf 15772246187) (lf 1044936275599523896) (lf 15772246187) (lf 15772246187)) (lf 107212047613968)) (node (node (lf 8486322021408760414342) (lf 8855419034664868462636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020455122562727954) (lf 8117315071340380995604) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16712130775) (lf 1080958476085461027)))) (node (node (node (node (lf 1106053) (lf 1080971125435793466) (lf 1106053) (lf 1106053)) (node (lf 102816082665643) (lf 9298167915131978907694) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132995510293) (lf 7231952420594004721684) (lf 51132995510293) (lf 51132995510293)) (lf 17249018101)) (node (node (lf 11476770955) (lf 1116985076229275664) (lf 11476770955) (lf 11476770955)) (node (lf 1089971177395601554) (lf 882782499154460684) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510321749) (lf 7748515306650433257508) (lf 6510321749) (lf 6510321749)) (lf 2105569)) (node (node (lf 83572884127876) (lf 9150359763266782461976) (lf 83572884127876) (lf 83572884127876)) (node (lf 68723570860061) (lf 630578721870413832) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241445) (lf 120952453562416) (lf 15638241445) (lf 15638241445)) (lf 3162451)) (node (node (lf 1269903) (lf 1117024657037197340) (lf 1269903) (lf 1269903)) (node (lf 614413) (lf 76973062094860) (lf 614413) (lf 614413)) (node (lf 8855513644349823500462) (lf 1044946171204288572) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 878301993096364056))) (node (node (node (lf 872488965) (lf 1135023667417153620) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 9298167921729048674362) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443416725) (lf 882786898073387028) (lf 16443416725) (lf 16443416725)) (lf 16846315707)) (node (node (lf 774698310208405636) (lf 8855220860888101011472) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3825508373) (lf 1044925280483532836) (lf 3825508373) (lf 3825508373)) (node (lf 138553499295962) (lf 1098968476817391652) (lf 138553499295962) (lf 138553499295962)) (lf 3375389)) (node (node (lf 14429905047) (lf 8265096191712208519192) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 74774038839304) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 1098993765584617520) (lf 15503777959) (lf 15503777959)) (lf 3195235)) (node (node (lf 303139) (lf 1008919577503727694) (lf 303139) (lf 303139)) (node (lf 7315628045) (lf 7453367388276404027404) (lf 7315628045) (lf 7315628045)) (node (lf 16443662547) (lf 9002956971651933814852) (lf 16443662547) (lf 16443662547)) (lf 102265520603164))) (node (node (node (lf 11074183301) (lf 1117024662070427760) (lf 11074183301) (lf 11074183301)) (node (lf 11611226276) (lf 8855401042256591503444) (lf 11611226276) (lf 11611226276)) (node (lf 1843415) (lf 9003056024455457079316) (lf 1843415) (lf 1843415)) (lf 139105000128732)) (node (node (lf 13892968591) (lf 8265096187314162008080) (lf 13892968591) (lf 13892968591)) (node (lf 828762948696850582) (lf 891820484734795844) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1153045214564941984) (lf 990883184735125542) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506479)) (node (node (lf 101715094446217) (lf 95668786282524) (lf 101715094446217) (lf 101715094446217)) (node (lf 12027736550504384708614) (lf 1098953083654602760) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712081641) (lf 8117459203021131530290) (lf 16712081641) (lf 16712081641)) (lf 3375485)) (node (node (lf 1026913085091496068) (lf 8264961094718503436332) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6510206993) (lf 738671705970737172) (lf 6510206993) (lf 6510206993)) (node (lf 139104933028069) (lf 990907373990936658) (lf 139104933028069) (lf 139104933028069)) (lf 113262785265742))) (node (node (node (lf 1188959098322862084) (lf 819734300642738192) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130853629116558) (lf 9150666047623862812768) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510733373595) (lf 801730897652367396) (lf 121510733373595) (lf 121510733373595)) (lf 1153058960071049438)) (node (node (lf 5570207763) (lf 783709901133414424) (lf 5570207763) (lf 5570207763)) (node (lf 16711622809) (lf 1098989367538212938) (lf 16711622809) (lf 16711622809)) (node (lf 1990851) (lf 93465736609834) (lf 1990851) (lf 1990851)) (lf 3178821)) (node (node (lf 85837127663781805736280084) (lf 1080966172666970140) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1908873) (lf 9002749775282748817420) (lf 1908873) (lf 1908873)) (node (lf 7584194605) (lf 882806689282687032) (lf 7584194605) (lf 7584194605)) (lf 878296495001272336)) (node (node (lf 128104447402149) (lf 9150666019036560490540) (lf 128104447402149) (lf 128104447402149)) (node (lf 133605361361107) (lf 81367887380500) (lf 133605361361107) (lf 133605361361107)) (lf 16577781975) (lf 1135001675037114412)))) (node (node (node (node (lf 1597573) (lf 954876383787122766) (lf 1597573) (lf 1597573)) (node (lf 129205167038635) (lf 8265069186607118663734) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916741) (lf 828743702544842772) (lf 14295916741) (lf 14295916741)) (lf 17249018089)) (node (node (lf 11476885643) (lf 6862963493724590800912) (lf 11476885643) (lf 11476885643)) (node (lf 3825623077) (lf 76973062479884) (lf 3825623077) (lf 3825623077)) (node (lf 6510321693) (lf 9002893903664964468772) (lf 6510321693) (lf 6510321693)) (lf 3219847)) (node (node (lf 116558232961156) (lf 8264925054926368129048) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723570745373) (lf 666607515668217864) (lf 68723570745373) (lf 68723570745373)) (node (lf 1099005867796758692) (lf 909834881834975280) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3359063)) (node (node (lf 2214830105) (lf 837764099965665324) (lf 2214830105) (lf 2214830105)) (node (lf 7315628107) (lf 9002812825677532119052) (lf 7315628107) (lf 7315628107)) (node (lf 7584194609) (lf 1098993765584617532) (lf 7584194609) (lf 7584194609)) (lf 963877532842246168))) (node (node (node (lf 1409392645) (lf 1135024766928781398) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964941) (lf 8043744299713359953998) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002017000365523092) (lf 9002902902068126203924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727329366109)) (node (node (lf 1140973579) (lf 7822239221555506102288) (lf 1140973579) (lf 1140973579)) (node (lf 7852236837) (lf 107758515421232) (lf 7852236837) (lf 7852236837)) (node (lf 794719) (lf 882796790993518630) (lf 794719) (lf 794719)) (lf 3522845)) (node (node (lf 18143619751945) (lf 8043744270026546003992) (lf 18143619751945) (lf 18143619751945)) (node (lf 1728707) (lf 9002812823478508863496) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 127550597431344) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3228009)) (node (node (lf 1351843) (lf 1080987067146436704) (lf 1351843) (lf 1351843)) (node (lf 113813078204559) (lf 882782500026875916) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 1044942872938086468) (lf 16309182643) (lf 16309182643)) (lf 123156241842204))) (node (node (node (lf 1105927) (lf 684626310076760080) (lf 1105927) (lf 1105927)) (node (lf 11611177100) (lf 9298167936022699835476) (lf 11611177100) (lf 11611177100)) (node (lf 2040021) (lf 765702099828031524) (lf 2040021) (lf 2040021)) (lf 1007735)) (node (node (lf 26939175837705) (lf 8043744265628499492880) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107986125593821334) (lf 1044942872669577284) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 942187) (lf 93462515286058) (lf 942187) (lf 942187)) (lf 3375413)) (node (node (lf 6789122479188201341064) (lf 927836086473162780) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15503909063) (lf 666609714691473420) (lf 15503909063) (lf 15503909063)) (node (lf 9150666052579048063144) (lf 9003001997752602951730) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539325)) (node (node (lf 10846928735012479320070) (lf 8855274919476792344620) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 925713) (lf 7231862348601457147924) (lf 925713) (lf 925713)) (node (lf 1135043461982863572) (lf 1098999263142969436) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 123158389915744))) (node (node (node (lf 9731907717) (lf 963849490866077712) (lf 9731907717) (lf 9731907717)) (node (lf 62125695672337) (lf 666607518017028104) (lf 62125695672337) (lf 62125695672337)) (node (lf 9224371956933029675162) (lf 9002812838871671652388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658034801)) (node (node (lf 12013707411) (lf 1116976278524887064) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 1098993765584724050) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315726437) (lf 828760191729549360) (lf 7315726437) (lf 7315726437)) (lf 3342661)) (node (node (lf 270363) (lf 1008922871206674460) (lf 270363) (lf 270363)) (node (lf 58829979639883) (lf 6789167508031340363788) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 1044936275868319800) (lf 7584211023) (lf 7584211023)) (lf 954870333050617872)) (node (node (lf 128105521160357) (lf 7896026214343152943150) (lf 128105521160357) (lf 128105521160357)) (node (lf 8929206034056162730178) (lf 1044916484390125588) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 2039929) (lf 1008901984982138926)))) (node (node (node (node (lf 1597575) (lf 1080977173353726030) (lf 1597575) (lf 1597575)) (node (lf 8633913990596238000266) (lf 9298122883533751631926) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510330785941) (lf 1044916484390223892) (lf 121510330785941) (lf 121510330785941)) (lf 8389615707)) (node (node (lf 24740957921293) (lf 8043555114444149587984) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094058517) (lf 909808494965243924) (lf 4094058517) (lf 4094058517)) (node (lf 68725718556701) (lf 8560199067492894195748) (lf 68725718556701) (lf 68725718556701)) (lf 3178761)) (node (node (lf 5838675991) (lf 8264961083723387158552) (lf 5838675991) (lf 5838675991)) (node (lf 1507488) (lf 6567779555349635563528) (lf 1507488) (lf 1507488)) (node (lf 6912794663) (lf 107759387836464) (lf 6912794663) (lf 6912794663)) (lf 3318163)) (node (node (lf 6509830169) (lf 1008900885806055468) (lf 6509830169) (lf 6509830169)) (node (lf 892997) (lf 8560117989505461846028) (lf 892997) (lf 892997)) (node (lf 16175186152) (lf 1099005860212703292) (lf 16175186152) (lf 16175186152)) (lf 1080953530968047640))) (node (node (node (lf 4630814725) (lf 1117012567442522202) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350157) (lf 8265123242996786741326) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134423) (lf 909808495837659156) (lf 14430134423) (lf 14430134423)) (lf 114852675792889672121417788)) (node (node (lf 9731956875) (lf 9150404794865009737744) (lf 9731956875) (lf 9731956875)) (node (lf 11363716799950965997588) (lf 7248535600) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1843423) (lf 882796790993616934) (lf 1843423) (lf 1843423)) (lf 3178789)) (node (node (lf 10330428896601853558792) (lf 9298140881439586730008) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11953940565910645915652) (lf 882780298319200264) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361844068098148) (lf 9002839868166017318962) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3252619)) (node (node (lf 1351717) (lf 1135043456814514296) (lf 1351717) (lf 1351717)) (node (lf 999912930287337614) (lf 8560199054298754662412) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389566579) (lf 9003002008747719229510) (lf 8389566579) (lf 8389566579)) (lf 136352529055772))) (node (node (node (lf 11208302727) (lf 7600743184681767469072) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 8855419057754612645974) (lf 26941189316623) (lf 26941189316623)) (node (lf 2039961) (lf 828752495148138532) (lf 2039961) (lf 2039961)) (lf 2105595)) (node (node (lf 79724190736521) (lf 8855446040869469945872) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279136281) (lf 990900776048754758) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 801734196187250730) (lf 1990885) (lf 1990885)) (lf 3424567)) (node (node (lf 6107389979) (lf 819750793317302300) (lf 6107389979) (lf 6107389979)) (node (lf 1630405) (lf 666609717912698892) (lf 1630405) (lf 1630405)) (node (lf 16040943819) (lf 891813885987225656) (lf 16040943819) (lf 16040943819)) (lf 3441023)) (node (node (lf 96218610196615) (lf 9150512896649229615148) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033618231379) (lf 738671709997269012) (lf 50033618231379) (lf 50033618231379)) (lf 8121147479) (lf 783720904101576748))) (node (node (node (lf 11342651529) (lf 1116971880478375952) (lf 11342651529) (lf 11342651529)) (node (lf 1466419) (lf 882780300131205128) (lf 1466419) (lf 1466419)) (node (lf 6510321755) (lf 9002839860469435924516) (lf 6510321755) (lf 6510321755)) (lf 17249050865)) (node (node (lf 12013756563) (lf 1080956279747117080) (lf 12013756563) (lf 12013756563)) (node (lf 137451504287914) (lf 127550597431391) (lf 137451504287914) (lf 137451504287914)) (node (lf 7852630117) (lf 97863783039024) (lf 7852630117) (lf 7852630117)) (lf 3260743)) (node (node (lf 778267) (lf 981902372551442460) (lf 778267) (lf 778267)) (node (lf 1053962173398212802) (lf 828739301008605196) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194343) (lf 990899676335603772) (lf 16175194343) (lf 16175194343)) (lf 1080971122617221136)) (node (node (lf 1044936279962468516) (lf 8264979110216524578862) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1744981) (lf 801722101559345172) (lf 1744981) (lf 1744981)) (lf 13872496543863466164280) (lf 963877534855512118))))) (node (node (node (node (node (lf 155653) (lf 927848738104918074) (lf 155653) (lf 155653)) (node (lf 32438747504683) (lf 8855392014166615818286) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734814781461) (lf 801722104780570644) (lf 46734814781461) (lf 46734814781461)) (lf 16712130793)) (node (node (lf 5033517067) (lf 954855489643642896) (lf 5033517067) (lf 5033517067)) (node (lf 133603213598867) (lf 666609717040283660) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389369947) (lf 1044925280483246116) (lf 8389369947) (lf 8389369947)) (lf 2105593)) (node (node (lf 46731190542357) (lf 7822194189957278826520) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124061) (lf 630578717843881992) (lf 4094124061) (lf 4094124061)) (node (lf 6778560549) (lf 107756703416368) (lf 6778560549) (lf 6778560549)) (lf 3244369)) (node (node (lf 1319055) (lf 1080987063388209180) (lf 1319055) (lf 1319055)) (node (lf 614469) (lf 945832893065068556) (lf 614469) (lf 614469)) (node (lf 16040911055) (lf 1044943972181000252) (lf 16040911055) (lf 16040911055)) (lf 107213659242520))) (node (node (node (lf 1597587) (lf 1008922877850550356) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 9298276005921082507318) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832803989) (lf 7748515297854340235284) (lf 14832803989) (lf 14832803989)) (lf 16980599003)) (node (node (lf 95117487743109) (lf 6715398548333900709904) (lf 95117487743109) (lf 95117487743109)) (node (lf 4094107685) (lf 90166329212964) (lf 4094107685) (lf 4094107685)) (node (lf 139103322218709) (lf 990882085223497764) (lf 139103322218709) (lf 139103322218709)) (lf 3408153)) (node (node (lf 14429642899) (lf 7896134288639582126104) (lf 14429642899) (lf 14429642899)) (node (lf 1597507) (lf 828737101985349640) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 111057922768944) (lf 16040911015) (lf 16040911015)) (lf 3514795)) (node (node (lf 15100813457) (lf 1008901985317683246) (lf 15100813457) (lf 15100813457)) (node (lf 7315628101) (lf 1044912086343712780) (lf 7315628101) (lf 7315628101)) (node (lf 7718199347) (lf 909834884116725828) (lf 7718199347) (lf 7718199347)) (lf 94568939094044))) (node (node (node (lf 10000375941) (lf 1117015865977405536) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 9298239990318203011150) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101255893) (lf 990873289130475540) (lf 15101255893) (lf 15101255893)) (lf 140754468946164)) (node (node (lf 13892706443) (lf 9150512881256066826256) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 115455096930364) (lf 101717107957927) (lf 101717107957927)) (node (lf 12987084341976450695200) (lf 1098969576328626214) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3162407)) (node (node (lf 10268893321) (lf 9298239960631389061144) (lf 10268893321) (lf 10268893321)) (node (lf 12027736550504854511682) (lf 990866692060708872) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145189) (lf 8117450195821876772914) (lf 16175145189) (lf 16175145189)) (lf 3506553)) (node (node (lf 774711505958748292) (lf 8264925065921484406828) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 925775) (lf 1044912086612508684) (lf 925775) (lf 925775)) (node (lf 8389566549) (lf 9003002010946742485066) (lf 8389566549) (lf 8389566549)) (lf 95668787241006))) (node (node (node (lf 13356032135) (lf 92368640638992) (lf 13356032135) (lf 13356032135)) (node (lf 96218677297294) (lf 9298167937122211463254) (lf 96218677297294) (lf 96218677297294)) (node (lf 104576584825608357357895706) (lf 90167201628196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056431)) (node (node (lf 87970662154376) (lf 9298275985030361579536) (lf 87970662154376) (lf 87970662154376)) (node (lf 101717107875993) (lf 990902975072010314) (lf 101717107875993) (lf 101717107875993)) (node (lf 1892547) (lf 909820588183748650) (lf 1892547) (lf 1892547)) (lf 3506491)) (node (node (lf 33537051025421) (lf 1135002771930857500) (lf 33537051025421) (lf 33537051025421)) (node (lf 1908933) (lf 7231862344203410636812) (lf 1908933) (lf 1908933)) (node (lf 1126030764498567338) (lf 101162318004280) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 92369916657680)) (node (node (lf 8486322024707295297670) (lf 8855446056262632734764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222074355730) (lf 765693304540315668) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16712130743) (lf 1080958479508570156)))) (node (node (node (node (lf 1138821) (lf 1116999922454822970) (lf 1138821) (lf 1138821)) (node (lf 96218878664843) (lf 9150666020136072118318) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327672045589) (lf 7748461254658811691028) (lf 64327672045589) (lf 64327672045589)) (lf 16712114409)) (node (node (lf 13624254603) (lf 1134999474738790416) (lf 13624254603) (lf 13624254603)) (node (lf 1089973376418857106) (lf 909804096918732812) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057749) (lf 8117450188125295378468) (lf 68725987057749) (lf 68725987057749)) (lf 3162371)) (node (node (lf 954846693886673028) (lf 6715398552731947221016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094009373) (lf 6051198663690790535176) (lf 4094009373) (lf 4094009373)) (node (lf 16443547845) (lf 127550328635440) (lf 16443547845) (lf 16443547845)) (lf 3195219)) (node (node (lf 1237135) (lf 1135039055815114780) (lf 1237135) (lf 1237135)) (node (lf 6241738821) (lf 1098955282677366796) (lf 6241738821) (lf 6241738821)) (node (lf 1974385) (lf 111057922768956) (lf 1974385) (lf 1974385)) (lf 878304192119652376))) (node (node (node (lf 1409359877) (lf 1008923975214694486) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964965) (lf 7896161339924160348238) (lf 59926403964965) (lf 59926403964965)) (node (lf 134705007206597) (lf 9002893894868871446548) (lf 134705007206597) (lf 134705007206597)) (lf 16846250203)) (node (node (lf 94567664820362) (lf 9150368766067990708240) (lf 94567664820362) (lf 94567664820362)) (node (lf 7852204069) (lf 90167202013220) (lf 7852204069) (lf 7852204069)) (node (lf 138553297944788) (lf 765703200144965670) (lf 138553297944788) (lf 138553297944788)) (lf 3391773)) (node (node (lf 7896026202252887867526) (lf 8855392002071987912728) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1614019) (lf 1098953083654111240) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1044956066809086000) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309923)) (node (node (lf 319523) (lf 1080977171541786702) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 7748515293456293724172) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 8560280149878373056580) (lf 16443662515) (lf 16443662515)) (lf 113262784528412))) (node (node (node (lf 13221666949) (lf 1135039058432458864) (lf 13221666949) (lf 13221666949)) (node (lf 95119165653132) (lf 8265123246295321624660) (lf 95119165653132) (lf 95119165653132)) (node (lf 2040023) (lf 1098959680724369428) (lf 2040023) (lf 2040023)) (lf 140754468896988)) (node (node (lf 1187857) (lf 8855391997673941401616) (lf 1187857) (lf 1187857)) (node (lf 1107986675685277862) (lf 909834883244310596) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 843877) (lf 9003001991155533185062) (lf 843877) (lf 843877)) (lf 3178801)) (node (node (lf 12416393365) (lf 102265856147484) (lf 12416393365) (lf 12416393365)) (node (lf 14430101703) (lf 6051198665889813790732) (lf 14430101703) (lf 14430101703)) (node (lf 136905372803241) (lf 9002902918560800620594) (lf 136905372803241) (lf 136905372803241)) (lf 3391869)) (node (node (lf 1026915284114751620) (lf 8855256905078282829868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7583948817) (lf 6567779561946705330196) (lf 7583948817) (lf 7583948817)) (node (lf 139104664461525) (lf 9003002015344788996178) (lf 139104664461525) (lf 139104664461525)) (lf 116561320149076))) (node (node (node (lf 1188963496369373188) (lf 837748699420655632) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941189365777) (lf 9298240000213807661152) (lf 26941189365777) (lf 26941189365777)) (node (lf 138003407855819) (lf 7231925407792333471780) (lf 138003407855819) (lf 138003407855819)) (lf 8658067577)) (node (node (lf 5570453523) (lf 981868287690506264) (lf 5570453523) (lf 5570453523)) (node (lf 1116994424628641944) (lf 990907373118521426) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1990819) (lf 882798992701292586) (lf 1990819) (lf 1990819)) (lf 3195205)) (node (node (lf 85837127663781805736280076) (lf 963883575726948380) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127556637982856) (lf 747674507984289804) (lf 127556637982856) (lf 127556637982856)) (node (lf 8389500973) (lf 9002893914660080746552) (lf 8389500973) (lf 8389500973)) (lf 819744752043212816)) (node (node (lf 101716168335497) (lf 9298239971626505338924) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410819158163) (lf 882786895388868628) (lf 120410819158163) (lf 120410819158163)) (lf 16577781943) (lf 819750800632234030)))) (node (node (node (node (lf 1138823) (lf 963883583041880142) (lf 1138823) (lf 1138823)) (node (lf 6862972516324592599178) (lf 8855364996966898057270) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16443416787) (lf 9002839851673342902292) (lf 16443416787) (lf 16443416787)) (lf 141303956185273)) (node (node (lf 13624369291) (lf 7600833256674315042832) (lf 13624369291) (lf 13624369291)) (node (lf 3825623061) (lf 1098955282677751820) (lf 3825623061) (lf 3825623061)) (node (lf 68725987057693) (lf 8117459195324550135844) (lf 68725987057693) (lf 68725987057693)) (lf 3285391)) (node (node (lf 116558434312324) (lf 8855220865286147522584) (lf 116558434312324) (lf 116558434312324)) (node (lf 516155) (lf 7231790284410349322248) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 945863679390810160) (lf 1892455) (lf 1892455)) (lf 3424599)) (node (node (lf 2214830097) (lf 927836092513239084) (lf 2214830097) (lf 2214830097)) (node (lf 6241738765) (lf 828739301277106188) (lf 6241738765) (lf 6241738765)) (node (lf 7584161841) (lf 1044956066809086012) (lf 7584161841) (lf 7584161841)) (lf 981891931351760920))) (node (node (node (lf 2483134469) (lf 1008926174237950042) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350181) (lf 8265105228598277226574) (lf 33538393350181) (lf 33538393350181)) (node (lf 12618104422856248672278) (lf 7748542319452104507412) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 68727329366077)) (node (node (lf 3154255887) (lf 7896026197850478526480) (lf 3154255887) (lf 3154255887)) (node (lf 7852236821) (lf 120952655151152) (lf 7852236821) (lf 7852236821)) (node (lf 778331) (lf 91266713255974) (lf 778331) (lf 778331)) (lf 3359007)) (node (node (lf 31337759285257) (lf 8265105198911463276568) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 7231952413996934955016) (lf 1613893) (lf 1613893)) (node (lf 1621357445551800420) (lf 1099005860212703280) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3309929)) (node (node (lf 1368227) (lf 1117015864165466208) (lf 1368227) (lf 1368227)) (node (lf 131405532717199) (lf 9002893890470824935436) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224480056519836713138) (lf 9003056050843736145988) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 123158389325852))) (node (node (node (lf 2617319431) (lf 6346364587667236257808) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 9298239993616737894484) (lf 1433647) (lf 1433647)) (node (lf 1745049) (lf 765702100633337892) (lf 1745049) (lf 1745049)) (lf 1007711)) (node (node (lf 1140957193) (lf 8265105194513416765456) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 107759388057668) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 882798990016774186) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391797)) (node (node (lf 1269787) (lf 954857684640038940) (lf 1269787) (lf 1269787)) (node (lf 14430036103) (lf 7231790286609372577804) (lf 14430036103) (lf 14430036103)) (node (lf 1925227) (lf 9003056040948131495986) (lf 1925227) (lf 1925227)) (lf 3359103)) (node (node (lf 10847144907794593103878) (lf 7822347323339725979692) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7584096273) (lf 7748371182666264117268) (lf 7584096273) (lf 7584096273)) (node (lf 1117027414004498644) (lf 1099005860212736104) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 131952670957680))) (node (node (node (lf 11342520453) (lf 981863889643995152) (lf 11342520453) (lf 11342520453)) (node (lf 1369121227842879504) (lf 738665112055087112) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9224371956933029609626) (lf 828752495416639524) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658034785)) (node (node (lf 14161191059) (lf 1134990677302804504) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 1044956066809110620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 97860561813552) (lf 7852597349) (lf 7852597349)) (lf 3162439)) (node (node (lf 270359) (lf 1080980466318344220) (lf 270359) (lf 270359)) (node (lf 50033081278475) (lf 765688906493804556) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 891820483057057852) (lf 7584210991) (lf 7584210991)) (lf 963877532305375248)) (node (node (lf 128104447385737) (lf 8264961095818015064110) (lf 128104447385737) (lf 128104447385737)) (node (lf 8043744303020015894674) (lf 81371108605972) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 66528306077753) (lf 1008913530592428078)))) (node (node (node (node (lf 1204363) (lf 1117005970372755534) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 8265123229802647207990) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 117112149942421) (lf 81371108704276) (lf 117112149942421) (lf 117112149942421)) (lf 8389615675)) (node (node (lf 1946296333) (lf 8264916043329066860560) (lf 1946296333) (lf 1946296333)) (node (lf 7852236851) (lf 990873288258060308) (lf 7852236851) (lf 7852236851)) (node (lf 8389369885) (lf 909817291930681380) (lf 8389369885) (lf 8389369885)) (lf 3211529)) (node (node (lf 5838921751) (lf 8855256894083166552088) (lf 5838921751) (lf 5838921751)) (node (lf 2097336) (lf 6789140484234552836104) (lf 2097336) (lf 2097336)) (node (lf 16040927463) (lf 1098986069003108400) (lf 16040927463) (lf 16040927463)) (lf 3375457)) (node (node (lf 6509830161) (lf 1080958479844114476) (lf 6509830161) (lf 6509830161)) (node (lf 565261) (lf 828739304498331660) (lf 565261) (lf 565261)) (node (lf 17181843694) (lf 134148204101692) (lf 17181843694) (lf 17181843694)) (lf 1080971123154092056))) (node (node (node (lf 9463472261) (lf 1135026965952036954) (lf 9463472261) (lf 9463472261)) (node (lf 59927477755949) (lf 8855446074954330406990) (lf 59927477755949) (lf 59927477755949)) (node (lf 16577650887) (lf 9002920916466635718676) (lf 16577650887) (lf 16577650887)) (lf 114852675792886373586534460)) (node (node (lf 9731956871) (lf 8264979093723850162192) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 134148203995184) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 909818389160493094) (lf 1827035) (lf 1827035)) (lf 3195173)) (node (node (lf 10330428900450345598984) (lf 8855446045267516456984) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 15369674949) (lf 990866690986704904) (lf 15369674949) (lf 15369674949)) (node (lf 136905372803303) (lf 882803388063383602) (lf 136905372803303) (lf 136905372803303)) (lf 3375481)) (node (node (lf 10773348923200854310916) (lf 6715398563727063498796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1071978770998050958) (lf 909804097791148044) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867093) (lf 1044943972449714246) (lf 68727597867093) (lf 68727597867093)) (lf 138549404860444))) (node (node (node (lf 13355786375) (lf 7822104113566684741648) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 9150566962934502342742) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1117015867253227672) (lf 90163980402724) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 2105591)) (node (node (lf 88520417976457) (lf 9150593946049359642640) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120639513) (lf 1044943972181205062) (lf 8120639513) (lf 8120639513)) (node (lf 1876163) (lf 9002812842170206535722) (lf 1876163) (lf 1876163)) (lf 3506487)) (node (node (lf 12550627475) (lf 927837185984806940) (lf 12550627475) (lf 12550627475)) (node (lf 15637995717) (lf 9002677717688710758412) (lf 15637995717) (lf 15637995717)) (node (lf 16040943787) (lf 909828284765143096) (lf 16040943787) (lf 16040943787)) (lf 123156241842243)) (node (node (lf 127005338443943) (lf 8265096202707324796972) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033618214931) (lf 9002749779680795328532) (lf 50033618214931) (lf 50033618214931)) (lf 8121147447) (lf 819749701120606252))) (node (node (node (lf 6198790635083801870468) (lf 1134986279256293392) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3959873587) (lf 891787499385962504) (lf 3959873587) (lf 3959873587)) (node (lf 68725987057755) (lf 882795691481989156) (lf 68725987057755) (lf 68725987057755)) (lf 17249050849)) (node (node (lf 14161240211) (lf 1134999475275661336) (lf 14161240211) (lf 14161240211)) (node (lf 137451504287898) (lf 1099005860212703327) (lf 137451504287898) (lf 137451504287898)) (node (lf 7315693637) (lf 1098976173398310960) (lf 7315693637) (lf 7315693637)) (lf 3293511)) (node (node (lf 778263) (lf 1008923970718318620) (lf 778263) (lf 778263)) (node (lf 981897982089117834) (lf 76969840869388) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194319) (lf 1044942872669356092) (lf 16175194319) (lf 16175194319)) (lf 1116999919636250640)) (node (node (lf 1044928033423917192) (lf 7822347324439237607470) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51132995625029) (lf 7231925398996240449556) (lf 51132995625029) (lf 51132995625029)) (lf 13872528070710259417144) (lf 1008906383028650038))))) (node (node (node (node (node (lf 155655) (lf 1008908582051905594) (lf 155655) (lf 155655)) (node (lf 58827831894059) (lf 8855446057362144362542) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327135158293) (lf 9002812830075578630164) (lf 64327135158293) (lf 64327135158293)) (lf 136905775456441)) (node (node (lf 9597722763) (lf 1008898685172187152) (lf 9597722763) (lf 9597722763)) (node (lf 837769598262853778) (lf 738667311078342668) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869853) (lf 90167201726500) (lf 6241869853) (lf 6241869853)) (lf 17248952545)) (node (node (lf 5704458261) (lf 8264916047727113371672) (lf 5704458261) (lf 5704458261)) (node (lf 8389107771) (lf 6789032397843495747592) (lf 8389107771) (lf 8389107771)) (node (lf 16443580645) (lf 108856349261872) (lf 16443580645) (lf 16443580645)) (lf 3293521)) (node (node (lf 1826977) (lf 1117015860944044060) (lf 1826977) (lf 1826977)) (node (lf 761931) (lf 990868890009862156) (lf 761931) (lf 761931)) (node (lf 16040911023) (lf 108858899480636) (lf 16040911023) (lf 16040911023)) (lf 774708756306296856))) (node (node (node (lf 7158066364012550996100) (lf 1080980471888609364) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 8265105217603160948794) (lf 59926672416811) (lf 59926672416811)) (node (lf 16443416773) (lf 8117450179329202356244) (lf 16443416773) (lf 16443416773)) (lf 16980598971)) (node (node (lf 774698310208405636) (lf 7822203192758487072784) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4094107669) (lf 882795693293994020) (lf 4094107669) (lf 4094107669)) (node (lf 1135030266232520916) (lf 1044925280752042020) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3424537)) (node (node (lf 12282159239) (lf 8265069170114444247064) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 74770817613832) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 1098989367538040880) (lf 16577781959) (lf 16577781959)) (lf 3539297)) (node (node (lf 1843361) (lf 1080959579355742254) (lf 1843361) (lf 1843361)) (node (lf 6241689613) (lf 76973062193164) (lf 6241689613) (lf 6241689613)) (node (lf 16577896691) (lf 9002920942854914785348) (lf 16577896691) (lf 16577896691)) (lf 95668450738204))) (node (node (node (lf 11074117765) (lf 1135030264486920288) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723149) (lf 8043744303011894837332) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761493) (lf 9003001981259928535060) (lf 1761493) (lf 1761493)) (lf 1153060609606975708)) (node (node (lf 11745222791) (lf 9298086833846011674640) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 120952655151164) (lf 135802102669491) (lf 135802102669491)) (node (lf 17248821469) (lf 891803992932794406) (lf 17248821469) (lf 17248821469)) (lf 3227943)) (node (node (lf 101715631349909) (lf 9298275989428408090648) (lf 101715631349909) (lf 101715631349909)) (node (lf 12027664488512300269574) (lf 9003001974662858768392) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789388457) (lf 882803390747803698) (lf 132506789388457) (lf 132506789388457)) (lf 3187075)) (node (node (lf 1026915284316102818) (lf 9150368781461153497132) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 647185) (lf 9003056020057410568204) (lf 647185) (lf 647185)) (node (lf 139104933028083) (lf 9003056054142271029322) (lf 139104933028083) (lf 139104933028083)) (lf 107214062026798))) (node (node (node (lf 7305658333200028598407) (lf 774698303697944592) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130853629149350) (lf 9150593986731289870426) (lf 130853629149350) (lf 130853629149350)) (node (lf 121510733439179) (lf 1098968476816900132) (lf 121510733439179) (lf 121510733439179)) (lf 2023663)) (node (node (lf 1204243) (lf 92369177509912) (lf 1204243) (lf 1204243)) (node (lf 12416524441) (lf 1044946171204460618) (lf 12416524441) (lf 12416524441)) (node (lf 1990891) (lf 990885382684377130) (lf 1990891) (lf 1990891)) (lf 3350935)) (node (node (lf 85835946946058649289785356) (lf 1080963973643681820) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1613961) (lf 8560027917512914272268) (lf 1613961) (lf 1613961)) (node (lf 8389501035) (lf 1098979471933276216) (lf 8389501035) (lf 8389501035)) (lf 107213659176976)) (node (node (lf 101716168335525) (lf 9150593961442522431532) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410953392339) (lf 801722100888240148) (lf 120410953392339) (lf 120410953392339)) (lf 16577880279) (lf 1080958476085649452)))) (node (node (node (node (lf 1204357) (lf 1135009371618508858) (lf 1204357) (lf 1204357)) (node (lf 129204361732267) (lf 9298239972726016966702) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327135043605) (lf 8117396136133673811988) (lf 64327135043605) (lf 64327135043605)) (lf 136905641238713)) (node (node (lf 11476787339) (lf 6420241635954756255760) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 990868890211549196) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555767837) (lf 8560172045895129923620) (lf 53332555767837) (lf 53332555767837)) (lf 3187075)) (node (node (lf 116558434312338) (lf 7600842268271616311320) (lf 116558434312338) (lf 116558434312338)) (node (lf 8389107757) (lf 666607514862911496) (lf 8389107757) (lf 8389107757)) (node (lf 16443547813) (lf 7248248880) (lf 16443547813) (lf 16443547813)) (lf 3277139)) (node (node (lf 999887088542466190) (lf 783720904437121068) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7315480645) (lf 8560090967907697573900) (lf 7315480645) (lf 7315480645)) (node (lf 7584194665) (lf 1098989367538040892) (lf 7584194665) (lf 7584194665)) (lf 927848735823216664))) (node (node (node (lf 2483101701) (lf 1008923977362178134) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898317) (lf 8265096221399022469198) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510330671253) (lf 7748524305053594992660) (lf 121510330671253) (lf 121510330671253)) (lf 16846119099)) (node (node (lf 94567463469188) (lf 9297942718657935556624) (lf 94567463469188) (lf 94567463469188)) (node (lf 7852204053) (lf 1098968476817285156) (lf 7852204053) (lf 7852204053)) (node (lf 138553499295956) (lf 765703203366191142) (lf 138553499295956) (lf 138553499295956)) (lf 3440925)) (node (node (lf 1253401) (lf 9150539907251877609496) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 8117369107938839773192) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 120953527566384) (lf 1908841) (lf 1908841)) (lf 3178857)) (node (node (lf 352291) (lf 963886879764824148) (lf 352291) (lf 352291)) (node (lf 5302214727) (lf 8117450174931155845132) (lf 5302214727) (lf 5302214727)) (node (lf 16577880243) (lf 990899677409542212) (lf 16577880243) (lf 16577880243)) (lf 116561319460892))) (node (node (node (lf 13221798021) (lf 1135039060579942512) (lf 13221798021) (lf 13221798021)) (node (lf 11611226252) (lf 8855446078252865290324) (lf 11611226252) (lf 11611226252)) (node (lf 1761433) (lf 747687702123823140) (lf 1761433) (lf 1761433)) (lf 1056887)) (node (node (lf 26939175854093) (lf 9150539902853831098384) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107986675685277846) (lf 945863680263340100) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 942181) (lf 1044926380263669798) (lf 942181) (lf 942181)) (lf 3244337)) (node (node (lf 10805780617) (lf 116559507521564) (lf 10805780617) (lf 10805780617)) (node (lf 15503843527) (lf 666609713886167052) (lf 15503843527) (lf 15503843527)) (node (lf 16175145129) (lf 9002920932959310135346) (lf 16175145129) (lf 16175145129)) (lf 3416479)) (node (node (lf 1368103) (lf 9150404810258172526636) (lf 1368103) (lf 1368103)) (node (lf 925793) (lf 6789140490831622602772) (lf 925793) (lf 925793)) (node (lf 9298276040563618513108) (lf 1044956067077619804) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 117660831776854))) (node (node (node (lf 9731907719) (lf 927820693310242832) (lf 9731907719) (lf 9731907719)) (node (lf 62125695688749) (lf 9298276029010826690656) (lf 62125695688749) (lf 62125695688749)) (node (lf 9224371956933029675210) (lf 8560090981101837107236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067569)) (node (node (lf 10134659219) (lf 1008889885857382424) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 1044950569250971730) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 9003001993354556440618) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227973)) (node (node (lf 85837127663780156267462668) (lf 1008919572671741980) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663051) (lf 747674511205515276) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630956) (lf 9002956965054864048184) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 878301992559493136)) (node (node (lf 128105521160359) (lf 9298276000423524368428) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605361377491) (lf 945837291111579668) (lf 133605361377491) (lf 133605361377491)) (lf 16577650871) (lf 837765199141748782)))) (node (node (node (node (lf 1204359) (lf 1008919577168183374) (lf 1204359) (lf 1204359)) (node (lf 8633913991695816810658) (lf 8265096208204882935862) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 121510330785989) (lf 882786895388966932) (lf 121510330785989) (lf 121510330785989)) (lf 16712016057)) (node (node (lf 13624500363) (lf 7822194185559232315408) (lf 13624500363) (lf 13624500363)) (node (lf 7852204083) (lf 828743701672427540) (lf 7852204083) (lf 7852204083)) (node (lf 8389369941) (lf 891802893421166628) (lf 8389369941) (lf 8389369941)) (lf 3293443)) (node (node (lf 1237015) (lf 9150368770466037219352) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 666607518889443336) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 990899676335603760) (lf 7047274567) (lf 7047274567)) (lf 3359067)) (node (node (lf 6509830173) (lf 954857690277511212) (lf 6509830173) (lf 6509830173)) (node (lf 7315480589) (lf 7231952416195958210572) (lf 7315480589) (lf 7315480589)) (node (lf 140753663541480) (lf 120953527566396) (lf 140753663541480) (lf 140753663541480)) (lf 1008895936929988632))) (node (node (node (lf 2483200005) (lf 1008926176385433690) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 9150548944137946316878) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134471) (lf 8117477200926966628372) (lf 14430134471) (lf 14430134471)) (lf 68727329235005)) (node (node (lf 5301739535) (lf 8264961079325340647440) (lf 5301739535) (lf 5301739535)) (node (lf 7852040213) (lf 127550328922160) (lf 7852040213) (lf 7852040213)) (node (lf 778327) (lf 801731997163995174) (lf 778327) (lf 778327)) (lf 3440927)) (node (node (lf 84626873552489231146975240) (lf 9150548914451132366872) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 6778691653) (lf 7453313342881852227592) (lf 6778691653) (lf 6778691653)) (node (lf 1621361843598311524) (lf 134148204101680) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3342697)) (node (node (lf 1400995) (lf 1117024660258488432) (lf 1400995) (lf 1400995)) (node (lf 131405532684431) (lf 7748542315054057996300) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 1098986069003436100) (lf 2007157) (lf 2007157)) (lf 131952334995484))) (node (node (node (lf 4764803079) (lf 6420151563962208682000) (lf 4764803079) (lf 4764803079)) (node (lf 26941189349415) (lf 9298276022413756923988) (lf 26941189349415) (lf 26941189349415)) (node (lf 2040033) (lf 765702103854563364) (lf 2040033) (lf 2040033)) (lf 974943)) (node (node (lf 3288473613) (lf 8265123208911926280208) (lf 3288473613) (lf 3288473613)) (node (lf 3825655833) (lf 1098986069003329604) (lf 3825655833) (lf 3825655833)) (node (lf 1892581) (lf 909820588183650346) (lf 1892581) (lf 1892581)) (lf 3424565)) (node (node (lf 3959660571) (lf 1008900880973791260) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 7453151215494289850380) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 1098976173398786098) (lf 7315742763) (lf 7315742763)) (lf 3383707)) (node (node (lf 10847144912192639614982) (lf 8265069181109560524844) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1513271053890732048) (lf 8117306064141126238228) (lf 1513271053890732048) (lf 1513271053890732048)) (lf 1135041812513980628) (lf 131954482937968))) (node (node (node (lf 10268844169) (lf 1008885487810871312) (lf 10268844169) (lf 10268844169)) (node (lf 11216124826914795126800) (lf 74773166424072) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9224371956382669815962) (lf 8117396144929766834212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8657969249)) (node (node (lf 12013723795) (lf 774711505085366296) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 120953527591004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 882803388063301680) (lf 7047258181) (lf 7047258181)) (lf 3211591)) (node (node (lf 778273) (lf 1117009263874179100) (lf 778273) (lf 778273)) (node (lf 129207314800843) (lf 765688909715030028) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 909834881834975292) (lf 7449731119) (lf 7449731119)) (lf 1008895936393117712)) (node (node (lf 128105521160329) (lf 9150404811357684154414) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929188018558074372242) (lf 1098959680723877908) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 113643749955258445950943288) (lf 1116999921649516590)))) (node (node (node (node (lf 1335435) (lf 1135020368882270286) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 8855446061760190873654) (lf 1417261) (lf 1417261)) (node (lf 134704470319253) (lf 1098959680723976212) (lf 134704470319253) (lf 134704470319253)) (lf 8255135803)) (node (node (lf 3020038157) (lf 8855211853688846254096) (lf 3020038157) (lf 3020038157)) (node (lf 3422855189) (lf 1044916484390510612) (lf 3422855189) (lf 3422855189)) (node (lf 123709890978005) (lf 9002920925262728740900) (lf 123709890978005) (lf 123709890978005)) (lf 3293449)) (node (node (lf 10268893319) (lf 9297978751853001097240) (lf 10268893319) (lf 10268893319)) (node (lf 17181376672) (lf 7231862342004387381256) (lf 17181376672) (lf 17181376672)) (node (lf 16577798375) (lf 108858899480624) (lf 16577798375) (lf 16577798375)) (lf 3408225)) (node (node (lf 10805780625) (lf 1116987276863143980) (lf 10805780625) (lf 10805780625)) (node (lf 893021) (lf 882782497342455820) (lf 893021) (lf 893021)) (node (lf 140753663541480) (lf 9002902928456405270596) (lf 140753663541480) (lf 140753663541480)) (lf 1116999920173121560))) (node (node (node (lf 10000343173) (lf 1080987066810892384) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416781) (lf 9150593980134220103758) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430036119) (lf 8117513229723985657876) (lf 14430036119) (lf 14430036119)) (lf 139105067245789)) (node (node (lf 11745239183) (lf 7822347307946563190800) (lf 11745239183) (lf 11745239183)) (node (lf 93694038668630720082395158) (lf 882803389875388466) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827031) (lf 990883183661121574) (lf 1827031) (lf 1827031)) (lf 3227941)) (node (node (lf 10330428900450345582600) (lf 9150593950447406153752) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 14295801989) (lf 1044909887320457224) (lf 14295801989) (lf 14295801989)) (node (lf 16175145191) (lf 1044932977064640562) (lf 16175145191) (lf 16175145191)) (lf 3408249)) (node (node (lf 95119098552453) (lf 6862972516317008347180) (lf 95119098552453) (lf 95119098552453)) (node (lf 1071978770998018190) (lf 9002920912068589207564) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389599349) (lf 8117513259410799607882) (lf 8389599349) (lf 8389599349)) (lf 138551552344092))) (node (node (node (lf 11208351879) (lf 8264825971336519286800) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 9298140915524447191126) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 882795691481890852) (lf 1794139) (lf 1794139)) (lf 2105583)) (node (node (lf 720655664502898824) (lf 9298167898639304491024) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416639145) (lf 108858899685446) (lf 12416639145) (lf 12416639145)) (node (lf 1876131) (lf 828755793951522858) (lf 1876131) (lf 1876131)) (lf 3359035)) (node (node (lf 14698111123) (lf 1008901980485435420) (lf 14698111123) (lf 14698111123)) (node (lf 13356277897) (lf 6272631652368769122316) (lf 13356277897) (lf 13356277897)) (node (lf 16846250187) (lf 945857082320977976) (lf 16846250187) (lf 16846250187)) (lf 878285499884830736)) (node (node (lf 100616656707719) (lf 8855392013067104190508) (lf 100616656707719) (lf 100616656707719)) (node (lf 102158438020456222141603906) (lf 747678905225494548) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 7986667575) (lf 837764099630121004))) (node (node (node (lf 1138699) (lf 774711504548495376) (lf 1138699) (lf 1138699)) (node (lf 102816619585683) (lf 1044909887320743944) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555816989) (lf 891802890870947876) (lf 53332555816989) (lf 53332555816989)) (lf 2105597)) (node (node (lf 14161436819) (lf 6420241640352802766872) (lf 14161436819) (lf 14161436819)) (node (lf 137451504222362) (lf 134148204101727) (lf 137451504222362) (lf 137451504222362)) (node (lf 7315693605) (lf 101159096746032) (lf 7315693605) (lf 7315693605)) (lf 3342663)) (node (node (lf 86441664369572614215221262) (lf 1117010363385823260) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053955576127045770) (lf 882782497342357516) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194287) (lf 107759387836476) (lf 16175194287) (lf 16175194287)) (lf 1134996725959720976)) (node (node (lf 1044936279962468488) (lf 8265069182209072152622) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045651) (lf 7305712375291212873748) (lf 64327672045651) (lf 64327672045651)) (lf 13872528070710125199416) (lf 1008913531129298998))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008913531397734458) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827026554891) (lf 9150593962542034059310) (lf 58827026554891) (lf 58827026554891)) (node (lf 64327672045637) (lf 828743699323617300) (lf 64327672045637) (lf 64327672045637)) (lf 141303956283625)) (node (node (lf 10403029131) (lf 1080956279210246160) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376620322978) (lf 76972189777932) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605853) (lf 1098968476816998436) (lf 68725718605853) (lf 68725718605853)) (lf 2105585)) (node (node (lf 5704491029) (lf 8855211858086892765208) (lf 5704491029) (lf 5704491029)) (node (lf 33539064438813) (lf 630578718649188360) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638241477) (lf 111055640952880) (lf 15638241477) (lf 15638241477)) (lf 3342673)) (node (node (lf 1269911) (lf 1135030259721961500) (lf 1269911) (lf 1269911)) (node (lf 893003) (lf 1044912086343614476) (lf 893003) (lf 893003)) (node (lf 16040714415) (lf 990902974870536252) (lf 16040714415) (lf 16040714415)) (lf 878297595049787416))) (node (node (node (lf 1089541) (lf 1117009268907638868) (lf 1089541) (lf 1089541)) (node (lf 33538124898341) (lf 8855446063959214129210) (lf 33538124898341) (lf 33538124898341)) (node (lf 14295802005) (lf 8560172037099036901396) (lf 14295802005) (lf 14295802005)) (lf 16846315739)) (node (node (lf 79174300680324) (lf 8264925050528321617936) (lf 79174300680324) (lf 79174300680324)) (node (lf 7852236857) (lf 891802892548751396) (lf 7852236857) (lf 7852236857)) (node (lf 123160135155924) (lf 9003056033251550101540) (lf 123160135155924) (lf 123160135155924)) (lf 3490073)) (node (node (lf 14429642887) (lf 8855364980474223640600) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 882780298319101960) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 115455969345584) (lf 16577781927) (lf 16577781927)) (lf 3162467)) (node (node (lf 1335331) (lf 1135002774884286510) (lf 1335331) (lf 1335331)) (node (lf 7315431437) (lf 1098955282677465100) (lf 7315431437) (lf 7315431437)) (node (lf 16846332147) (lf 8117513256112264724548) (lf 16846332147) (lf 16846332147)) (lf 107214597963804))) (node (node (node (lf 13221601413) (lf 1117024659922944112) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 8265105231896812109908) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711868629) (lf 1044916484659019796) (lf 16711868629) (lf 16711868629)) (lf 140754468946140)) (node (node (lf 13892706439) (lf 7896161305839299887120) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 7248535612) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304993) (lf 8117477210822571278374) (lf 15101304993) (lf 15101304993)) (lf 3309863)) (node (node (lf 10805780629) (lf 94569274638364) (lf 10805780629) (lf 10805780629)) (node (lf 12027736546106338197510) (lf 1044909887589253128) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241449) (lf 9002893911361545863218) (lf 15638241449) (lf 15638241449)) (lf 3219847)) (node (node (lf 8412490009117514285188) (lf 9297942734051098345516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7584096335) (lf 1098955282677858316) (lf 7584096335) (lf 7584096335)) (node (lf 139104664576213) (lf 1098989367538319434) (lf 139104664576213) (lf 139104664576213)) (lf 107214598897718))) (node (node (node (lf 1122313) (lf 783705503086903312) (lf 1122313) (lf 1122313)) (node (lf 130853629149326) (lf 9298167939321234718810) (lf 130853629149326) (lf 130853629149326)) (node (lf 138003542139083) (lf 6789203550022498926628) (lf 138003542139083) (lf 138003542139083)) (lf 1958111)) (node (node (lf 3422724115) (lf 774702701744455704) (lf 3422724115) (lf 3422724115)) (node (lf 16711622825) (lf 111057922941002) (lf 16711622825) (lf 16711622825)) (node (lf 1925315) (lf 1044928579018129450) (lf 1925315) (lf 1925315)) (lf 3547567)) (node (node (lf 85837127537679366701088780) (lf 1008908577555300380) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15637979273) (lf 738667311950757900) (lf 15637979273) (lf 15637979273)) (node (lf 8389533805) (lf 7748515317645549535288) (lf 8389533805) (lf 8389533805)) (lf 774708755769425936)) (node (node (lf 92919941079177) (lf 9298167914032467279916) (lf 92919941079177) (lf 92919941079177)) (node (lf 118211795902611) (lf 828743699055116308) (lf 118211795902611) (lf 118211795902611)) (lf 16577880247) (lf 1116987276527599660)))) (node (node (node (node (lf 1335429) (lf 1135014320964337722) (lf 1335429) (lf 1335429)) (node (lf 102815948431499) (lf 9298276001523035996206) (lf 102815948431499) (lf 102815948431499)) (node (lf 14832804051) (lf 8560117993903508357140) (lf 14832804051) (lf 14832804051)) (lf 16712114361)) (node (node (lf 13624270987) (lf 6715389541134645952528) (lf 13624270987) (lf 13624270987)) (node (lf 4094107699) (lf 1044912086343999500) (lf 4094107699) (lf 4094107699)) (node (lf 8389402717) (lf 882795694166409252) (lf 8389402717) (lf 8389402717)) (lf 3195139)) (node (node (lf 954846693886673028) (lf 7822203197156533583896) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8389107741) (lf 6567707497755597504520) (lf 8389107741) (lf 8389107741)) (node (lf 15369543845) (lf 134148203708464) (lf 15369543845) (lf 15369543845)) (lf 3342675)) (node (node (lf 1318945) (lf 819749701456150572) (lf 1318945) (lf 1318945)) (node (lf 5033730061) (lf 801717706734059532) (lf 5033730061) (lf 5033730061)) (node (lf 62129722695729) (lf 1044950569250865212) (lf 62129722695729) (lf 62129722695729)) (lf 963859940656201752))) (node (node (node (lf 4630585349) (lf 1080981571400237142) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723179) (lf 8855392031758801862734) (lf 59927477723179) (lf 59927477723179)) (node (lf 134704470204565) (lf 8117459186528457113620) (lf 134704470204565) (lf 134704470204565)) (lf 2072701)) (node (node (lf 94567664820356) (lf 7600878292670588829712) (lf 94567664820356) (lf 94567664820356)) (node (lf 4093943829) (lf 882798991828877354) (lf 4093943829) (lf 4093943829)) (node (lf 1826911) (lf 91263492030502) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 13745439023113) (lf 9298113859841822457880) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663171) (lf 801715507710803976) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 1098999263142838320) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3211625)) (node (node (lf 417827) (lf 1008923975550238806) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 8560172032700990390284) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 9003002007648207601732) (lf 16846315699) (lf 16846315699)) (lf 117660831105052))) (node (node (node (lf 7231862348606289805445) (lf 1135043458626453624) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119165653132) (lf 9150593983432754987092) (lf 95119165653132) (lf 95119165653132)) (node (lf 1843413) (lf 9002758795676143108132) (lf 1843413) (lf 1843413)) (lf 1056863)) (node (node (lf 26939175854089) (lf 9298113855443775946768) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107986675685179542) (lf 990899676537126980) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 876647) (lf 828755793683021866) (lf 876647) (lf 876647)) (lf 3326257)) (node (node (lf 12416393353) (lf 131952670539804) (lf 12416393353) (lf 12416393353)) (node (lf 13893165191) (lf 6789068428839538032652) (lf 13893165191) (lf 13893165191)) (node (lf 16712016041) (lf 8560280139982768406578) (lf 16712016041) (lf 16712016041)) (lf 3506557)) (node (node (lf 56628540203047) (lf 8264979109117012951084) (lf 56628540203047) (lf 56628540203047)) (node (lf 794641) (lf 738671706776043540) (lf 794641) (lf 794641)) (node (lf 1135043461982863588) (lf 9003056064037875679324) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 119859855032410))) (node (node (node (lf 92918464454789) (lf 954842291477118992) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695688721) (lf 9298276037806919712880) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191345281055680184474) (lf 801730900873592868) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067553)) (node (node (lf 10403094675) (lf 1080947480969052184) (lf 10403094675) (lf 10403094675)) (node (lf 94902964506261946789871642) (lf 115455969452114) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876069) (lf 1044928579286925354) (lf 1876069) (lf 1876069)) (lf 3260741)) (node (node (lf 85837127663781805736230924) (lf 1080977167783411740) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 6107553867) (lf 765688905688498188) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 990893080339775544) (lf 1957999) (lf 1957999)) (lf 837759150552727568)) (node (node (lf 101716168319113) (lf 7822239238048180518958) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410953375891) (lf 990873288056373268) (lf 120410953375891) (lf 120410953375891)) (lf 9150697582724241866934) (lf 963877534318641198)))) (node (node (node (node (lf 1335431) (lf 1008919579315667022) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 8265105215404137693238) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134705007206611) (lf 891794094777925652) (lf 134705007206611) (lf 134705007206611)) (lf 9445854497302812360888)) (node (node (lf 1155085) (lf 7895981161854204739600) (lf 1155085) (lf 1155085)) (node (lf 4094058533) (lf 882786897200971796) (lf 4094058533) (lf 4094058533)) (node (lf 6241820701) (lf 9002902910864219226148) (lf 6241820701) (lf 6241820701)) (lf 3326211)) (node (node (lf 3691192343) (lf 9297942723055982067736) (lf 3691192343) (lf 3691192343)) (node (lf 516143) (lf 9002677715489687502856) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 1044942872669356080) (lf 7047274535) (lf 7047274535)) (lf 3440987)) (node (node (lf 2214797329) (lf 963864889532268588) (lf 2214797329) (lf 2214797329)) (node (lf 761925) (lf 8117396131735627300876) (lf 761925) (lf 761925)) (node (lf 140753663541480) (lf 127550597431356) (lf 140753663541480) (lf 140753663541480)) (lf 1008913529116033048))) (node (node (node (lf 4630683653) (lf 1080983770423492698) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 9298122896727891165262) (lf 59926672416805) (lf 59926672416805)) (node (lf 16577650899) (lf 8560199058696801173524) (lf 16577650899) (lf 16577650899)) (lf 114852675792889672658288700)) (node (node (lf 5301985295) (lf 8855256889685120040976) (lf 5301985295) (lf 5301985295)) (node (lf 11363716799950966112276) (lf 7248273456) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 778319) (lf 9002812839971183280166) (lf 778319) (lf 778319)) (lf 3490079)) (node (node (lf 10330428900450345598996) (lf 8265123213309972791320) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 5704818693) (lf 828737105475076104) (lf 5704818693) (lf 5704818693)) (node (lf 1621361844068098150) (lf 828760191998033970) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3244397)) (node (node (lf 1466531) (lf 1135039058768003184) (lf 1466531) (lf 1466531)) (node (lf 1071978770998051014) (lf 8117477196528920117260) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528306159701) (lf 8560199086184591867974) (lf 66528306159701) (lf 66528306159701)) (lf 131954482479132))) (node (node (node (lf 4765048839) (lf 6715299469142098378768) (lf 4765048839) (lf 4765048839)) (node (lf 26941189349391) (lf 8265123247394833252438) (lf 26941189349391) (lf 26941189349391)) (node (lf 1843353) (lf 801730896981262372) (lf 1843353) (lf 1843353)) (lf 115457138689183988937637950)) (node (node (lf 3288473609) (lf 9298140877041540218896) (lf 3288473609) (lf 3288473609)) (node (lf 8120639543) (lf 909835982755938374) (lf 8120639543) (lf 8120639543)) (node (lf 1925349) (lf 93465736511530) (lf 1925349) (lf 1925349)) (lf 3359031)) (node (node (lf 6107144219) (lf 1080958476085461020) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489704943750) (lf 8559955859918876213260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 882806686598266936) (lf 7181262891) (lf 7181262891)) (lf 3408255)) (node (node (lf 100617059377319) (lf 8855364991469339918380) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 8560027921910960783380) (lf 1728595) (lf 1728595)) (lf 1135043461982748884) (lf 138551552704636))) (node (node (node (lf 11342585993) (lf 1080943082922541072) (lf 11342585993) (lf 11342585993)) (node (lf 1369155862660481040) (lf 74773166522376) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1810525) (lf 828752498637864996) (lf 1810525) (lf 1810525)) (lf 17249050873)) (node (node (lf 14161207443) (lf 783718704340123672) (lf 14161207443) (lf 14161207443)) (node (lf 102816283967642) (lf 1098999263142862940) (lf 102816283967642) (lf 102816283967642)) (node (lf 7047258149) (lf 990889780730806320) (lf 7047258149) (lf 7047258149)) (lf 3227975)) (node (node (lf 221207) (lf 1135023662652096540) (lf 221207) (lf 221207)) (node (lf 120410416439435) (lf 801717702841729036) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 945863679390810172) (lf 16175194347) (lf 16175194347)) (lf 1008913528579162128)) (node (node (lf 828755251310133384) (lf 9297978763947629002798) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8929206032956583854226) (lf 6789203541226405904404) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 13872528070710259515448) (lf 1135014320159031342)))) (node (node (node (node (lf 1597579) (lf 963886879429279828) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 9298167919530025418806) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832804037) (lf 7305793440084505690132) (lf 14832804037) (lf 14832804037)) (lf 16980599027)) (node (node (lf 3020136461) (lf 9150359758868735950864) (lf 3020136461) (lf 3020136461)) (node (lf 7852154917) (lf 81371108990996) (lf 7852154917) (lf 7852154917)) (node (lf 139103322218715) (lf 9002956954059747770404) (lf 139103322218715) (lf 139103322218715)) (lf 3326217)) (node (node (lf 12282175639) (lf 8264979098121896673304) (lf 12282175639) (lf 12282175639)) (node (lf 2097312) (lf 8117306057544056471560) (lf 2097312) (lf 2097312)) (node (lf 15638257831) (lf 1098987168514752560) (lf 15638257831) (lf 15638257831)) (lf 3440993)) (node (node (lf 1319065) (lf 1135001675372658732) (lf 1319065) (lf 1319065)) (node (lf 761869) (lf 891789696731414540) (lf 761869) (lf 761869)) (node (lf 17181843688) (lf 8117477227315245695044) (lf 17181843688) (lf 17181843688)) (lf 1135014318682636312))) (node (node (node (lf 11074084997) (lf 1080987068958376032) (lf 11074084997) (lf 11074084997)) (node (lf 33538124849165) (lf 9298167932724164952142) (lf 33538124849165) (lf 33538124849165)) (node (lf 135804116164807) (lf 9002956945263654748180) (lf 135804116164807) (lf 135804116164807)) (lf 141304224719069)) (node (node (lf 13892722831) (lf 8265069165716397735952) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 107758515421244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 1044926379994873894) (lf 1827023) (lf 1827023)) (lf 3309861)) (node (node (lf 101715094462613) (lf 9298167903037351002136) (lf 101715094462613) (lf 101715094462613)) (node (lf 1026937276495052932) (lf 74774038937608) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257833) (lf 97863783120946) (lf 15638257833) (lf 15638257833)) (lf 3424633)) (node (node (lf 125905692598437) (lf 7822203208151649861676) (lf 125905692598437) (lf 125905692598437)) (node (lf 8781650092016033906830) (lf 8560280119092047478796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306045013) (lf 9002956974950468698186) (lf 66528306045013) (lf 66528306045013)) (lf 94569275613228))) (node (node (node (lf 13355835527) (lf 8855121781696298680336) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 8855446079352376918102) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626206978075) (lf 909817289648767012) (lf 67626206978075) (lf 67626206978075)) (lf 2105567)) (node (node (lf 87970662170764) (lf 9150666003643397701648) (lf 87970662170764) (lf 87970662170764)) (node (lf 12416639129) (lf 1098987168514957382) (lf 12416639129) (lf 12416639129)) (node (lf 1925351) (lf 882798990016872490) (lf 1925351) (lf 1925351)) (lf 3391803)) (node (node (lf 12550627467) (lf 1080959575597105180) (lf 12550627467) (lf 12550627467)) (node (lf 1908935) (lf 738667307924226060) (lf 1908935) (lf 1908935)) (node (lf 16846250155) (lf 990893079265771576) (lf 16846250155) (lf 16846250155)) (lf 89619861569552)) (node (node (lf 8486285992611741450374) (lf 8855401020266358947884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102157552558725185994768402) (lf 747678906030800916) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16712130791) (lf 1008900885470511148))) (node (node (node (lf 1812045835) (lf 783718703803252752) (lf 1812045835) (lf 1812045835)) (node (lf 133603213631667) (lf 74774039224328) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241869909) (lf 909817289648865316) (lf 6241869909) (lf 6241869909)) (lf 17249018097)) (node (node (lf 7748434236364146507923) (lf 6715389545532692463640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126002723126591642) (lf 5460866824533992112136) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852564549) (lf 101162317971504) (lf 7852564549) (lf 7852564549)) (lf 3178833)) (node (node (lf 1319067) (lf 1008926169741606940) (lf 1319067) (lf 1319067)) (node (lf 1053962173196812426) (lf 891789696731316236) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 1098986069003108412) (lf 16040943823) (lf 16040943823)) (lf 1135014318145765392)) (node (node (lf 1044936279962452104) (lf 9298086850338686091310) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 51132995624981) (lf 8117369114535909539860) (lf 51132995624981) (lf 51132995624981)) (lf 136905775554793) (lf 1080963977066709046))))))
set_option maxRecDepth 524288 in
private def p21749 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9436746c18dca1b0234fc6e50d3d1a5638c86948e0b1c6438246d58e821b52389c7410e251cae3a6874a8dbf1d3436f46d38e9a1b4a393c7550e4d1a5e3aa86968e2b1d5438a47118eaa1c4236ec7550db91b5e3aa86d68e071ce438146cd8e721b32380c7470e011ade3a286b68d171d1434547098e8a1c2232bc7570cad1ca63ac86568e4f1d4c32b44d38e52134a35bc72709a51ad639584d282fb1adc0be46b38d6a05f234bc6b302f9001e34b80068d2b1a54003468f8d1e001a345c68b000d3a66025842d09910bbe18982ee85e70c4c17942f586260bd2219c4b508650f8619483e09d2f12c42614e6583ce39926f7c4bb1bdd2c061958b009cd70cac7354e6d836a39b2734c3311cd1072e0d881ca9c9306c47244e3b834238ea716c32f1c5938761978e1c822706c40894e25865e3892707c3271c1d386e25d8e1a838706c40e141c5836207121dfc4bf077d084e0da8212842f06d410b4215836a085274ac32f160111b625d846c89930cac19f4381865e0e021bdc32f06f50de61978378877312fc1dc43b7897e0eda1dec4bf07790fc619883f083c306cc0f041e38366078a10cc1b504310a160db8284851306dc14443f386620fca220c4bd08810a360db828c850f06dc143428b836e0a2a10dc1b504350d5e196835686fb0cbc1be437f865e0dfa1fbc33107ed11d625d847488e312ec238446f897611ba239c4bb08e512e625c84c89d030cb47404e5b836a396a0e4c1b10391384e0db8e12885f012c2174e938a0a173a748c0e100ba077a747c1371d1b1c7c352c7410d493a2e28285511d1313842e746d98e821b62743c19d01c13a16211810c9d07067c18f4e8180c614a41ab40c5818a03040124339864a0ce26fac0bd1be939960d8803f1cca13540574da782aa05a2392c4051b4d1b9e339848d1cf2065439281690d631b9c3584e7f8c4a0be273ec5790aee13b273dc71f0e7f1d0439f4e798962065424684c29cef147c2a84bbd871a0e9c5de4e458a1e391273acc451b5e100c6e54e738cf2190a6c8cc1d1b22100c6bf4d299a362fd42018d289ce3125c24489849cdf19e470b852709d939b6197856109d939ae026833e9cd303cc1fb4e678022006403d4e6580b20782293c5270a4619a2731c23b048a2d7a730c62505f5385e33c8e16863b19f418e43f586620fd272fc7330d3b1c6434e4d9d9b3a0eb46d24e5d8c4a0bf272dc561012a086272cc66b0b7a18da72bce5716ea2dcc1128ba496eb375c1108b749caf2dbc5bd822f1711377e11c8dde9ca709942c2c5850b0213b25dbcbb71ca62eb41c68bc09ca72edc729838b1761395627a83389ca70e445dbcbbb176e0e8c5d44e51873e393e1cd83891b3d2c8e7278b2301a62de2727c0d501ae2c12726c04902110e4e1c9838f1b590726287804d0391392e28685ce9c9301140e141cb808a072a723c4210ba1391602680ae9c871a2470a4e418cfa191a71fc6891c7b069418f425b8ae60c5c13780b304b538ee05e80de9c7319f418f4e3783420c7a309c1a31c4d181630286130cd138d62b4856713cd38ce0d8804903911406719850109fa36d2719cc8f09f2324215fc315057d38c634d86ea80bf0cb402f80c906ad0a06012812105020b32717c045015d38b6045837a9c571c74355c74d0d55187e310861f09d938a60d08e27817a03820e3c5590b1102be0d881c6815702ac00580ae83bf06cc0ef4e2581160df2711c5050c1a1542710c32d0342038402f80bf06ad038e0d080e29c3f055c2314e1d81160dfa70dc62707d211c2390c7230e4138660d080e09c2f15dc3344e15834a0c82709c5b101fa0a22708c0bd034203722efc5a509da177c2e94e0f8a32015c1a44e0d8352382e0348e098d761a6e3a3869a9c0f15f42cd4e058c4a19a2701c7110eaa1a8239bc7390e6d181e2f68129059917fe2ff86070cd1380608c85d91bff04ec2fd8dfd8d4e1c8c3a14dfb885204326fcc57b0b3537de0c1818104d219941674df58afa09a26f9c315022e176c16085fb1be31b5c3aa873a9bdf188c23841138a120712086c113001a0432308c0890149180e30186110cd1167e1978dee8b33166432e859e9bdf158404a837c8e1b358c0f28cc08df7133c29940ef81de03b40c646c38e1a1b0a325c4bf0b0e0efa324c6490cb2192a1ddc4bf07751b1e36386f38e321bea346c68d0de537b60d881c88e1b1d14396442f865610ba349c6930e191cbe28a83468d231a4439746f58d221bd2217c50b085e0cfa6f5c7450d8537a60d881ca8247048c09380248243049409080249bcf12ec05f80bb004a0fac238846f0aba0df22ebc20b04cd17462eb84d90ba137966f18b6f0486335a6f1c237046a087c5ba4c5196be318c1188c509bbf08f41118ce89ae3164c2c88d7083770e9c6ba41a9835206ea6eec1b309c209fc0f142919bbe37746f18c87052235026efcddf054e0a3c1518c7098b3316415382a318c9378e14a82ab18d1378662d829f19e537766ee8ddf9bbe0a6c1588c669bbf31e414b8d3898b331641588d009bbb31cc69b829f1ac9376e6ed85910b1a342a6edcd0d0b26365a6ecc05d00c206325a5c1e504a12c06023833e95ff010c088403180622bfc014802d16952bfe0188b0b00662bfa018c02b006200d45804dd7848a08ec1178b6e9bab08bc11d824118a1) (q (ReplayFast.packedGroup 6 0x15c28c83469fab06643398e971cf617ea7e9ce8f1d2d3f462d5828a9f9f0f344934f958a1a072a49cc93f0b7a24f223dc47b1f2a24dc24989389f2b11f4243893e8cbf01247ca41858cbe061418f4e4d81e239327d5c5331f5601a27e6c66f0c753f2e316816105f93f2624785f711d739ec74b42e9833e0ba4190447b91d611ec4764e058cf238126eec2c31bba0a227e3c05703a52c6658c829f05422c2a58ccb0f056a2c627e2c62308d93f0e27b81a89f83085c26f81de9f7f15841bf4fa189e23e847decedb03513eee28a8055068d3e6628a8f989f730b0c0f04fb78c4a190a798c5171e613ed628a85349f670b0c14448f38126025417e46c58bda23ca13ac1d304ea1b343624fb1803602b27d7c4651cd13eb600d80a89f5709bc0e94fa98c1e174a7d3c4231e213e96006801b014d3e8e28a80550a6601a41e583469f3301547cc4fa18a2a16342994f9f8a2a3e6a7cec0691cbe14ca7cdc5930a653e661d683469f2f14542994ecb8196029a718c0391d9606a2379c02f067238c403446b58de61ad27c5c0291f153e562868de89f271b643594f91823227b47c7cdfd026d3e3602a806a9f1703440344f8989ca173a20ec5a901e610741fa4f8780aa04cc0354f85850e0a142708f83802a078a7c0c08904353dfe34885329efb137c0f14f7b8ac2025410d4f798b1e14ca2aac5550d6d3dde34986f89c1338240d44f758a52018c0f14f738026029a7b8c5071d313dbe28a83429edb119470e4f6b8a1610ac5804f6981fa16c41464f678e6e15b27b2c5ab050d3d8e28285d28693145402a83489ec303cc0874041808213227afc3130c361c9a7aec1b5036609922d7c6871d8516b62d785ac8baf009406285d69eb71a147acc1a309713d5e1338269041a076c2764ead86ea3ab22cbc65b0cca165a7aac19f06313d4e0b0862d08e1398e3378e629ea302e405d80249e9f055430d82f29e0306947804f4d83423d061738f409e970c4418489d09e93124c0b54f478232176421946e18db21b827a2ce3f136118e624d86389e87068418c4f418d060c8231cc3090c713cfe0d082d306313cf604480ac9c6b3cf471a89e285830b6408b85db05813cf671a856b14d523ce094844088f711ec4794e4f833204ea4f6c5d90bed03ee7278bb681ef03ec07b818c930315a42b389ec88f3123c248847913013cee2478491091225da79cc009002602b2461cf3911b60f044614f39879e3cde1e28a3c9df7085c2bf8efa94833cdc53488df0792290279bcf3707a60f2c51e4f3791b60f1c4614f358b0e03241de4f3398b62dec1148cd09e43046c79046a98d52236c1e688de8d530f3c1e88a68826b16ac2e940cf80760292066c1550626064c0678165019a034435986a50269033e35686a90d4a1a5c06781349e63014c0ea4f238b0e3c8a797c101032205a2796c6a70db51d463a8816e930b123c24d89849e5703c41424f2984e22672731ce971cc618da793c0c504d13c96198832f08dd3c8e06482689e43177415f4f1f802a042278ec5c3020e311278dc15d03193c6632c865d1e2f11cc78ac18907753c1e16e83210cb61974783463982aa186c31c816a9e271a943594f1182960432787c6b10c6d3c3602180a4822b0c4c36e869705e6045413c82cc9e1706242394f098d22134a782c1d704ca098c3328f049e0f075c1348f0583160b3a737c0c91cdd3c0e03b80e09e031a2425c4eff9cc63a5a77ec18901c13bee2b083ba9df3058417d4ef789ae13942e94ef58a1a0712779c10302cd3bc628685d29d973b2c19c4eef8a9a15ec7674ed18b8e39f2759ceb304120c7c0bf81831da13bb60c1831e9dd71a1c71b42f582aa0c2417a4ee9834238e2773c50b0ba53b9632d86610c8d3b8e1c78d189dc3179433445ad8b5a19a276fc687063d3b760248de89db71a4435d4ed98cba09a276bc55f04353b56311849f0c8d3b4e33e8e829d67082432c865d05fa06247594ed19d66198c17e42f58c360bd2767c6870b393b363448ec28b03098c134858104313b2e36086f088c718741b7846280df01bc05180e29d9304841674ec78c5a11d2762c54d0b393b0e0cf82e506413b0603b8e289d7f028c05080249d7b11d423983e509593aee00682889d7313641444eb78086029a75ac0bb01c13ace10482668c2701dc30947518d5a1a9409b46398c721ac635887509d6315342cc4eaf817e0382756c34d09d93aae02c81de8a3f147c0ef4ea986960ee2753c10302d13a9605e82669d4700fc6f64ea1811602b274fc39916f93a7601f8e549d3705040c64e6f8b0e099a377c6930ddd398e395871c9cab14246f64e1f8e4e1c6a34ac6950d69385e2bd83bc9be702946f3c01300f51c6630c871896eb15ec2ce4759807e070a3abc66f09263a5a3aac40117d51d4e07e85b105151d360d98e6e8e9702e46f34747805a38323a2c23916e9130e33984c28e830b646f94393872a0e4a39cc02f1ca918863108e16867f0cbc19f472f8482398a391c6870b351c662598e1e8dcb0c9c3974343864e0d0a1a4c32706910b0618a82c083ab06ac0ea41d38356074a0e8c1ab03a10af618a82bc85e30c4c1784345864e0d121a3c327068d0f7619483dc87c70ca41f143df86520f7a230c4b308c1118e259846282fb1c8c0be46af8e461aba353c7230d4d001e37280068d9f) (ReplayFast.packedGroup 6 0x320c11d8591063e067c4ab830f13d6172c4ee810d020e2f5a3f2c10512a50706331865d0c8607043f2823b11e616444f58633137927462ed85fa937b151c65348f3847616444cd47e58382320c28390248fc30f244eb41c18cc6197432184d909ae14243f081c1047a08ec1128ba319ce02243f28f1a8383198c32e86430382164480e41c18fc207040f781e50a1219746cc8b3d05ce0c7c0c181a111e627ac2de89e891e7159c450826f01a2271c5d1826309ae40d478d47e18a121bc411e823b1c922e8a378c99b0ace267a375c5310de21bac31a46f18a0a143465246eb8a621bac37887e10a8e32923f2c6630cba0c7c16e817f0342029475d82fa8fc3198c32e86430a1207043f0823904422f0c677831f034218423f0c50903de2d1c0e081e50cba0c7c0d087e10c222f0c06888a1061e21923f0c18302fe3334331826319de0bf412a89bd060a271a378c6630cba190c29886eb202e14c437586630cba190c80846eb9b2e142464246358cba0c6a298c65d0a620c6a2b2c25f0b1114c626b86eb0c6a14c411d82250aca406c6298089042e161c2cf85b9870e31fa2b2c6350dd614c4331850f038216e42b2463197420e345ce45b9847608f4819839917391596112823b047a135c1cc8cdf1e362e72298c58f0a5a14c42dc85650a164094378900f03f618c4386c39907422d8a318c663007640c40448ee9015115962dc852d09ae198c32e86430a2227ac2b286330cc60e1c1d08c9d16d223cc0238e251aea40c22dcc5b90a16274481245b98a5a198c32e86430a2227ac7a58565990e18c42e18c81083e2772298c58f0fc21f9426b84ef0cc61974287850d03ca07bc80e864313d615942988cbb0b7223cc1be870d1aeb161c1d98efa8b73163c331865d0c8635d44f545319afe32e42dc85bd0a2e14c265dc565071a32ec6c685170b723c247bc4d758e1a396c1c383991ae91c362c7839920462ce466f851700a6035c13a46358dd614b426b86350e1a1434642901b04423154044821704be07ec01d807701511c3631a86eb0a5a198c32e86430e1a321480d85110442011c79e8c548e1b0b4c0f7870d204d3f0e7e18d7c8e1b198c3868593203d1c360e0850f09ae35f43868b3f073640b45d2502783de143c16984d70b26407c6be870d167e409c06b8ce9205709547f346358dd614b4331902f0c6a142c647902b201e07ec1cd807700e62d9c3089030a01f136426b84d50cc6403c1618289002a056c0f1825f05f940ae8178c850b26274681589d08c6b1bac817852d0a2232a4331865d0c8632142c989eb0b8618d44ee841f194540be8178593203940e60bf818901b940de6da8dc7071e2f1a81ac663206540b68169030a0673cf4818c2fd02be02b2817c6630cba143432181ef0a1e0b4c2778d7d0e1a366c59f80530b26035c4f585c30de540b604482170152094c0658fe6a04f3c6c72d8fc3974a0e3c6c546eb8dd63f0c2c79026a0570c0c4ab502986ca1442813c6630cba3dfc4cd86430476142c812c39918f53f0e37584d70cc6197464285931336406c1108fc318aa190c044850b042e323c2c383830b3e326a7f3c02f00a6074c7f380689f871bac80b8c848dd7198c32e850d0c86164c3758f7fa04a266a375c5930cc6197428686430dd6405c4cd46eb8b264054286850f09de35f46cd8c1b006e10347e1833919821bac28b8f7ea04b15ac4db5017a03e197480b5011933e0c3c4a34fc3a02a306c2868d9b20223f0c1508d3ea047330c2de85c313d2408622889dca023136426b86632022403c17e82c301f20a2280fc30d0616262a80ec6630cba143432186f18de227aa80dd01b047608e45b3501b96c208f4642501189ae13548085019936e0c444a7501784e20c7c0d0888b0622218a80ac0490385404e71f89989f5705fc18f46f1861e255a374c0530dd21bc43758deb0d3e1a447d5501184be077c0098216a01f198c17c82fb04be024410b4f4b92ae3d2c4f54fc389b213541618fb9002a0a323a5c1890e95175e7ae85d69eaf16147ab428189d20a027bcc4f11ef13d260ca8f489e3b126478e4791a0161d8a231c1950f2105660ac8462898712c42614f4f8d0e0c820eec12503b93a760168fc28e730c247a74325864a1ce20f9c1f31d39403605f8e16a01709ac3df5009808e3a82803c46506fd40162c08212a007146c28e8668a003176c15f4fff811202141334ffd8cca198c2d98e7c83bb07741674c41880e10346204bfd97fa0a7c14e8c3097fb2ff415a8d4a9ff73fec6a982b518013fee14f829d189112fe25f80bf03191e4623e8e968f1f1e3c3c884ec9b0f3fec1d1838d1b0d3fee6bc83911ae925d625884b514c123c6478810512e912061ec848118790ade13d82b69ff315fc2764093812611a41bf4f1b81120862320c65d0cc6190225dc4bb1e350ba634182e89fef06540b44ff58ce627b27f9c5ab1f653fc62d585ce9fdf14340f28dec9fdb0f0c4d44fa98a1a3ea27c3c02b1f0d3fae07881109fd307940e44fe79bd61a627f2c089042d3e6e34f86fc8aab13dc7cd41ad835a13c42aa4eb981e23ae476e45319e1214c27f1c5c114a509d612a82749fc3006c0844fdf81e204227eec03309ee08d40d44e6b8a1e39aa1edc3ad1fad074e28b805303a50d061ed83410d153f6e286803f1bd13f662d58fa89faf))) (q (ReplayFast.packedGroup 6 0x263417585790aee04040cc80310cc63b7c0bf84910fc23a5c181871f0e3a1a943558139026e05dc0b380d11122240c3b449cf89323bfa4e0c57b07922762326c1550c9926fe33581950ca126ee0c382fe92a704dc796900091fb040c82948f38332045c33881010b26409c09b489989261f8244bc0430211224e0d981b7059522362ad8fe48ca30c3c32847e183223a5c38f871d0d4a1aac81181368ca3124c2de86508c2704b4260845a8b17146c2a8411b82e2046a22fc02d1c163a7212cc2dd12a5046e30984510c2617f432e858b131a3b0c47e856f11e619c44df9029112612c40cc89cf112e176408c87e113760c5416c811b0e52164c1e9871f0e8227444468e970e86096423b817d02a6117c70d8898937f113c3094897938209bc44b48938bfa00c481483c707a626fc4494ff98b063fe24e7c4450c2717f432e858b131a3c1c30949bf8b0615fc3b446139c7e17f432e858b131a3b0c47e85fd11e6184c814867103321f8483889ba8fc317f432e858b2081184e4df826f112917f62fe89cf0fc215f4309857d0b0e41d61e089d6a0e7113448346138c26278a838c11705b2176c83447e19c7e1f82837c66b0b7617da836c2d31c851f864e785870afa1f844f1506b8022007c05649cf9c7e273a08dc73f023616d44f65069820a170482950678cc619743215065836e0cc42d884eca0231974783c2e7063537de16e8f0703ae37da4e7c5870bfa273c4ea83cb1d82226a4e7c3c707a63b04449464d84f2273a08dc5dd0236198c33287130db21932747c19902063a3c73c490384fe0bea473c7e51206041c473464d88663c841eb82790b6517f632e8e371c7e40422fcc5fd0c9a17e2831c61506351da63b4876709d941862da8642a02315f44cc858720221f8282fc08d042d417679682bea0b711d40c38440929b04144a64eff8c6e1ac40b44e919c420daa247c5bd091d273e17d89ce8ca3398c3288fc8891f19ac2474de39d563a42247c48f03323bfa5b4cde316d115162a28598a0b321d482bc3c110d9415644983c11135414e7c785f6813f027c08082f093e338fc48849ef93e2110c4f742f18ad6126c0b686b10c750af636b86dd057a095417850518cba40fa827c6a1026d04a609482d0806300c42a18598a09b11d420784ac9dff3bfc7e646cd80ea1b32825c65d1d0523de47a826d11ed412608d84328b0303042c05047820204144b947e582021f92822c2d30635410e1e489aa93270f1c4c95041931a40fe16e831aa07b22e44f45033a066278a3f0c7e11139264e440827113252d8e4428271133128865108b62a07738ac74b503580aa0d247cdcf9b00d140ce46c826b140940c60808136a05f197433282e70c2d23ce479902d84da09c445549bb937609b413888a2a05340a4138826f138540a6453826d1135409e353874313a14096096810111e13fee337848b1d2d3c4e13c8e608d37045c800468f8d361a3a6fec4770c8936ee08b8136999b01544ca8f9697fb176c16c85fa806305c401846cd817e3a1a2fac25303c50b061a58588839b3c4c09b41c181f206320b9c16102b60fda03cc02d1d3a01547054031838202ac80e8173038202ac01881b9113a073403c8907032e0b0472183cf13c50b0603c890700ce151c16982dd05ce272c4f481170bb640a44f485b5027a09ce339813b827637f42fb41cd838205cc0558031113a151c0dc865d03f607fc0e682d31d860b741738907139627a40cb811705821b6c35380d7027500c680e865d04e60c6c32e8ec30b0e00c42a381eb0b220eac2779025006606a435c868d0b2633347eb839b1b760d746d840318756151c0dc84d909de13540ff81fb05ba078c0048015069e0a241b5833b0bea043c37e80310d8206a22fac50b0676043c2fa8ffb1f762ff2139c59109ae13542c482530a8e13bc812803303521af436680d504e540962c98bc2a03f09ec4484fc78cc619743234f679ece1af258cc5191f8d05ce32e8e3702e517d60dc8b19162e0a7459841718cba38da0b7c5f502db05b40b8816e8beb16f433686ad0d5e1cfc3a78e590c7619442fa4173838202ac80f413d9c7e278a09cc13d02e604e2811c17702d1407e4c68587203a40444cd501d846608dc11a8ba48beb163c2fa50178b7a040460e501190fa0f2c4c94e8190c609c44a3498d934a26344cd405f9d02017c13148df90ae09c448d48b9941609ac46f485791720b6c16b8856917322e416a88609443222413889b49237288416d82d71235288651082d512813d2e4d583c113612da67a58b6896cf022c05449a5934a09c4136887e8e1b1c34647839b16cd403e0f787589fc7018c0ef4b6998aa088c5b340c181822da2361c51703a61b0c2994f4b847a08945ae4f2991820f0446c4f098b7a3f8a5adc23d16b52696443826b13493bee4c18a4d1e3a29aa70fc6a50db21cfc8008137054217da6c6cc2718823122623c5930b22311a6bac1050b8231242c78c4a997719ac2de85f6931b21f4137898c994f16442c98ca491fb214c13788fc937726ec137888e993b035c3794b1d80562c72376c6cd0dd92da6044826296c73ca444f4b478a2e14ca4e2c0ef021126f60c580dc932b397c034495383420c8230ec61d1c3d23ce44f875184de2712375c1910ea114c622889948383197429886eb063619740e085050a1a) (q (ReplayFast.packedGroup 6 0x85a358c27b1e4119061b5844d06ad18d629381e28c3b05fc77e45f78ab2389204fc171013d123602180ad05e3006c08542738842103c7fe41678cde1f8204fc11b013e059c135826d10be249c2bd8215878221620b3c273013e059c4f842038cc619743218edf0b5605fc730416790aa046c13889130af60f2448641658b8e190a04fc09f04e6123481e8e3f0af6230a092c101032219ac2de8900813f38fc04f8ee9024a15ec2bb809f02360bc4135827302ca22fc25b80b7023609ac44288750616040418b86630cba0c6c18f82dd02fe22d40b382151176080c13d8be31e5633620b3c8b5022e0b6c0c882fd1cc2085c04a82791c2611d434d88d50db6055c0be416585e2027c09285f70af6046c135803120ae0b6c339826b0cc619740b3810106161f840b284770ed61db44588ed10c8917de2bc8577023609ac01886630cba0b6c339831b05ba218c3b1876502ce040418584ed11061f842e38dfc824b027c08d82f104d612341398ee9024914c6258861d08c5121e05f8f0282cb0664339848b0e3e3a5c23b85db02ca16d43204125a06619cc43b8191131a197481f8530813f0bc409286351dd6027a0b4c619090e055c0b44165820206442fb90530e861cf40bb86af0da6059411a82b8813f046c13588dd023616f4186866b013e21d231ac125091a09cc32e8e372065049624682f10c6a1df42bb857b0af23bac08d826b006219742b7812506360b4c39482dd10f619cc0cc84b104d60c5c43588690c36176c358472984d6218a092c673033212c413583170ade1d7c43d88630ec221b427682db024a02dc3bf886f10d2176c08b848b0e3e1ca43598e970c32054c23b8e1b10e51df632e8e37023609ac43b463585e2197471b811b04d6123432e8635208a046c135803102ce1df23bfc65d0cca0b7413f832103020b323bec6730332197418581010ca21f84467877d0efe11dc23e8e7d11ae3eac70d46358ce6066447082db0ca10bc6178848d04e600c431a8a050fe21fcc2bb857b0af213b416d89fd096e256c4f9811712be2574080811b0616198c32e80990c9a27e418f817f1cc20bf414182170112002c0848b5092b709cc31a865d12b5257e77488a692b740fc4d14635891a09cc31a895f0af60f044ad46358cba411408d86730616040424887e085e3197471b82f105a618d2178c48d04e60bc44af895d10ce15ec1e4895a8d63122c39442f182360bc43584993892640ec7a442f19326229c1788a089327264c4df88ac932715ec4df83c913fd1ac650289bf1419059e3398166842b156c10a448d84e6197471b83cd1c7e40a20b3c199091a1ac40818e791d1e08e438e81770d56059a4c7c1190bb2254616d906891173e3c2fd42738cba38dc44582730afa254471f893a92a3222c139811b04e2249e71f885c911709cc2be888b124e38fc53449278cba38dc08d8271111609cc460ce3f11b5222e32e8e37111609cc4938df7118238fc16d857d0b0e046c01886630cba20fc4c1883d1476236450e858502020c2c25b8117019a289c18f817f1cc216ac32148c1911609cc2be8951089e00c408d9047021a3c242e888c11896072c5ad49518afa046c4c18a6b11b20bc6080830b0cd616f404c82f0924f222c139857d1e89230608685d117b608dc62548af8b762402445c65d1c6e15f408d888b1bee237c1398e3f0ce2046c13888b510ea064408089010b6a16f483388dc911709cc71f8b628dcf089462946d59bbe395a358ce8f02ee1ac2139c65d1c6e09ca358c1030dcd14c645b82d902021ac448042738c6a13042be8587148214c42be858704e60f0446046b18b6a16f483388e08917045c2ed8e1e84e714c4245857d0b0e09cc2fec3c9124d09ce0cd82d30afa161c1e480d71426176c08b82730b6a16f48338a428a6313042be85871482046c138848b05a6161c29883c710b114c61388587078e22bc479886c891737dc2c3857d0916410c443448b8b0e264a1ebce81129d0afe51089b4857b26dc138888a824b0664337848b1d2e1c74395871f0daa0c3408285c31f9a08dc15c411b857a404415e8459024a3bac08d4125857a049422a8998824b23d415e81250a62197418d898f022e06641698105026e1a8436b871105a6046c35884eb09d20af4018860f0896265c2ee8f2107ae10ca092c5fd02361ac42bc82bd0cba199417081250b56152430b411b857e046c15e86d19e9a266a15fc2bd0bfa1974783898c857b412c15f42b7822e0adc13d82bd0da11f0627084e50b111da6331865d20c22402358c7c10ed105a60b486b11cb10afe71f82be9203045c2ed90528ed315e42bb85fd00621da44a88e7c87af0f5c13c8ffc815f38bc057803f01c51d3633186670cca39f43a681b5036e2402092c2cd059604940ef42bf82e20afa44cc66f020222624ddc18b01c1240e38f8e96920326ec16842bf857e227c4f2811b138227a2326c30301990afe32e89011136266418d82dd1392176c48282d30236278c2bd89d5096e17f44e180b3062e065c4aa8101120a045c331865d063e05fc82786d70d2e193415f49018cba0c6c481890092a3402c3ec49018236241c429857b07922402481c11b1206255c432857b07922542481c2d30ce6040448182dd0922066474b871f0e3a1a943558139026e05dc08b816701a2223a481c2d30bfa) (ReplayFast.packedGroup 6 0x6ac04186948dd7100c64f46df808610647b046d39a5210142068d128d6700347d8466799122f442028c908caf15fc70e88f0838f0ebc0e341c1836e0702328c05500a633122fdc5b10bf5193601a8b128a8b13ec28043eb8a8a0faa2bcc387073234422a2cdd519ae089c631447d99a208c4686447b845a375c66b43eb99a234341158c5a8727040c0c882f385b22402160c00f003a02b215bcc3d0802309210ac15708fa3fda101c75517d905be104824882d326147388a5482cf05741f541658a420b0208ac65d1d860452046c6670ab6086c048808d0319058e800817705e503ee5db80fb07260ea41d28da2822b058c08a809f02de09340b38e3f0cc63904431857b0af215dc2cf81691106085400f84a702ca13b20b4c65d063e05fc18d82dd1c7e080c0b48e6100460a220b4c8630af215dc33181671ce605a42764215813e05bc33181671ce6093442a80910b5211d20b4c65d0cc6191c0b285ab1df2129a08ace3f0229059e0df8250822b058c2bd816f02e2198c32e816702d224f442e88ed124a24fc49c891113fa064c18784b7062e045418f817f05f603542a28ff1174d045649f88ed061e198c32e856f0cca247c0aa861b042a246416e8321022a05fc0c08749059a39643a9847708e211ea10ac61b0cd6176c13d86570dbe1ce20b4c16702c615ec0b482b705b6289c0b1816902ce08542bd82b7078a1974092903f14210ade2bd8f36842b15ec5368987147e12dc828810105b6065c331865d143e045c3268a29063e05fc17d827912a505a60b381630af605c433188db11ba21d433582db020216f4187819102d23e4446a88d320a222d415b81611f96167c75e416782ce0f3c0b1857b02e208520b3c3cf02c615ec0b881670d66416432e90450ce6066432846b38af628620b3c65d02e221e447189f1061e0404822816683ab015c0ea41638cba40fc0b146a389323a9a15cc2db11310ade46e88bb10ea0adc45341639c7e197482288cf116e27440dc817116a228843b48983140a287418b80b30bb6045c080865d063e05fc0cb89c10dd604dc83386a30d4a16d436990530572193c0b186b28ed309bc4ae810113e619c40cb876913812d461e788b782e2197442b88cf116e288443a831f032205fc5a848b7919e05c442b88b69a6f0d2c2204b51916a045c43a810116a204dc35086d70d3609e413d8e611175274604f816f04a122de45b89d096c7355c6b1838d1ab527f605a80b313f92d6e01d80a6944f0f144b6451b811209220b7c16f0a36166246cc30f145123061e28a3a8983164c2c88dd282df197476184c1012e05c432e88c102de0c6c71f831f05a60b74510818f02fe2364375cb5b1306287408081170dd604dc32786a10c9a1b5c5138f130d352d6e338826f12ba1bac4f948d98cba0c7c0c78e3f14420c6c169809711b221d445a86710dd7045c08086630cba240409b85b50d42191436b84770d360a6c375416f82de05c42608e3f144129a639d8cba82df13040b888c105b605c426088c114d23e9444b816f1c7e260c53581010b7a049424d8a1d05ba304c7238c0c82df025c71f826f12ba2824080816e94d305c426088c11c7e025c51088d910ea237408082db02df126c187816e9183230471f8a688983146c2cc84c094330f044624903980e34dc14e8c7289831974761865d06360f3c2608171120627461e6885e92070b7416988b7833219cc1e68877116e122c24889028383070401248cf82e21aa2260c171119e15ec26088c2919f05c426086a88a37197428d831a8db33e9444b45fb81fa0fda28dc54d0a3516262de85c1119d146e17282dd0a8e07c4169817116c617ec71f836306be146c296809f0cba092418f8dcd0112156c7c0818f02fe060c22d8589124e0ee413c8e131cda16ac1418165112e10c423b86d9079e288236cc6d91383274413789c093a32d6c4ae46d98ce6274474b871f0db21cfc34d85f90b7a28622fdc17103e2151c16e82e516c60b4c71f836306be027c2fd8dcd8cba1994124831f011205fc0c089271c2611022fdc09f08b6146c296865d04920c7c044855b1f02063c0bf81830b12249c1dc8e131cda16ac1418165112e10c423b8b510ce617ec74b4b639c7e1aa22fdce7b0bf52d6e4f98125141129a6503826f14d12d4646e885d116a049443a42b78b7a0ada520c6af02d92746339819901ae3802459ce0900d517ee2fd89d10bb222ca510c911127609bc42e4a1384920c7c044817f124d2836007801d014d27fe0048f7293e3236c471849310f12766331866520b50ade080861b056d070633380f5038127064c18a6b024a2872048c091110526f62c88dcc9377104c238498d8ace37424afce1b1c39256e1c78c2890ab198c32e864310aa174a1f5c3eb08e924be2d5828891e302fc1dc486b90d623c2496c3c312d90fae23983eb0959249e33182fb1105243628a8f7891af01543a348b185b626fa441c55b043522060c089bc8eff13543bf487b853234e2439cd65180e0a8469b486ba04a041c49642818b8216f449741658cc619740b241dd83ba0a02434c1811375218e0da81b104952156331865d0942191a3f0c24d05f6086a3bfc4d70b1118d633186670cba18d23bec55906f91db62d58e4a8ed7021c042818c8ec70f3c1e08880813f1974741809e8e53021c05646db8ab6)))) (q (q (ReplayFast.packedGroup 6 0x6bc26944cf9d322c0473584ce8adb011c288c08b014d13be25984b509622ab452244cf95060ad4542441989920d6420f841115b22bac55d8f7707b90db61b6802707be106457a84ef099e1c2c37a8abb0a2113be1fc840b0992012c54f44cf804e0f7c1ee8aef0822132402384cd873e2a4220cc36d004e010620f8e6b1602010455586c11522034c53f436d95a60e6c56983df09e60db420086ef07ba00bc3858a7f0dea2aec1b08adc86db0db41c18ae686db0e5c1b68aef15ea28a423284e508322a8454f411d896e12cc25a84b114ae0d2c51c405188920d5a013c0270a1e0f7c028870f023a29cc551850f099a1c3c08e8a75070e133c74e82b1043a402456044cf8e1e16341c384cd008e13bc25b84b10d721afc35e86bb0d1a1c2438287370d222aec1ea85390a66032c267856d06b22b5a2b6c4d709de022c7b680a9043a15b431985bb07ba2b0a53ac39d156529ce01383df14e6014248fc4b7096a12c451989750af6247a539c50f0e1e04741b28a74823b163425b84b106ca29dc53980d7023a0f5253bc58d046e2a1c1588a76950f12dc25880d716a23a72387c50f15560ac456346ff81e2043a360c4b506ca0d6453f8add005a40d2266c50f099914461ac8adc899b13341d08a8505622a1a266caab15222e5455c411d8dfe1a3455d8359154d0146013850700a22a3c28383a115f1014601380470a1e141c5548af909ae0f7c25b84b3096a12c455a859100a2029c06583d50dfe1c2415a8a9d073a0e1c5798ae5085a3db47128aed0d9a16841f180e502150146045838715c9009e26b83df096e12c40288ae915a60e841c38a891596022c7b68e251c3a2b34234811d0e1e1c2c36087010a222b442848aa5004e13341ea451187be01445748ad307422a2426b838715963db4566808b1c4a3874234811d0e161c0425b84b10a5a163428883d5008a3b2a5cac4b70962164c7ee80d516a12c4e06b8ab095e30f74053840515e1009e06584ef0116029c0558027043a06a257ec4c50b292bee1ce8ace95ef08740554af180862a5a574c051159e2b561ce8ad280a3014456a4adf87322bd256ac399072e2bd2556c44f14ad1cc625b84b50962113c519405187361cc41ef84dd09b6135c27784af155a2b5420086ef07ba009c01780370e161bd455d839907062a7c56e8a7f15ce01440458e25004a03b43834ad588ee135c1cc838314512ab61cc8a90810f010c25780a71f4a02140438e9b02152a86206840f15012a4e232838315c91cc639883de950312cc25a84b1148a11245254419883239a202dc4191f5d014625b84b500a2016c54046ef88021bba540c34515b91cc6398840708020e641cd838315011cc6277839b072e0e641c1873115021bbe19c86ef07b92a0626b8a2995ea2a445738f6d15dd0f7625984b50b420f72398c0390e621424555473187322be2383c03b1c3a0ec40458469031a036c053411d8b42137426d84b3096a0f8c1ee80e501d20fe454b8043004a029c085811d028e12fa2b2c08b004913362c88ab087bf0f7c5898ad487bf0d8c1b28a8115f61334550856515e20d643838adf0dfa1be439880550d3e1a4c1ef83f90992011c5498a2181a628a2398c4ef0a1e2ab45108afc8acb159426b8afd07420e741c38a9315ee3db457445658e622a4c0238564957712dc25a8f6e87bf12cc25a80e907bd1c1e25a836506b22a041a48ade899b2c4c56a870715d21334556850f1d322aea383c38715f9133655d8731152613340458b1315aa012c25b84b11ee23a840538afd15f60874065858d06ba0f54540870716d31b0474e473187422bf2266cadf16262b5404584cd0e612aee57b839d15f9133602584b7096612d426684cb09de0d0c26486f907f2106c34983dd15e11cc65898ad50096029c06584b709622da4540836715f62aec2c983d51f2e1c0c3984b6996262b540258a2780aa289a5a8c3d50e061af2589c39915f929b633e831a94ab140c0d44a29805201a2513c02d015a029c10e80cb1c19288637e868d0d821cb474e85691f2d287e026850f1bd118ce31984f90ad9286675184d51d5517267bd83ba890f068424345c58b8a17247fc45e38bc619a24fec0951f7d1a16342857b0972060c1de49f1801a3eb24e8cdd903c527062d68286930b310c614838b187116962d385a50cd1254e28685d48867040c09b8e03086514962928668927b3d7401280c500b209a20a8c11f02a122de45b8d151a5e10345f749398a7a150c30f45418cc619642cd453b8a8214ec30f491f8cfe1672114cb690451148e2ad85228e73140c39c469b85b21a6a48cc5291fc50d061938340920319ac7e448cf919e0e641d083871751235646a839907422e5246acd6907362e6a3b4c3690b3108a662887691bca08a45c44231905e20dc1ec8824845708c411548cf919e0e241cd8da2919f2ec41c18bba84630914117824116b908ae1188b6104562dca118c24304611bae33186650882061c23846d38da61bac5ed46d3880210345e942038da6080c69448bb9e960f347f648b7916e2fd42038bea916f102c2048d1a90ab02dc0e6456588221322291c5230ac91da6628822b1bc908c6118824518a51d560d0831c8e933024609840118151ce627d84f519491a5627b84fd0a0636c2041c083081a100c6b640839ad610146b3405780ae) (q (ReplayFast.packedGroup 6 0x39451f85bb089628f217fc1611d8d039625b84b1000612d451983430002021c01383df0c46039418e847505fe057422684b1096e25b41fc892507c6040c5658a970712042c0218a88863b12dc258800307be021c000834301ca25b425a8a3307f2113420c892507c6040c5658a9707121b7c54440e5896212dc4b68623096a28cc239817f089a12d425884b714662494081844b147a0394169831c8687000c000802707d20d0a21ecbfd1be21a6a1f4c4b7096612c42228a2d1042292c411834b040a27641f68ff88687000c0008087004e0f7c25b84b3096a12c44168a57146620ac52383430cc63fe41f483f108ea06241dc4343896a12c40018a4708a229842298933096e28cc00080870776060c1a1400388aa112404383df096612d422b800314b613bc49885bb14ba19ec4bc810301ca0b4c70a4003889e00040018419087a2b2c1cb8ae2887b0e0c1c28ace8833000404380270879000e22b844f08920004043802707be000c1f18419087b2c041b18a8f07122b9220cc00115960e1c569400387be000c00084b5087a0d6420c443d876e23c42bd88c707a2292220cc08707be0d7c1f88a9315a10f8e1cb840107360e0c2068ae315162a6436f8ae0840b0edc1dd843506aa0624102847487bb27641db42058c4e18ac27641a78ace2bd2000c001010e081457981a7072e2b420d3c205034e021c01383dd151e111474a43dd8002021c102839f15e508161028397073a0d8c569420586c600041ee41a78002069c102836306db0db41eecadf159d0db61cb8ad4840b021c0138af3072e0e7c5688e95151d069e0d384b3096212d41028a5706ea20ac000832f010e009c2298451126629841a1817f0306386c7fc84ed068b0d341de4343896a12c41a182d3135e121c7a788d307a2297a1a1c4b509620db40338eaf11a60f4452f8eef135d08160008f00834f00041ef84b7096612d42588a311466069c51a8731145616ec51b867b0c4619120d3c4b5096212dc22a8a3281cb19540ba817b0c9e222a002c0bf0779000e25b84b5096228cc3988455093e28ac51a85bb146d00061ef8027010e0394232841906c600041028acc80030f7c04380e508ca0fc4013841906d20d8c25984b50b42069c00086fd0df21a7c34983dd07c61004001800514f22c4c03441a79592069c53d4001896e12d41a183450996000402a86ef14f110661f884b7096a2b6c576843d06ca2b4427f84010dde0f740008418887b2bb41f88adb096e12d41b58a7d05fe01541ee84199eee0d121f8c35906c20d7c53e8ad115da069e01784ff0ddd039607283df096612d42588a5709de115452d85bb14ba069c52c83d11dd223420d3c0e5096a12cc25b8a310af612c452b84c50b3503960d380e486db19540ba817b0c9e37fa19fc665075e1102178c2d305b2181c50d420587322bba0d3c087034e0e6457c81a70732119457781a707be13fc377844d06d200bc01b8e8514e1069e22481a6839f003c010810a835f002c17841a786da0fe423281a7039e0f7c013808708ca0db417f81af065e0ddc10242ff9d320d8c5768405153908161a58087004e0f7c25b84b3096a2b445668ac906d216842028a79152e01541a286fd0df21a7c34983e301d62af40db83f10882048c0218a211511073e0d7832f010e009c25b84b106fa389440a8a3b00160f4419f88bf15a20da41af83f1110211020d3c36d07f206bc043802707be1134225841907f211a42338465065e193c25a84b106961b1479a8e17031611042f285e91cda13b400781a7036e21043ad87950fe21fec19f82ff0b7e16dc3a08aaf159220140e78e0f040a1ad220cc02706fa002c19f8e2508322a221b6c465089211141b6441987422b4a1f8c51d0bca13b21b6c44b096e12c4516808707be05d40bd864f149e11341a589290d8a28545fe82d90e861cec35386d7026e0a8480041af8aba1564072846506ea06bc22484b70962111451641af835e0e8423b84490896021c1ef84b7095e05e40ba864f096228f42dd8a3f12da11344928ef30d5a1cfc5fe8a110bda19f433441af810e0f7c57c8aef06c62b4c27f86ef005e0da453f40e5888a1124253408787be12bc296836d0b1a0e640d7841909a60e1c1d08acb1512022c1ea8acd01ca021c21d83f10aba156433484c5069612dc25784b1147611142258621145a230c2dd8a3e87e310f404584af1c4a02ac0538707043a011453c8aa5150e2ac2043cacb01160f5456684b509620fc47128e1d075e021c24e859914bd021e25a84b1010e291c52f891f0b2a16ec33c8a62810f12d426384c5010e165454b840514910fc626f855907e20dd44ff835687e312cc25a84b114ae2bf452c43d5886a103c232900709ca0fc2072c3990b1a032c25b84b101ca1c2c38083d481cb168425984b507ba0f8c1fc840501ca2bfc54b44d386b206ba20cc1af06b20db41cc8acf073a0db20d7c36d073206bc57d836d035e009c20c84cf873a0e8426784c8883306bc1b6802707be0fe41ce83a10832133e0238a8c835f0f7c1b68399004e06bc564841f0742133a0d7c36d0b1a0e1c1ef839909e6009c25b84b1064e145455d86f90dee1a3437a86930e061cb41ea852f0742032c0d784d3083e133a269cacd15962a240458af0835f13cc20784cf15962a242328f6d0bf62a042a98abd0b6e) (ReplayFast.packedGroup 6 0x48c25984b50962295c3408a5a824711240018001096612c43048a64804f000c344802680830b6c09240278962010425980030cb6197400085a9096a009c52b40418006196432e80010b5201042388189077a0d641b640878d12000a020c0010842000c000863f095a131400140278696021c1de40038002048c21080010082048c013800309620ed42bd8a4d07a2232477484ac8083048c0208027000600042588179034e1084410822b1ff208141ba84ed0bd2093c1aa422b8962009c00180010246108441081790082142c2828b75149a04741e888c9017e0d2c1b583bd00da01c41f741a786620cbc19683dc82f3048c0138003000212cc25884211495048e25980270962048c0208003088a292a091c04102460c7421a83888247010409181890766093c330843708e1048e02081230cc60d2c1de4123895e000402081a706aa0dd41978179024613b20bcc027000612c40bc8820834f16a42388187067e16920bcc041095e0f942388187067e19a421d83bc8083009c0018001096612d42588a57105a20ac523804102f2298c2e386230b963fe478b837509da0d1425884b5004e000c523800102f2298c2598a570082188c0c489ba82f3009c25884b512f60c3c020849b158901060018027096212d452384b314ae1284531897b061e00040138003096212d452384b314ae12844bd8a63085611dc2da865302f205d432786370e9e1abc0e7816a804f000401384210892000c25a804114920f44463848713590106000857b096a000c22484b3148a009c24f84af0b4a15ec02084550b99009e224800309de3d640018027096a113c4634027897205fc79280030306000425784b507a2113c40f8a490af61a1402085a51d5a0eea001c02720da069c0138ed5004e08ac0018655096605d40bd864f096a115c834893087d317c42e841cf87420e6c56941a7845600042f881ce82bb040c8369052804f08ac2f88003000212d4258802702ba25ec25a84b114c60fe42578499034e15ec2d280410b99069e25a84b114c6069c52f415d87f212b4013c4b3096212d40018a5707f20004257862307d20fc408e815d07760edc05f80270b4a0fd40068fa50992233a0aec4b5096212cc52b811d12f600041fc8623105620b47fc85a908ea041c0ae83ed15fe10bc46743f1896a12c4001800107f20fa44bd83f10a0a041c1f6810d16ea297c1e886cd11a50fc625984b1096a000c52b8001045617c41fc83e908d225ec31183f107da10bc09a82fb144a0c0c55f8399158d0fc625884b50006041c4bd43ed80022a7c1d0839915063dac54b43e9896612c425a8a570c46191a178c4cd15e905860b0862d05f508ae11584b1000612d4178893308b225d2178c4b5045612c4001800112ea0bc44bd43b5895e1692178c4b50962040c09683f90b6a194c0bc81750c9e04341788a63061e0fb2178c4b5096220ac41684b314ae12bc31185c50bc619a450b860105aa2a52115c0030002115c25984b508aa296c49a897d092e040c0e7849f09722a6c0bf841d1bdd073e1fc85d08007000c0e78449096612c42258a64839f12c4327817b02ea12cc32a8001000611241a5813b089a0fe400085b50caa12cc0ba817b0c9e12c449b83e90be21b142d485d2827716d4285850506d61134033893705b604ea020c5050b29000e224822b0082093c17883b706ea0cbc2f485e10bda12bc00085a5017e0fe4258844d076a13b43ba87950f62073c5068002876b00042da865502ea05ec32784b10a1614142ca836b0d52019c1da83d1116a119c42e43b5943a119c49d42f18cc210fc013424f831612bc334834b088211ac1db422b8cca01040c583b5088200042d48331076602fc224857b0962047420c40418896134c22482f109620d2c1dc8e17077a010441e83d11dd21dd2020c32f0002010419f85a908ca3fe4091c50b06d901061bb832f06963cd4226862307f200040c38439024611c46fd804107e20e641d08abf152e2a2402282af154901060008dfb0962142c1b18e951cd6174c2d58e611106093c02083a104562a0c3f2890480830004285804115f1134e22482f107f20004225834b077a134c28585cd0b5212b437544d387f212b41b64473910a0f444d843ef86ee0cbc091802507de0cfa233c2d902750fc65778ad308060e6c54f804315210fb624c8f0f0d450bc675483f107f200042da8655096605d40bd864f09620cbc224844d08960d2c1f6883314ca24dc1de85fb1ff2142c282836b00ce0bc409d43558b060d541de43f1800216d432a84b302ea05ec32784b10b520fb6224844d08960d2c49b8a650d8a0fa650d82d920a6040c4bf411d8002142c08e8ae707062b4a08ec38707322b2a013c189076211d2001c10301362a0a000c4b7096612d425880010006009c52b8a39023a10d41db83b907bf1974776411d8002000c25b84b30962009c51c84b514ae0474072c3b707721994043c18b0881009e000808707be039401383f1076e0ee43318343831211d2013c0e500020d0c1db800101ca0d0c47883310006009c258857b07d20fb420ccff9107a0f443ba43e9896a12c41f48a5e86870d0c04383df06be0d64568840715262bca1f4c4b5096223c41e888d287c7188c23a4389876e0ee43318f0a863b11b423786631e2903961a1800307be12dc25a84b11466))) (q (ReplayFast.packedGroup 6 0x46416d84b506560cc409b86a50d4e1c7c3a18e3f016a130c7fa84770b6a10c205acee9042a15cc3758777016a07340a981570db915ce33e82f59c7a1eca10ac191032e1d82092c4e909b6173c092884f08a61e7c17a82db023e1fdc18b8445106212d42b98575042a211424e87bd1076040435e815710aa20722bac4e909b6173c092884f08a615cc23b879f05b60bd433981991d2e1c7c352813702021ef22b9c0230656004419881090861110e19683310bb21bda10ac1910f79049622986f9062e13a426d84e709c60854092879d0e1619ac65d873b0cde1e5c221878f096a15cc3938f5f0c3115ce2b985750f3605c43c6466f937e1e02092c21509d2136c2e781250f7219bc0cc866b00460cac008833102121ab42188cbb08ee23aa337c705024b13a426d85cf0022008c0848215061e226408081250d1216f4609810103220bac15d866e8d13113c421466f8cd616f47c886f4824b0c3c44c8101032219bc16e86890cd616f40928f910ffa110c3fc46899c7e210a337cc131c8616f44214215865e0cc416986890f3a390c42187b90cde0664187849302023a5c38e86ab042a1c0c36f468985a616f416d8e430f2e1e0418780870c36186630c86888df3114c37c811f0f0e0b6c3fa46f98df2114c2de811f0f0e113c22287f30fde06642ec89008d7b0cb419788f10d791c2e27484db09ce138c19683310bb2176c3c786c50f111c1e0b887aa8e0b113c3d9469382e21a4a35fceeb0eed0326222882c816b02d405980c88d130cbc19886be85e31a2400f8011065e38dc17847038612369a380c2b90f191be608f87f485eb0cb41988119022e0bd237bc5db05e91bd619683310f9a1b143e346ad865a0cc42ec85db0d591bbe05f83be8dd70c5c08f87f28193205c06487f28dc70dbc38c46df90160bfc41c46dd851620d20eac51903a90f8e330864285eb2004362883085730cb419788f085170cbc19883e282e30cb41978654823f1af436680c90046004436e811f02123bac71f81710f561edc1e387b282e3068418f865d1d4a080427484db0d06173c71f8eeb1d660a2c0b888451086405c3cb428b861e0c0c40741719d6605c4407880b05721e2a0b8c1a1017a032417a881d078e213208fc4e900461b74759828b017a0064271811f085e07840b882688dbb41ac71d46cd9dd21af2233c467087d0bc605382f086431a0c18d411f833e0b7c08f832105991b0671f87968d7f1e4c17f878a8d7b007c00880a706560cbc467462d8d0618b2357c81d07822112356c7a70d8a1eba351c659063d1a5619783311f891a4e1e783c5102d10e613d84388d0b19f47d58e608d03041c2e189ce8193161c196832f01920efa32ac57b076d194e24a847f1075193e195832f01f5192e1e088108c7738fc41146338192192a316c2e10635189e60d8c85056a366a310c621056210fa310c62117b60a6c5e5462185320acc638451b8a360c7a304c5031c610c8632d83208c0f411c08388ee8bc73c8c3be85e28c03135c7c445e58306197413345e38b3e0992106c20d049117862d483f68b8b1a5439c8c8f09e232322dfc2d513e916de0808c468b2b17842f682ea8b0719f47db456b842e084c2af82fa840b08142b58bc28acb0e642b2456b840a0e645d74565870e3682297c167095114765eb829918d912f627284bc8a37060c1344515878a26a227dc0bf01720df2277c57d0229134e28d8250899f3ffc49e44cd817a09a223dce570e8a11ea11fc23f0466406a11fc72f18c608fc5c441298bda04a20a8c19f02a112f61068e5289673eec36381d2895f27f4737837a89331a347dd446b88ca0fda233c29f05620ad45fc443f887e0a741578d40887f307414b8c048873045c7c9869a885f0b947aa441d861e16f431d416b82aa0c240b5441989ca0fda1fac42d035d0fc625e8ee085eb0bd40aa86e30d5e037c04b8f4887df0fe408688b685df055417743ed8a1613221f2c3e512760f0c49243e587823f3a1eec6831e0d0ed6343831a8767189472043559c7e24a41aa83cf10b50db63418e3686ab3bac4958e3f079a24a21a2c683063d0cfe2de8d0e863b13d4379411d860a0472041c0830e9108ae1158bc707322eca178c32b119d093e1cf839d176108ae1cd83a11b6908161cd83a11b61073e330844082eb0e640ba41a789f613d427f8dd282f726044f4856b14dd05e626f84d70aa105d61cd83971781058e1e689d482bb03a420285a107c104ee47c8101129d047616b827b0bb6186c53486d70dba058a043c493032a398a013c1810641000e0d08f02800312dc00080030966009c25a8449146100060008f01004d00060138003000216d432a84b702ea05ec32784b5093a112422a845712d628ac491815d1469009e00184b7096212d4519844b096a12c425b8003146625b401380010caa05d40bd864f147a04ec516811d0b6a16ac2268925010e23f209dc003096e12c425a84451465048e01d8564823b12d425884b71466111422585d2810f0b4c16c86071421009e08e80010a16135c0018e25004e000428581ce804f2a441cc8a8880070004001842508420db2001c0010006021c013863f0959009e1b68003004e3c64000850b1d2a133c1784027824617c4013800300021954259817502f6193c25a84b1010e295c1a58445027619f42e641238006) (q (ReplayFast.packedGroup 6 0x89413a40838a2e13dc29a40679bc2343a011ca0d10c5007e23a846f0c4612b200ccb811a220e9c6914011803e039408f847708a2115422c8011024a20b2008c16b0022007c0ab845900461144087845506620cbc17f80b506560cb40a988071046041400c80830c2a0dac03381390d420b8436b86b10ff9006600c80b5003e183c3058c0f0b1a30420b5c01f01ca047c22c845108aa11dc092879682af007c22a80e5016a007c011832b00220cb4197833102a620b441a845108b2208c0878797020a0f642b98c0b102e185430782b9076e0dac8178e6682a7007c228811f08ee039400f8459024b0064196832f078e0f4c0e68153024a1dc4478881082a7204c15c8772824b006433a80b5033204640828fd2823f039408f801f08a20cc4197846d0cb23c940bf84b90d2a0cb41c4801909d2008c26d80110222175409283c710221eac78e881c824b13a426d85d50022008c0888823108a3c743d9411f803e047c22a816b0031047e00f812508b2047a092c451003d047e196832f11e202d400f802306560044198810f08aa047c092836b0c1618540414125865a0cbc47880770249047e3258822816f0b9c2a581f8812f0b9c5364019803e0f7400f84590032025c27181e102e21f543e380b71cce055a05bc315016a007c196900d1bea1f243e284b7016e039408f84550f9a1e0c3e881190bba114472781990f961a8435287110d2e1c7c33781531ff61f3c14587d682e3019c0abc01f06560cb43ea854906d5025e00f82e1012d04960088023021e1e0c3e687c90f961f3c08283d90ae5047e22c801e81cb112c00f40b585a6025e190801e80af0664179401f80ae049405a84e90046136c1958011065a0cbc198809701ca05c436685cd0462007c17f880f100616ec6ce8383023e115c201810b1875007e36680b5012e039427484db0b9a073c11884ab003e0cac008832f1ca2055c7ad8383014e2eb2118c0b5012e1b340e784e909b61734072817100ae0494195832f066208c417f84a50d5e055c2dd83831b5d08c640383c11005055e195832f0662367c6de84011b85047e1978331070636fa072c097023e0cc4197805710120bfc41b847f024a02d43db815705da20fc072881906de1124118882f08c21c5c38984571e8e1e6a072c11f06620cbc02b880905fe02d415c87b7003e0cac008832f0662029c3bc809b01ca08c45d5838317690396196832f06620392176c11f0782206415c8488839f193c24a87bc823f047c195832f039e34441cc8d22839f0cac0e7828d870634620e7c32b065e15e20acc67d0c85047e71f8159079a047c3f98ee904de1dda0acce3f024a025c05a84e909b60cbc19885cd02b20bfc32984a5039e0f3442242599e86029a0e7c5bb1319056627484db016a1734092809700ae0cac197880f0b76159c6e383831b69025e05a863b016a025c1e68824812f02d47758771079e18ea02bc0b5012e1eb40ac84e909b602d40e785cd05da04940118019003e139c191832b09c60cb419783310b76125412c828d023e086c0f1805705e20e3a075d037177a36941ca8bb280af370c6e58daf1b7235446768ccb0b4603ac19a83370a32155c02b425982b2125409285bb09d2136c05a81cf0b9a008c1958011066209640888e7484b30bd419683310d8a0564092866b0c36025c189838f0f5e12d412c87270ade13142b887b70b3a15343d0438f816a073c25642f5824a025c35642598b7619ac39d906d13d9056604b81cf0f79025e0ac83090c36073c05a86190956193c27484db0b9a049412c82f102b20c24092866b02aa02d441181951326025c2d742598cd60cac19783310b76370c6e58daf0c6e0e3c2018a410e9d05660e780b50c3212ac3278313024a007c008844310761204422867304b214c438d856f0e2a056440e82f5014e16ba240c0b5105220ec01180110662115c085879f0206120422488308c9f126c24b88288c3338fc0e780b5065a0cc425686191e4a198432c81870882193a1c5cd871b1635f41c58d948c9f02d4741845a8b5f02d40e784ad0c9d01ae347806a839f073c145857582fe38e22b8c32d065e15bc2b883b70f55073e71f85751dd61a242ba86930cf202d427484db065a0cc42d784a7063e174c0c08645039e116a349c3cf0ec91a262ba86930d7d19be1ec90488aeb3ba40b5883f09130f3c3bc416b879a0f443bb4125824a3ba42ba41259c7e210c3dc81950aea02d44138489065a0cbc198884f095a3fec092871b0e3a403438a86ab10361b8c41c82ff1e4a202c0bf818902d6025c06f44ef89de1c8a2bac5750ef518661978331095a11b22bace3f079e210a2b9c32d065e0cc461983ad1859049605a84e909b6173442480b5104e0cac198884f092a159c6e48dad0802374205ac0b50d1202d409283cf0ef5032633e8ec2816b111405a8573105e113c1e680c88ae7113c06480b502e20f0440940c9816a0322231c19f1dbd10c608a83b6816b114c05a42f5865a0cbc37742598ce6118a092cee90249085674684c2839b1c043ae40b5816a049410a80230656004419881090f0210c42da86c10d2a1e4c33984630e3e1cfc7fa867d05ae1e0c3c482590399085605a812509461e5c77481cd879e1d7205ac1250cfa3ba405a81010ec20bd408083d307921c1c3db40b59dd2085400880230212) (ReplayFast.packedGroup 6 0x338c25e8554839b01cc0cf82dd046a08cc10e81cd17460cb45d081cf03f62c1c7ba8323173d073e0f58b6b0a2e073c2aa419f846e08cc10e901d033e2bdc06588690c3a068424a818d017613a47e08b3f1b2e330401684f70a2e014c4ca84b4833f08dc119821d06c2067c06d8eeb01b20c7c32e83bd09d20cb46c58d85075a376c4d544ed875a26aa0cfc03b043a269476f819f1be5037e0d080de89d7014c03486990d1a0f6c6c2835b070635f2274c237043e08cc67444e385863dd2267c0530a2e3e7225ec72d0d1a0f6c670835d0706337a0e7c72d0d1a0f6c5cf835d07062e720a6c03b0c21050e0a1814d031901ce7a181cf099e12f410e84cb09c601cc0ff85470a9e29b480d8fe5011213947868bcf0b9e139e1568c8680e7138c26581cf043a01cc308901a89c7133c26dc21d046e08d40558ba489a317cc5d341cf89a2133c0e744d1899e087c11b8ce8899f3d0c267432b8656078a267c239044208cc2678af716b9133e7a1821d047e022411d8233097a3c341528bd889970ed44d244bd897a08cc11d8c76898b03c401244bd98e608dc6b144b98972041408388508973216c080886e87c313442a983e108ba0e0225bcf531ef511fe23f828886eb0abc1588bf482bf057c0ad8024851b15e41468d2282af119c0ab8bce86870dd43158343077d12d62968ddb0a650186030805d031912ae1e3885c81fb03f42d88fb288e3091c7ca41638786058a203c60f05d50ff628b86e887f700f425542b7856e0fec61f840718450fee1fd83fd18550ade15b8c448613189432240878c360c2404342f986fa0dec2ae8470830b061417c44b1830a2702255c185138912960c28602892b06143b5448f830a1692245c18513a112260c2900289030614702447f830a16b207bc18501ed11d60c2860488db06142ff40ef830a03ba230c1850cd106360c2818c8887109c735443f8a321ada21cc4d90aa10e3e1238fe509ae072a0d6c5a103590dce27085d286831a340d58fd706e60d021c4c0091e3d0dbe28481e91c650d1e24f8f58862f142418b43378a0a18347f8433587523462198c57b1d890cbe28285d4865b02542b0821686570614293415782ae321a063c0c700490b8630d82e082e716a40b98e60864713dc016805501ae26547cf431783e238ca18ac6b5068d0c4e311864285ff389417f43078a72132c29b42f98a421492008c0111e4d0bde00884bc8247004409142f5802224f2178c0110a750bb60088ec885bf004449c41c180220702165c0111ff10b06008874c84e7004413942b98022175a145c0111ea109d60088f5684af00442c2423180223afa116c0111cf9089e00885de83f3004430f4121802204820eec0110e9500960088024831f00442764171a05a22e2038c01100e2133c06f416b8112249a02fc4eb00bd055601c8a5482a31a1c703413985be0542084c1e714310316008825302a6031205bc2db11e502ce16b848a814b195c002405f8bce0772011c30f11310086737805e803b19ec76a400f9c7e05ac0db81b5004239fc00787dd003a042413d87db05da1efa00ec1b7036a008473f8274801f02cc01180210362007400780b7044e08b477480a516bd02de16081708167008c0598221043e04e2059c1530046095c0db81b5004239fc3ee87a30fbe05540ca84b101663ba43b340b3836e06d40108e7f0fba054c18b81b10366032c13787910fc60bb421780b70fb60a2c3c24023836e06d40108e7f02a60c5c00e800f03f219f4774831f1d060c6c0118767014a063c3c287dd0f461f7c0598155096208c43c882ed05ce1f6c145c4390fcd08c63d181b501362dba0fcc1f9043a06dc0da80211cfe054c00e800f046202943b782b904d62dba0fcc1b5036207e41838c53043a0a2c16081cc851706d40fc830719a108c6774802083f307e410e81b7036a008473f827502a63bac3da826d036a33420fcc21d036e06d40108e7f003a003c05281f90ebe09d40da809d16e507e618381708273054c0d881b3036a316c6298255189904260a981b7036606d466c8cf304aa32d2010c13902d61efc084813900423bac3e9413980423bac0b581a1036e06d41768f4d1c7e10bc18f865905f208c409c81f900423bac0b5884b02121fa20fcc1b1036a0a2c1f5810903f21e64423883d046e123a145c7e7023a1f72084c153036206d4084413982a606c40da87ff0fb6042613683ea8043008427581b70362137414883210b9d008616582f105ca0b9c26e84eb0b9e06dc01081b1001e008c084862102720a2c2de87e685e3008c3dd87e906160a2a176c1b703660b7401342e182aa1a02165c02302a606c40da879107d61efa15cc7a901321dba145c21d003a003c052817084eb09d43ee830b0f5109d618083030f4508c61188305061a1f72118c7e9060220320a9c153036606d47ae83df04c507e60d881b5039f1b9c6424171836206d40b881cd16c2088c62941cd843e08d45b94171836206d4799415382a605ac3ec4153839a1fac0b881530fda06dc0d881b504f631a466c821f19e507360e682dd0f8507360db81b3004f0b2c164865b004d05c60a987ed06061e920b5c1b1036a09220abc2a118d1054e0db81b505ee05fc35182f8827306dc0d8843f190d04962c3877c823f0bec17b855f1fc9043e0458eb681cb015428c8274816b))))) (q (q (q (ReplayFast.packedGroup 6 0x11f472b423b97d20ad46874239804208fc62d8b7b0486343211bc12b0599087e10f82db0b7d087e10f8914846b1224711423380da3ad2112c6730cd629aa111c105020e23a2110c4ff0a061514654416d9c5605b210fc2d71215086649d8101130502b624a80ac83cf3e0c14441e1882239aa0efc18320be137c24541d38d66225a060c0c11ba1073e20482b6839b0adc2068e74838b0fc42f4818e83870d4429541c188263ea20b8c95b187105365a98b59071a2d52095c5eb0bce063a067c3cd019d03762ae8460819f0f3c79440c1881a102c6d6409f91c6236c011887880b3411c3038354806305040a3818c8043016410e80211c8a39243ac81130061020e18c831b03063b62039c36b086a116a010c02100b2087421780730a1207c42a6854f1e860c6418d809f02fe06040c1865b0cb209a416781cb1bd2002c00680c111be020a060d005042e0bec057c4e5051101ce21780210256037403983b506320c6c0c0865b0d060b3c46f80c080e7087402c8a1f03de00c601080af029a00c4067823d1b2e01cc6be40dd80b2087403b8e111e86068481c82dd063e037432c80b90daa084c10b82fb09ae139475d8de8825708740558059008a10bc71f8021043a01dc7a181a11dd2121c7a6872905ba0c7c04f8a1f0396196426684d71fca02b479c86b31c4a12540958ebd09520e2c110823b195a33bc590807319d5053659f823d160d03de2cf88ce819f2e8c0398b9c815f08ec11c8b0917862db45d8807389d209b40e6403196d608f4660402180b2087401081e902250086067802100b2087403980af134a132c36a8ecf0062004c36d40af80e6033c01080af0afa3b3a057c059043a0f5c0578a6d06360af43418311057e03040a68ef501ed05361888059043a391411e8109873635f2057c059043a1b5405782bd03860714004800b09aa135c7dc8685043102be1858059043a070c0e2800909aa14340f0862d057e16f45d3823d1b3501ce067802100b208740f281e7143e1b54060814d065a0ed45368f5506320c6c0c0865b0d0605c403980af047a2cfc6cb80d10be6215c0e08d9a815f033c057407380e6042448d81c18eda0b320a6c0cf00b20794060802103ae0ed47aa831b0d06237a057c0af1749042611c823b054e2f1a060c0c1047608e45cd40f789a22e8a041c083044208e45b840cf80422bda039c27104da219c18888ac8043016410e8073004103065c9823d1ac502be11e863081072e4c1118cdc803f007c25340738a1207a4057403183ca077c7e084d5001637a2010c0590042042402c821d006201cc722403180b200841b580731231008605e80df017a0164007821d008a00840f38e6501b602bc26b80311ffe0bd475281211e36056c0c6402180b2087450f821d06d614a40418ea50042112c04f4083843a01640228f3c80e707947a1405980b201cc714821d0156053202cc769029a00ec039800f043a016406080cf017a01b42c0802502b6020a067c14d00e6016406080ce8107003c2c082690cc600c417d828304ad01660e0823b029a00ec0418073001e087402c821f017a036c1b08f35039e02240128c9501ee074c64d83ad044a0da465342259dd20c34521421f829a00ec10e8611039f070411d8221010631520e0c14d010632141128c53011200ec039800f043a087c0e780bd01b601b42c08269004a056c33181c0843f053401d800f010632141128c5301120164012807304ba08740e780db01ee0d8479a85b903a702242b08e5b05fe0e020e7c14d0106073a067c21d019d053680d808380e6003c10e8233043e08dc11a8ba519d2020c25e80bd09b609a4018814d04ad07060e082fa829b02f41348663011240140a68d7d008e0d9c30e8e8705f616ac7ef8626829b02242f183831b15020e11b823300e6094c10e8d9709b633040a680bd04d2027c2f881d31bd61cb404141d383a62c6459f83611b0913a60e682711fcd053611b823300e6094c26d8cc1046608dc6cb84f7043e33a411a8ba5043a164c361814d167d136e11b8233043e33a411a8ba5043a022405686b30086306c31382a9053a358c7f98d3e897b08cc26d44b59aca0ad460343238506063a0cfc67d0a3501ce039819f043a0c8c110823b18aa0cb464d838306c6323a191c21d033e32141128c53065a16e2135c48f031d073e10e8c85044a05346294073833e406c039821d039e12d4110823b18aa22347f284df1d9e09ac7748323203209b44d38311129112d60e7819f203601cc10e8c83190a163c1128c53111a3f9426f8ecf04d63ba47bf832383f60b7479c81e284d708747f284df134a07ec16e81e3001218420e7c19f203608742cc8ca704d601dc06d8361063e197400281cf044208ec62a8c95065a13b464d41cf86c2067c6538599043a32141128c53065a073c4d5426b833e406c01d821d04d6088411d861118a909ae0cf901b043a3214112861118a5073e63f83ad18f907360298517005e13d40e6419f833e073c03981ed03ea08dc119821d09d20cb46c58b3f198200b406b84ea839f01cc0cf901d046e087c119821d19d222347f284df09ae157c23a85511dd62bda0e6c6c30a6609ac4ca419f846e08cc039819f05ba07340fd8f75167e365c1918d84839b073410e8073033e00ec03b81eb0c2200ec10f8233043a339c6558b670a2e) (q (ReplayFast.packedGroup 6 0x66c26144e98042271c450826f13d50f1e27485af07a613a41e385ae8bf70c0c4c8428980163f8207cc28901f20a1a076c0ed0881066e0cc819a8be319f481f426184c2417a25ac4b509cf0f341e7889c896b226c1e889e289370a6c62b42ab89360aac25a84e7179d12d615382a517b5126e25a83ff87fe31e41598bcc838b196c0e2435386a631ca242c49b09090aae15482a3055630722d6c5ad10e517be67e8d01053633c224dc49b17ea0a94687449b854e0ab45f4448599fa34041598be68573126c242405d876e0ee402e863483b3076415c41e38572078a2f5c00d0bd33ecc2708fb88b7316e41e683cf11c1179e06383bc87bf305415a8d7e818b082c0624123801e3e94091414f829e01b203bc07700ea01b215bc2b711960f14517426584c60f7c1324485890a299a046cf7b0119122e16e848b03f503160628262813f027c4304305860a0c0c46c43f185ba0fc21fecbff05363112192c3fd0649178e01780371615177e1618f848bbb0a642958c568baf15642e945cf97c6305460c8b1120562f7a2e6cf7506d50d160a586fe819f033c1a245bf83ae07ea2ddcd09197a2cec6bc8ce52056364a255c4ab124a0f2c49d4345868a22fc1e18f28875f0ebc1b545b991ba0f4453540c78186031a1e3c3c710d916de15782b11855048609082d08387198c0e145b3802a3ee22d8c5fb1f961d4a0eac6c703a90c164c3830512cd16be2748875079625b20e2c6610cca07122aec55d1c4914c629882d505b627322d6c5ad055a0a545fc45ad983a0a4c6a045a58876152a298c8ff05ae242204ac0950a61168e12a86c28aff15fc7cb447d88fa2c122cec08f06fd161e21184ac8b0b0a6c1598bf68337066c0ca88508b03171c2e5818e8aff2da439a457d892a029a2b9c0451ca914563b18515110915c67b381a88977141c26440f581ea0a2211fc021047d0d4e3048d5680cb0d4c032446b98b211ac25d8d0e8adf12240c7454b88c206142f7454380423464681824516f914ee2da82f280c3018428f4535817a417a07cc0f905f912d625a8c7289770aac62d446b98b233f2205c5691efd0b2e16583b687f71084256424f853a34ea0bac175049d0d161e888c0849f093c6d683a117590c8e3698666856f0f0c1e888bc84630adc11888dd079628fa118c3c707a623120abcc8b1b5e0a7c6a140df8c42055a06dc4d1190501b61b4806c80f712ac1e985fc80db01ec03680df01b60d12052c58d1a5901b61b2806d05d60c8a038c4d51d1101b606f803b00e20d8403d8eeb00da036c06c80a1001e08c409084bb014a38fc45d42b791c229ac1e48a42839f2fa468782a119e5073629d8bc880e3073c06f81cd0d66037c06c80db07f63bac08d8071056e00844a385b713350c8e7a1807a856f008447b8906839f01ec03680df0d66003c06f81230519070e0e181f880f7037c01d89ff00f5073619180de82e3073415b840b039d05360a68171072a0e9c610418da00e139423540f581f203d40c640dd81ba0dfa295c2af0a550cd629a8b7d066a345229ac53507460e945c445359a5a0e9c5c2452b853a33ca00cc52b00310e2e62d86091a050bb66c6853505d9037e1b2836901be15bc2a14357834212fa125c67d06ad037e2a587690b3e0e2c06f84fb09ae12a41028ea30042164c125899a8717152c2cf876907160df426b84a9040a3a8c0108593049622741e289d68ab31f0424740dd8ab203722b7c0bf01bd155e45b846504050fce23283f28a970d9446745439c7e1da4239c473079e0f34443453b8566319229cc4f71f7908ee11d8c5a8957217c2558858811b0ee41db8f350306062c046451b8a36225229bc525065914d66c68c410812373a298c5e30a3105860b089fc8a5714ac7718b888a570e341ca8b7c8a4f196c18d45259e6a167a28dc9db07a6277228cc9fd02c23dea276c6650cc616cc16544eb9a1e2fa42068d028873138421c44e992de21dc1e4898289b70b2c1de42ed9b66102c6d5412b82560bb2268c4d1055e0a5c60044d19a7a0a7460c44bd98d62f4414c8c7a8867014c64e42e1860a0b8220bc66b097909760c8843283bf09740ef4173882e05ca008cf5d00210bde26b82f687d700841f54275801e09d213bc02104ed08963388224899706543ab43438afe0d0a184c67d06110d1e33d834687ef119420a84d706fe006c26c83f6897b0b644574433823210ca20ec66b0839046e010811a88f73cec23d897087ff0abc1588c128717002c6f34323807637ca044c0891f0200940adc15b064508467b4821120c90b262d5838a846f0b344498120836708dc0d982c8839f0ffc0e78da8895312a474f8b8889530e841cd8d18892f084412442ed91260bb2191c00f06460bf205ac0530a2e02d223ecb33074e2cda23dc4970936294223ac8ed127e3c7449443138c920c4c253432384220c8c17d43f19eea07ea072cd091b022cec65e80e519c9073673a81cd0e4a0ada1ebd04d095107160e2846085e30bc423a43ad8cf2191a1c5c5a901fd0e0e2a1818e86cf123c7b143578c4611821a8c40d080a35da188c39907422e720e1c5e903850bd626f8356857f0e1c5dc427189ee09c215ec4250ba109c60168ccc84db003c01241bb8c620e540dd426991f60b6c4dc42438042333c67f822f19f908fe5bc8cff048a33f211ec47b0042) (ReplayFast.packedGroup 6 0x4ec0138c710042140c1af8d4b01ae235a10fc4f70afd055e27b805502ad04ee1b18d46804f009c09d8d3919f6008418c832106363d540c0865b059a14c2013c13b1a720c745c8824719f6336c1ba8d530ae607a465b825506423d542d78027043d0dd609d8d3919f635542c783b506320c8418d8f550302196c166891a86733d54036432b8b1e355205ac0d301690bfe0108cfa82770bfc5988d5502760c5c6a984f1064a351c7f48a1f19f632dc2c7851700a61b0c7bc82550e66336c34e82471f162e42192c3991aa904ee17f8b311aaa0c9402283291aa613c409d8d471fd2287c67d8cb7048e163c2d18cda865307c472a413b980a0bfc6aa83291dd601d40178cfb0b1e04ea194cd55064a01141c685111a990c965c8831d87423552182c3591a950bfe0f7814e847707bc01741cd84760dd40e642f5891e3bc2176c58510f6304a163c53f03f2390215cc4451ded0a1e32d83e284ef18fc31e848f0add02962db80a4846713f42b84215808a0faa0f5c6490c8e0dcc28681f883cf26143038c25072230820efc033005a2c0a0eec4d909aa16cc7d941ad865206b20e9ce3f12aa0f341e789571dd621920e3c07500da03820dbc199042a04da0d3c07500da038a01ec043007a038a0d1cf4d0ba200ba0b8c77f0bad056e0d080771d5d05260f5814882af00b445940ff88161bc207cc67301f100be01780e281e7157c10b408989461922039cb8b074e346a037c461058e0caa017c06f00ea074c017861d00de0c5c0218075043a225c0868fdf01e60fe471f8ee9090e0222017c06f00ea074c037804300ea028444b810d1fbe03fc03981e5048e38fc16e84871dd201d408680f30c3a032c7d384430bfe0ae430f802f0b7501ce0fd852900e503fe213836a811301d414480cb1f4e0d8c1af85ff0572055a037c0e300de022471f81f1090e0d8c07f802107d6167c14640ff9dd6058a044c06f03e20924051853f0a8e003c0d082dd063e386471482330cb20a2c044815b09ca0a1c06f40f98cea27a207ac1a31d5d01be03780e2814b0f7c63d40738c3a0684714848a80df3ba403980ff00de068416e831f1c5238640fd861d0cb23e140ef82fc80df03fc0db807300de07ec30e8869058603f40d08f4d1c7e0c7c7148e19091612fc32d86591f0a0fc41458249092e144c2cf82ff088214bc15c861d014201bc03a80cb01ea116c3158631014a14cc07c81698e6a1b3c13b40a58b2602920b3c4d509b2079a07fc07301bd03d671485cc81cb14840e340c193ba0f0c4e940b58b1a133a039c0e3008a07940d8807303420b7418f86590cba133405a8a1f1bd2135426b84d901ea187443480e105160f9c07f40b583420c7c32c8ee91c7e01140d8821d0142091c30e886901c212fc14580b50182039407cc41f0822077417c82b91a420e1c69640e58c3a0bf403a8eeb0196107c208835903ba0be415c80e504ee0c14365868d07ca0c941e0810112dd03060d080e1088a0dac01780c1051900be77481a1063e196430e80e11c7e0fe4222836b1c42030427083d702ce03e415c802e81cb164c4de40b587f2032c05a8ddb0196107c1ac81dd0572039205ac31d1bb6173c05a8277006e069c19c40c1817602fc17a84fa80e7038c02281e5036201d40d08f4105ba38fc18f86590cba133430e886901c212fc14580c1143e37a426b84d901ea01ca060c61d03420c7c32c8ee91c7e3bac1238e6b095a05a417e80c1116e34ac696858d08d9030677480cb1c7e12b40b485bb1dd6030423683cd0609030603a8eeb05da05c406085b10b1e01641fe4169895a01d47758f3b02d211ec23a8efb1aea0fba1f3c3e71d2101ce03980fe8a8b13e42788d328873182c21c8f6283770794724414d81d606ec159814c88db28bc1e08a4c8123062404885c884c70cbc31e846c833b0794123826280eb01d40ce45019dd622ea0cec19d01c202fc2178eeb08ae22ea110c2210a010c0618085fb128d0dce26a837281830304621451d925a260a05ac0b51af90c765928caf00a60c72268cb4905662c5214fc29f18510c766818b25063a342a14fc2b31b6902d66bd8b39197202d466f424f849e31ea0abc29f0bfa01540ab85fd0c121bcc2a28ca281b7134428e80da837706ec7e1463189ee13cc2788ca88c5732846e782b11b250a7e6a48c93053e36e20b1c16320ea278a07ac0f520be03e2311cd350c4333e41508bf28c3f3424697829b19ed120616284808c371a1c6fc85148c33419c3914397808a37b2188c3971a3104261888109174918463438df8805f00bc6d7829b1a8500be3088619005e373a308c611005e0a6c6a7461185361842017c02f19920e34663461996920e8c5a24611965e0e8c596460787460e3461a4605852e2f92301c89f00421d444f4452b97d214ac62d45ff85f211ba0a4c14900d90c061858301129517f658f8b45053e2cb219cc6ed067113d61ac83b88907109473544798036056c10d402f89ea00ba15cc2b908f2261c241897e8bcf10941b544db869a136a2adc08f09b50c965f08c2f07b630d2017c02f0649048e4ff81228573124415c405d8c6601720efc18903bd0bde00782f684c3156c13044c5836e131223ac10d08e902260da8088862b0c9c18a40b58b1e02d22f2c2ab1fbe0a422e6c5cd03f50d3e1a785e68b5f0c6c2f283188337))) (q (ReplayFast.packedGroup 6 0x12d211dc50504d5051621283ec827f029c09f8145092902fe05f8e18834b390c25641a38a0a182c2a84149966e0e84582405580aa05220afc9a107ba068c0af8463121d057e0d1815f1402069476f415f8c26068c343815f114a112450089a106620f244fd41a39406057c4528e3f07a62802070c0e300c203820afc28b06da0a440af807702e2068c7a1417180ee3bac3aa867d005e0d9c243817082bf3ba4148823b06da17440af423b85160db44d08077090e3d0c77581a3047619f428685d685230a2c4d0428f8cda18e2145c1a100ee389a144cfbb00aa3e6a139c10101ad03767728fc7076e092c06e42619a1a09065bd8237874e340a11ac13301ad076614c829b0529071e0c88dba82db02fc0e340c58016006c062401183b2004206ac10109260c3c26580d502d9087e2cc80ce84270aec70941c1823a26220dac5a9038100960da8025041e37a20fbc1e503ba37b20b4c049046d048679a832d043d035e0c58c1502422fa460d858f09e2062c60a81f71622035c1ac8169182d07de0c58365182907a6007818f043618a423c41bb83d239da0c5c399183504861b18c18822707c4089411f85460a3c1528bca81e72f645e4858f17ad02ee2698b5b04a101460c18051008a03cc0d8828b03160624164860f1c72392a028c045065203640178ded0392135401780bb017e3bac1b58051117503ce0c1831901d606c4022828b01e2036405c8183005e40546f684d5052201d41b68e3705d6196c09040bd85fe0a22030c183043a018405e81bb063102f6030821d1f2a087403080d91c92072c284823b03f9018610e80d9017a02e477583eb04c214d40798241046a01840fb802f023e3ba419b411f843a0fac05e80b90426062408f4061817a0624120818300c207b418c4241843a0fac05e832d00420904631838718bd0906010829f01b209cc594824116490a7e27e84f71a6109ce10e83eb0a6a137c01080d9017a060c14f82bd04e601540298d1d19660d3c1484273853e00b4065806904e61a6215ec0d9048200b410e853509be008405e80b903060624065858d099e09c42b58d05195e0a4427181fe853f008469882411a1509ce346821d07d602f41968021051a09cc6918f9906b23472139c21d017a0cb40108241070e341a11ac4a502f107ce1b585e71dcd041e1aa810711c9069e2f98fb4826b069c09a85c71cd5069e2128fa8818f031c1dc41358c1e0af2075c14b1bf501e60f881c901d608d4194800d062e14246be81a700f204d20d3c29f1af904d614c8d4481d707cc0758317167e13440f8857301d607cc11a8509167e2c2409a8421074a2d0a09ac60d026a0a6459740eb865200340f8850901d6069c03cc0791fa20ecc19b41a786be0ca4004800d03e203ac2f48651046a15cc0e481a71b362e941628d0d081a034437941a783e215cc0e4822b056608d2075c0eb046a07c42b981a701a7035c0698b88834f07c42b981c90a12069c21c842102e9069e0d381c903621a1c2cd8463097209cc0ba40eb83e215cc11a83790c2a0ca4004850901d60b0428f4379971e0a845e340eb86be19440f88573022608d40e48317049a188c0688379012a03aa1bcc4ff081a1bca160c1511ced08d618b81f10ae62d640e4839b185101e603c85ab066e24bc7e8863f0c7a1184160823486eb3bac03a88f886a310d41a8416182c2396a12ac04504a90d4620783f300360f52195c0d301ae2e2a166c3511b210b1627c84ff1af909561238f3c831b0c9c21f403380662d94735841f073a2efa047c3f7082a1324005800d031900ce0198b57073a2efc0478bc50a1610ac0dc82a91732183c09a82cc811f00cc15a8b5680670e745df804b085a3a6416284d709ba03c4019808f073a2efc04980310215058e0b18eeb04a9023e04780c706f90afe05384d3015500ce1c38565057e0e746e08f6b1b8a13e4019832b186d00ce2168e6b1932011c1b2835900662d046db83f5144d0cae2b282bf073a37047b58dc5083e39ac15a8c98857f0e8415f42918522378a0a0c00f0281005e00b832a80f3199403c435d86660a321a7c3f103fd0cae004834e83ab07547eb432586fe156c1bc431d8a3a0f341e0896e82bf01dc0af429598960a541cc8c2a852b0d8c14a8365162d0a565fa80d71892312c14a858f09e205a60b48f96852b0d64618428999e6343c14a8cfc846f10bc1448e4d05ba149c11b41af884606ba182c6d902963d5217fc5ef051e0a9c01342d19efa086a090c12105a2028c44042cd96ca0b165c6829717450a4605e81c684ab41541e283cf13a9087e1db82610771057e01781fe8283057c72e413b8202253203cc65b058a11fa019c075028e05042be4027804e31c403c8cb70276354c28b8033166200b412a40339aaa009c638829100662e4401c8d47043e01e465b813b1aa6145c27b858d0a661cb4346835d1a960f6c2b68d4c852301e465b813b1aa6145c013825518e1087e03b821e84ab33ec01085390aa9087e0138c71019601e465b813b1aa62cc402982ff08bd052601080d70e8d01e667d813b1aa60cac6aa802718e233ec09d8d53004201e46a5821f16623e8401a8c0502920a4203cc25500f233ec06b835d166109561cc8d4680f301e41928d4680f301e41b28b3080f3009c6388cfb0276354c0108079060904ee67d83691662) (q (ReplayFast.packedGroup 6 0x225c23b829503360c2410c8591083901861b48061017e0d8c03080d9051a12a4045861106be3cd405185050842182c05485d30b56146405380ab037a0922054c4210871028e1b1835f00c2184405480a31c7e11ca054c4a9051a043c045812113e202a402283eb096a007422783d101822252051c363051a12a408780a28183155c10184191c39028e05182470399028e12481f1090901861b180d906c60da408c8eeb01c60a342ae808b0bee389425284e502f2018405180b5005e096205ac42104c5018608c8eeb06d2038c1b1828d1c4a17dc2ae84a502f213942cf8e2d00c2108419783471d4208540b1406181c602d40b18061000502d614680e31c5a119404580751dd602d426380e1091a080c060411986c60a342548e25021e38b42728119019e113c24f832f0aae0ada08cc363051a12a42fb87228207118c08c81030492134c1288151001e15341758687063e1c8c0bf888305e205aa08cc1510a9a0ca428485730016040c2a4854d08c6150412682eb0d0e0c7c391817f0aee220c116827f0fc1040e1b1854d00023bac05584a881f3163c07ac02100ad032e782820b025502d624e80f506f502ce0fb80090bd500760598455003902ce00e86d1096900760e980cb0166241c0c880b513be27a400e89e301f2263a00ec9e90166241c06580b513be17640e9810303220464836825d026e0f6435389e10e8641bc00e89ea819702cc48380cb20420b6c4f440cb93ba113c4f181d3092202d44ef80b3120e046408081b7096a058c16581a102d902ce059807509cd02d683980b505b6112c4f440b5888a04b405a80cb05ce266a065c445025a02d40e9844913c62774080819113d203e42e082f313960b744cd405780ae04f2059c45713c5015e0e98001032a015c44e8075120e02cc16582dd0ce601dc4e5802f020214ea059c29100af02cc483845300ad02ce248800107ba050c09680cb032a00044f480f903361c7c0bb82dd0166272a0bbca6d061e27aa0a1c057028604644ef8447028605dc09680cb13d2066c38e86ab1e5d050e09680cb051e27a40cd871f0d4a050a147c45100af00041ee89dd000227a407c828f05ca0b7448389cb0b82041402b428f9eaa0a3a148cf4311390a3e4f4890705b602d20c9c2910b59026e0c9809b051d088e111815e869f0b6c18b433b969a2e2c2068b7c85e309fc24b82f08673011c1b54331896e27f218ec2a119e90bb61598be483b307640e742c19f0e397c7cb412785823782032c12700c9069e27981a6831b06ac0c6429181420bb20f5c0a107fd06ee26a831c807300e414840178a1206ea00ac015002d063e2ac818e836306c40f542778a0a09da131c2631ec50c7627084da829f053c19c4317862e38fc4d94317862e0f3c44443179dd60f344da43118a163f62147c567051d048e03b812283170aa4151818a861321d41e8898280e701cc69a40438092010a180c561119d00f6024803d0087010c128403d807a29b4721804b0086161c0ba403d80020b9c2778e3f007a008425a42ff8042180a178c53d07050b2e7758f4d13d10a9e01082a7096902de010889f10a6227444d80b7111d0a9e76080008527197450941c78202045c2ed827b20ba071a141c21d0a6e08a210fc0d712060aa41498c6883bb14341cb40c783ba39da04ec09b013a074a05ac8e7021a0b62056c5d101a9028615382a5052900a601484f101690236080831c80f701ec25540378072178a01ac037006a2c72019c3a10065017e02f83630b31017e20f8411084a0d64227805f001e033c19e833b1e6a028401f808d13fa0edc06382cb050613b2050c0a1008e0932050c35900be113c0678047024208f425a405f808e0d94071404786ca011a02ec39d070a348a023c21f1c860d8c2cc80a10ada011c1ac80a105e1011e050800f043e0d8c023835903fe07f428780cf09ea0b2c02e808500bd028610f804710d202b40508258815b011c0d080ac843f38fc0238145043e00bc17bc8690c3a3bac1ab88ba843f011c1b18359001e38fc2b68fa5018e087a178c5150caa11ca048c2af05620a52046cf531ef60244237403f9e6a023201dc03b007e094216cc2f105b23022178c39918210b66608839d074230345a78f6b052a107c2da8e6b055503562e18294800338fc0108999079a38fc010800105b2267c4cc899b08c623d4775887d01aa074a16cc02113360ed4010899b001e046c1788ece800300844cd846300020bac1da40018042074c010899b08c623d4775887d0d0e003c08d82f7133e040417f82d305b226441808ecf000204644cb85ed05be118217fc021076a266a17bc62d0042266c23188f5133a22c480942d989021a12162c1cd1eca0a2a160c2b109350af63419062853f18f431f84608287064416d90308277013c0a1810c820f04ec083412b85ee04aa0ccc89f111e066444d413f808604fc36c4291805a193213ac27505a1095e10e83eb039608f20a1c0310286013a116c00f0459054e129815304ad033667c8c63053a2fca000c001019905f6000817c851714ac2ee86051791036606c83111a5903661cc839d1a29014606c81fb00a207f20ccc67310a6066408b82d90bb60a2c38f84c308ee0a4445081d3020204dc82986a10b6a1b5c184901f0d350a4626581d2851719cc0cc80b284d700840adc16302b6) (ReplayFast.packedGroup 6 0x4600881bd067a010a0adc15b0c22058a0a3cb2b05662c320a0c11b0cee114422a83128237183c19040ad87f202b208ac1150169041e2d284608037006c0f440e585ae071a06ec42f000103661b08f3481a3015408f858f01a22e9205dc0a7008a092205ac0a901c902be0bb8e3f134602a41e980c0802f0374317810d0ba2005c0a340938642024c30a82e9018211440838f11188d024e2a4867f0126165c06c86168127183c1da405b9a6e116a018c46500b6139404990070b3a00c40d7406f9d3a3b6c05a4039807201bc63a82a5190101be15782a91abd00e66128bd503160b6201bc0bb015500d601b8039006900ee057803b008a11c40db8140807702bc3128005023608440db819b015600ec0b7824902ca07ec0e082fb0a3206240b9806f0cf6085401741738c4a0bec0c381fb049219947e3852302e634da0b2c11b01cb38fc0dd40af81ca02ac0cd8fd1036e001408d867d1c723b4c0c080af05ce0b740ce8045071e07940df80a70116071433282b902ca06d422041c583ae19842b181c483af070c230419d8176134c12482d103f502be0ee859509a6092414980ae81cb113407280ab0336001471c8183080e067405d8249041a07ec12f81db03ea075c21b824b0bc1075e0558e3f01ca38e40c084070236075c69b802e83af38e40c1819d000a02ec0fd867d0492097c24782e70cc216940f94129852e2fea072c0ab03363f4408d85ed0252075c0ee8e3f1c720394269818304be092c01784af077508561a583be838337742ef419987462f52095c965131607044b44003800604aa065c0030331003e00780ca8423000c15f400d8006003201fc003007d015e0018056816f000c05b418f801e063a05cc00f0171082e001851a827f000c09f40bb800602ea101c00f064907e60018304813f000c04f41f7800616e20e1c00f0385071600781c483eb003c2c041e7800612e2087c003021d06ee0018472836f000c4ff41a3800616220d0c00310ad066e0018fa4832b000c3544193801e089a053c003014d02ae00180aa8323000c42f4179800621f20bbc00310fd05c600188a082db000c44f416b800622420acc0031145054600188a6828f000c4664143800622aa09ec00310b903760018860819f000c471408f800621d203bc003115101460018870805f033c001cf4300ee04f401780dd011e38a416e80031eea014209ece3f00ee0bda09bc10112ed04b62c6803282570bfc2de84e8823f047c59c8399167d047e59f8047023d048614e80d6823f0e84583411b8c3200142cc408f80ee0ce202ac12b1b2e2cf40478c8309fa04b468580550241023e0478d990906046a047c13d01ae046c09b8ba31b2e047c1d48d8f1b26023c1ca8d88827b110c08d4137808e046a096c3991af504861ac8d82823f048408f8b3d02570d9408dc11b1af5048627c8d96823f101408f8121055a3582090cd7b054234f40598cbf0866342a08fcd97008e00ca08dc3991b2d042e02283288207109418840a981521662030c42100c20bd2059c1e5016503b610f811f05b20abc14c8c6680db11641b5806d1d620dac03b8455019e0dac036901106d601b41de81831e8103965368e39049a060c1248267008a3fbc83340cb837a06fc0eb80ca81c70b3406b40dd80ee038a027c4a7049612b2017c005005d010e021804e81ab042c7b080ed08b5030e0238250816b13c437d8232815f3b5c23040a9876a185408140a381460e841cf8d6e81472e6c1ce8b9681073e5c666872d078a126200bc10501a9003600082e700ad002e15e8509002e044c6f48edd06360c64041800b001a196c32c817f03020b3c051856b015e085a051c2fd050a064a046c12501c901ee292833080c318fc723403f878e08c408c807a806b00d45e840058c160d7c0078e3f000a10840308f35011a0fec253863d0c7e11941a18489047615ec01f843880c30184046c0050a0a182c0464061800a018471285f709ca02d2030c0050146167c007824d015209dc08d806081530014210860b1ded028e71f83fb000b0d8c05480c302ea00143058e3f06be037403080cf1e6a028c08a83bd03123a4c2e8860112bd037605480c30c163a2a061ce3f000a153430d40a9801e02a416f83ac815338fc00280c3001e1414163403f822a0182002ceeb000a3c0401f80a8800b3bac1af860b0a0a00fc2c580050a0100fe1b48e290c1601847a1803f02e21742061c67d001e0d7c0d180cf0376030c06e40ef9d0a051c077407580ea232c1e78e3f149901d679f897300ea24ac71f8a4d1dd2008c52940ad8c5e02b208cc30f04e502de08684b905b1015e0108001054e015c0e982dd20520f4c05b40e184de088a06cc6150b31030671f84731e8a3ba44db8375129e0db44588316817f00f41a240b983f20562046c4210119028e79a8430811b17442ba85d10ba616a42d38e3f003e390201fc453089e0d8c0fa854d007e1874243802f00061084209842901720be40f3808d07c900fe227835f0a9a00fc79a80ce807f113c1af854f0a9a045406783b70a9e0454227836306be153406786a9077a060c71c85b90b7a00fc0ba8421045500fe227854d0a9e1aa4169852d04d604541af80cf077a060c71c85b90b7a17e439e872b0e861c8406182dd08a607c42a3853f049200fc28c856113fa07a41088f53066e)))) (q (q (ReplayFast.packedGroup 6 0x8740468113004200a2005c21d005a0014005402d8042001c016822f021e011410e80471d4209540108cd3071a3352016c02d0042001c06b8d05021a0d941cc8d02821b0154278810d023d00b6087802106be00b2087c021015904362b482c081c3008403c4019821a008407085430802006403c40e180420382086c021171600841228d0e820f087450f41038ad201d2070c33b048a13aa056c0330951027610e80ab047102360108484811737ec02b810c80f300cc19a406b80b20a540568103014d013605a82e501c2079a016c079000e01a4016801d009a340c117825519a500b6003858d011500a6016804d005201e45934029811a0134016800709e2163406081e50052027403481f919623e540e58beb168e1b0c68d84d70e5a094c7f28cd300d60c72014c0070b1a03040f28079196200a45be404d8732001a016c02d000e00cc026402d8066001c1cc802d17d60abc681408d8066001c045c3991a2d020e00281251ed6048c1b5863f01060494250811b0246022c0878e3f0c7a023414f848f020e10ec09c845a824b001404184a102363bdc31f84691c7e18f4095837d024a04cc0a2829f091e064c28581350762056c00a834b0452152c1968e5b02c209f413680d90275051604681358506056a099ce6b02c63f6c1d74125823618fc31e8e3f010612840958ef708d2094428681630ba616ac092412b86ee00ba092c1250a321f8411e815a810727f40958083049904ae09584d713fa38fc12b815a825738fc09585cb094d04ae71f863d0c7e129c2e381f5030a080a041c08b010502a6054812a800702a4001400b8152002a046c0a9011900fe054803e80eb02a403a40c18152030207cc0a901f103d605480f4826302a40c7401d81520072097c0a9054d04b6054820a80b302a402c402f815200ba093c0a90449042e054891a820702a478440ff815238d2074c0a90329039e054819081ab02a449040d38152244a066c0a91281031e054893a817b02a447740bb8152282a03bc0a900ed02ce0548a04816302a44a140a7815229ba041c0bb049900ce00383a106c6011c01984f100f20d641b28b5f16fe2c0c0ef812d010500ce1b18032813b01a450f40858b1a001a03cc05f1cd501ce00380810056121401382b301662d3403c8bdd17e201cc1b28029028d01ce01582b300e6001a03cc1f1039201e2040c251010a0734235814b01020432042c0dd010a022671f800c810b179401e81ea8103113c0ad80a900ae02040068007010a05ec0fb830d067d021605482e701fd0206054826b08d602f4242901502d23ae2006c0a901ba003202bc141011229b404080a901ba015a040ca6d0c9202ac0408583010a074c0538303013a05aa053c41f04c102160038239048a287c11b408197162dec159829b05622d345bb8b5f1c9a3ae4171901480f301e4085807397d60e9c5a6406b8a2e37ac0d68f310426344a015c1cd0056346c003806b00e501fe05480c680570d8c0e68d33052a0d9450f8b2b00d200ac19580070a8a163466683591a3d01f61248069808a029c03e8247016a01a41ee81151c7e05240548085077600ba03ec0450292001c023857880f702a40fb85bd032901ae022838d02923492013c1cf03b20bb4013404f8c92419c027406984ca07942d74067885e02d2027c287009d01767aa80d480930d8c02e81f9009205d421185090652001405a853f0172069202ec05d03f20d8c0ba842304a20374086405d86c60172026c39918b900b6016836500b900b60fc802c809706e4093806700630a5c013402d805a0ac40188b7a805b00b4018c3a1000d00b6054800703722e2c00280eb170e07fc2c680c08033001c1d3801900622e0a003c00716520d940344007800e0134034804700d2318c016804b1a620d640698d1d05120f0c1384069895207e4003404b800e01a4025805d83f212a2025c0070096141c25d8e9906b6106c696839f00ba2e24804807b049101a6003804d82ca143c0fc8e9917120e7c696400782de033400381e11a4d001e0b98b29009a033403c8d3106b234741938fe91966014c0d581351a6a13cc5f9802b01d201a434580070d321cb437e8fa280d3013406681351a6a16840b98b2917e601ac098812f00f234c41ac8d1d1fd232cc02984f3143e00ac55b807d01ce1a6439680691f2e02c403f80811712091c66b40b18162145c02981ab02fa1b241e584b3062a081c12d40e78b4213cc3468709031a1b940ae855306e20eac22e83811a4501ae0b98b29009a033403c8d3106b234741938fe91966014c0d581351a6a13cc5f9802b1f1a1a643468deb0e121b941a48f3107560aec073806b00fa040c69385a1080a05740c6834107c2348a081c17316520d6468e804d019a01e46988fe919662fcc0158f8d0d3237ac79882bb026a34d4709862081cf03a40738d271c2633e2066cc63009a2fcc15a80cd020634d2026c17719fe059402683631a6101360268bf302e62ca4099802b06b234747c6869f0e6a069c0a28d3482ef2fcc67f82a918c505ce1b2816f97e6059463182af1a19059668c84a9008a05241ae4163891e0bd40a089528293022c05340d586420c6c32d80d48087010c59980470291010e59b81630086043c1c68b3482c70ccc23e4043866611f40218045071a2cd4045825880870b6458d82af023d) (q (ReplayFast.packedGroup 6 0x9b4032845a804b02d4001807d05ca0b7417382c500d2174400ac02b00e6026406b4003806201a402f8015028200b401c8025016a021c0f282dd004e000c0308e408007189431e800301f5009e33e858309620252012c0190051006e33e858320ce12c4013401580be00c4034801908a611442278039016a06fc01e8087005a00fc1b588cf060200541a680030036009201ec03100d2114401e8e4700f100f6018805f00d201cc130403980be00c403480b503ca022407b802c8063006422780b503f60b9c16e845304a2030c0db819b005a134c01c80df006238e434285cb0b8e060c13a4039850a00f4029403181be022c06d828b00e2391c01885f500fa01dc2c780390532015203bc077020202a204ac0950299026643585bd0502170409b40978146107c46a400984a60022026c253009900f612981c08023004401e409384a604c2048c1530079003600680f2811b031401e401b84a6006a045c00d09790226791803c810f094c08a408584a63e02040cdf7007901fe0068c6080df0034627405d801a2f2202ac00d18dd014e104803c8097094c10d4043801a325a01cc00d190900d611a811e8067174c0a085d4806300340cc8bd8801b00040dc800d006603b2006c0330372003401880050002037a018c0330372036c02a80eb0061003601a8e3f006606e401c80eb0096030c00640398372030c02e403580fe04fc0058033003206e41458467010e00e401a805302aa010c35d86090b1e1a441fc806f060e18bc1f4407f83720944000805d806606e4145805301f2010a029c2970241010e0198d3f055e300a01cc0330032047c1578297161d00c601982b1006100ce05a804300720d8c0dc801903fe07ec5a58e3f001a00ca021c047007302d4021803900a606e400280190b7e3d9475980890372006406c40538002017404080390086094c0dc81cd00fe014a02ec0810072010c12981ed0002014e0dc82210016006401a80910352047c06b86b9056a37ac661805303a20aec02e808c8103020400081b90122073402a86270b1e0302040c00b008600640dc85bf000206e402e808a808702d401c80190372010c1fc800903f6001404280f1017e2bfc0038081048102160dc801903f6001416e805c80130fe407e82c302ce3f6404280f11fd600240e040438002010c046c00b000a022e3048096808706e400c8035001600e40fd85c509c606a435d86090d22010c1578beb183e30a44868c268087002c0dc8055071635f44868d728073002c00081b90072001404540398032023402182d9055e355c02a81b906a60414201840902ae357401c8b6306a2356203fc09300fd021e0dc8086812f06e4052408d85460232043c087055e093a043c12901ad01f6759803c80d7067c01e406780ce01aa03bc0c7019a02c42de80d5010e02f2035c06d1c7e0f4406383cf00d900f671f80a7015e02cc03b806b02be00f404b809b015a03242c18671122216d44ae839313e60b74024403d813a01ac0af8151015e10bc01e83dd12220b740568197020a105c4f9406b80fa01ac05589c302a2257404c830b174901f603589c30ad202ca035c07700fa257405783dd015a10bc488803d05ba27cc0208a08807b02bc03b842f12220f7405682db005a083c5368319063625740358a0902fe196467e811905f600f41c484c4815b029c503409b814e282203bc0a7015e038403b80bb1d9a02b450481510166026c4ae40bb815a02bc48b80d3014e24544888e4305ba02ea069c0d300da11541e98910815b38fc05680a7122102ee05782e5023a242a03bc0e100ee029c04b80bb141e282405789631c860b7407289f6817701dc053809701c202bc71f8a070016270c2f889f3005a09ec4ae82010d360c0c37082ee812f02bc22a8097141101de05d8077014e257203bc0e1017601dc1e6809b02a101de03b83cf016502ee07080e708aa02ec33580e281cf038422a80e70286026c4b040e78cda0384071c0af1c860b4c16e85bd023a05644ac819702020b847c889ee81c338fc05389f8815b0324057404982020b6c024407d80fa0eca053c3cf079a01da04ec00b1385022e00082aa80d72824187895c80bb037c70980848093000416c400384a63dea000c04900ba02b406e808b0002002c00e806b01d60b9c04e800309810276056805d1c7e04ba02ec05d015a00f4108825080d7017404e406380d602d2007c06305ae0b6c0368a6d04d22474058800f04de245a031ca6d014e033c4a2826f05aa0d3c507800f1445017602e8423084e07e40ba405d9e22390c00c805d1e2202d402481fc80bb3c4403180ad007a0172031c36f03f20064056803d06b2018c2948175119e0d6474281110c820ec407740ad83f202b206cc02903fd027600c81fe811b0aa406b408586460244071407d8842160a036c06d1c7e04f2036c3cd01cd01ae00c81fc804b00b40128250808b0f740494025837e06f4012403787f201aa016c07d049900862c9808480330d941b48019029e00840f78205015a164c12880f4804300641b0836506d2390c01780d911aa08140ba8021015a01b408a80e900c217cc11540218e1a0a8c0844019815601a401b400b813a0874005865f020e008400381f901c2006421181028017087450f800b043a3e5401084a88017002c10e802d201e08fc12a8242805b) (ReplayFast.packedGroup 4 0x75421e80668007000400c800300c6000c53680b503fe01a40df81bd001200b419083190636174403886010eda392c0bf81810cb219740d982fb059200440f180130095002600180b503fe3d545368321090a00340338009001e028401a40098012009a007c00303fe01a404b400d8006121419081ff00d23d54040800d01420684068810a801b020403e8003090a0c847aa8a6d1c860b646b88076801309bc05b82db002e003a001c003003e005405a82e7010e00240f281bf001a174433e82f4801b38fc05a82e705ca003433e86430386116a006c0b505ce0b94013804d04de00aa004c003003e005471f802d016a0b9c1728251001a01d400d8ef70ba20064023808503f60024342401b809e009a006c04d0019005600f8003016a0b9416e82e71c7e008403481bf002a3bdc0c985d106e600cc33e8e39012616a40c0805a802b006c00a402180ba01fc0108058803f000c01280291c7e011405a81e5037e00c433e8e39036201ac0bf90670122020c2d4801e806300a405a81e501120b9471f803e80570a540d18017019d00a605a802900060b9417382510ba238fc01d845a805302d412882dd00fa037c0cd8284804f00dc03a402580fa000c05a82e505ba0b9c162801903ca06fc0de808d004a38fc71c801b02fe06040c180330592))) (q (q (ReplayFast.packedGroup 3 0x1a00ec00b003900be004802d80920082015c3cd0039000e00180568053000c06e40278006032a00ec00300390096001812c8043000c0e9401f800614c200dc00301fd00660018178802f000c0b840158006279a009c00312110046001816c801f000c4cc400d80062722004c00313c90016482800380060da4001800500020024050803500cd0026004800314da390c15e83630a5a0b6400680691eaa019c0808b2302ea027c05b808f08ee11147ea85d900a10036155800980061854001800903e202d2004c0010006001471f80df04f20d7c05a80030a7e00142a380b903da14b401780e900f60eac093806f0086) (ReplayFast.packedGroup 2 0x4c16e83dd0002001400a8009001a065c33881170bb600844a88101004a0bcc2da8002802700741ee83d3001600bc00240018016000416e82e700ce00ac006800900820082000c00b0002006c04080310642007c010800b137e008c00940318016001400682d505b20404010401b803a0f4c317826f0036)) (q (ReplayFast.packedGroup 1 0x3b0c33e8567002d000e00580010032002c000806d0006004401382dd0059000e005800107ba0062000c01d07a6002c007842f016a00741e9801d0016) (ReplayFast.packedGroup 0 0xe3f0002002c00c801d001600040018029000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21749 : (runProg 6 (evenMask 217) (s21749,get4 s21749 0) p21749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h40 h78 h88 h94 h96 h100 h102 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s21749 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4468,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,Z5490,Z1023,Z1023⟩,⟨Z2144,Z7104,Z2144,Z2144⟩,Z3101⟩,⟨⟨(R u1 Z211 1),(R Z4776 u20 20),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1277,Z6027,Z1277,Z1277⟩,⟨Z2355,(R Z7244 u94 94),Z2355,Z2355⟩,(R u127 Z3296 127)⟩,⟨⟨(R u26 Z471 26),Z4944,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1505 26),Z6714,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2550 49),(R Z7511 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3690⟩,⟨⟨(R u79 Z743 79),(R Z5186 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,(R Z6951 u88 88),Z1923,Z1923⟩,⟨(R u127 Z2847 127),(R Z7701 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4658,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1078,Z5650,Z1078,Z1078⟩,⟨(R u108 Z2174 108),Z7129,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3152 127)⟩,⟨⟨Z276,Z4798,Z276,Z276⟩,⟨(R u26 Z1298 26),Z6167,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2380,Z7287,Z2380,Z2380⟩,Z3432⟩,⟨⟨(R u79 Z550 79),Z4999,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z6791 u118 118),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2632 113),(R Z7542 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3762⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5215 u20 20),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z6984 u94 94),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u49 Z2920 49),Z7745,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4124 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4714,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1094,Z5835,Z1094,Z1094⟩,⟨Z2241,Z7167,Z2241,Z2241⟩,(R Z3224 u118 118)⟩,⟨⟨(R u79 Z340 79),Z4880,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,(R Z6503 u94 94),Z1366,Z1366⟩,⟨Z2454,(R (R Z7351 u94 94) u118 118),Z2454,Z2454⟩,Z3496⟩,⟨⟨(R u108 Z595 108),Z5054,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1783,Z6860,Z1783,Z1783⟩,⟨Z2684,(R Z7587 u94 94),Z2684,Z2684⟩,Z3861⟩,⟨⟨Z906,Z5321,Z906,Z906⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z7032 u118 118),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u26 Z2981 26),Z7812,(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R Z4192 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4749,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,Z5858,Z1171,Z1171⟩,⟨Z2317,(R Z7212 u88 88),Z2317,Z2317⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4902,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u96 Z1427 96),Z6607,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2531 113),(R Z7435 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3593⟩,⟨⟨(R u79 Z660 79),(R Z5100 u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6906 u94 94),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2745 113),(R Z7640 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z3980 u78 78)⟩,⟨⟨Z967,Z5409,Z967,Z967⟩,⟨Z2108,Z7064,Z2108,Z2108⟩,(R u127 Z3050 127),Z4301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4504,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1051,Z5505,Z1051,Z1051⟩,⟨Z2154,Z7108,Z2154,Z2154⟩,(R u108 Z3109 108)⟩,⟨⟨(R u65 Z226 65),(R Z4782 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1285 u90 90),Z6063,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2359 38),Z7251,(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4950,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1510,(R Z6729 u118 118),Z1510,Z1510⟩,⟨(R u113 Z2571 113),(R (R Z7518 u88 88) u94 94),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3697⟩,⟨⟨(R u79 Z748 79),(R Z5190 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R (R Z6957 u88 88) u118 118),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2855,(R Z7709 u94 94),Z2855,Z2855⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,Z5704,Z1082,Z1082⟩,⟨(R u108 Z2178 108),(R Z7135 u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z296 u102 102),Z4810,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u26 Z1302 26),Z6223,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z7292 u118 118),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,Z3451⟩,⟨⟨(R u79 Z557 79),Z5038,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6804 u88 88) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7556 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5288 u20 20),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1944 38),Z6993,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2946 113),Z7758,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4724,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z5840,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z7171,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R (R Z3228 u94 94) u118 118)⟩,⟨⟨(R u79 Z346 79),Z4885,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1388 u95 95),Z6535,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2504 u104 104),(R Z7393 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3542⟩,⟨⟨Z605,(R (R Z5058 u20 20) u78 78),Z605,Z605⟩,⟨(R Z1789 u36 36),(R Z6883 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2690 100),Z7601,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3873⟩,⟨⟨(R Z914 u90 90),Z5348,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u40 Z2039 40),(R Z7039 u88 88),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3002,(R Z7838 u118 118),Z3002,Z3002⟩,(R Z4224 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4755 u78 78),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5869,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2330,(R Z7216 u94 94),Z2330,Z2330⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u1 Z415 1),(R Z4906 u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1439 96),Z6627,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u113 Z2537 113),(R (R Z7442 u94 94) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3632⟩,⟨⟨Z694,(R Z5135 u78 78),Z694,Z694⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6916,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u38 Z2769 38),(R Z7650 u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3988⟩,⟨⟨Z1000,Z5415,Z1000,Z1000⟩,⟨Z2115,(R (R Z7084 u88 88) u94 94),Z2115,Z2115⟩,(R u127 Z3061 127),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4624,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1058,Z5628,Z1058,Z1058⟩,⟨(R u108 Z2164 108),(R Z7116 u118 118),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u65 Z237 65),Z4787,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1290 26),(R Z6095 u118 118),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u38 Z2363 38),Z7256,(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3320⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4962,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1520,(R Z6737 u94 94),Z1520,Z1520⟩,⟨(R Z2593 u118 118),(R Z7523 u88 88),(R Z2593 u118 118),(R Z2593 u118 118)⟩,Z3716⟩,⟨⟨(R u15 Z759 15),(R Z5196 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1932 38),Z6970,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u40 Z2875 40),(R Z7722 u94 94),(R u40 Z2875 40),(R u40 Z2875 40)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4692,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1086,Z5823,Z1086,Z1086⟩,⟨Z2187,Z7144,Z2187,Z2187⟩,Z3194⟩,⟨⟨(R u15 Z302 15),Z4831,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1306 26),(R Z6363 u88 88),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7310 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3458⟩,⟨⟨Z576,Z5042,Z576,Z576⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6817,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2669 u20 20),(R (R Z7564 u88 88) u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3795⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5307 u20 20),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2016,(R Z6999 u118 118),Z2016,Z2016⟩,⟨(R u113 Z2958 113),(R Z7766 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4174 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4733 u78 78),Z88,Z88⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z5849,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z7188 u88 88),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,(R u63 Z3237 63)⟩,⟨⟨Z365,Z4889,Z365,Z365⟩,⟨(R Z1393 u95 95),Z6559,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2518 49),(R (R Z7400 u88 88) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3563⟩,⟨⟨Z612,(R Z5080 u78 78),Z612,Z612⟩,⟨(R u100 Z1799 100),(R Z6890 u94 94),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2695,Z7629,Z2695,Z2695⟩,Z3879⟩,⟨⟨(R Z938 u20 20),Z5360,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z7043,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R Z3014 u90 90),(R Z7851 u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R Z4240 u20 20)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4762 u78 78),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1198,Z5959,Z1198,Z1198⟩,⟨Z2344,Z7226,Z2344,Z2344⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z440 65),(R Z4919 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1469,Z6671,Z1469,Z1469⟩,⟨(R u49 Z2542 49),(R Z7489 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3641⟩,⟨⟨(R u15 Z726 15),(R Z5174 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1885,Z6934,Z1885,Z1885⟩,⟨(R u63 Z2814 63),(R Z7685 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4024⟩,⟨⟨Z1011,Z5437,Z1011,Z1011⟩,⟨Z2130,(R Z7092 u88 88),Z2130,Z2130⟩,Z3071,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4640,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1074,Z5642,Z1074,Z1074⟩,⟨Z2169,(R Z7125 u94 94),Z2169,Z2169⟩,(R u63 Z3127 63)⟩,⟨⟨Z261,Z4794,Z261,Z261⟩,⟨(R u26 Z1294 26),Z6139,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2367,Z7269,Z2367,Z2367⟩,Z3351⟩,⟨⟨(R u15 Z519 15),Z4987,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),Z6751,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2610 49),(R (R Z7529 u88 88) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3756⟩,⟨⟨(R u15 Z765 15),(R Z5204 u20 20),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z6979,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z7731 u94 94),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,Z4110⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4704,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1090,Z5828,Z1090,Z1090⟩,⟨(R u108 Z2219 108),(R Z7150 u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3201⟩,⟨⟨(R u79 Z328 79),Z4836,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1314 26),(R (R Z6395 u88 88) u118 118),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7343 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3488⟩,⟨⟨(R Z589 u44 44),Z5050,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1736 u36 36),(R Z6829 u94 94),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),Z7577,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3854⟩,⟨⟨Z864,(R Z5312 u20 20),Z864,Z864⟩,⟨(R Z2025 u104 104),Z7013,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u26 Z2972 26),Z7793,(R u26 Z2972 26),(R u26 Z2972 26)⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4743,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1135,Z5854,Z1135,Z1135⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z7203 u88 88),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u127 Z3248 127)⟩,⟨⟨Z380,Z4898,Z380,Z380⟩,⟨Z1404,Z6587,Z1404,Z1404⟩,⟨(R u113 Z2527 113),(R Z7412 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3575⟩,⟨⟨(R u15 Z634 15),(R Z5089 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z6899 u118 118),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2738 113),(R Z7634 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3883⟩,⟨⟨Z949,Z5395,Z949,Z949⟩,⟨Z2084,(R Z7051 u118 118),Z2084,Z2084⟩,(R u63 Z3024 63),Z4254⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4766 u78 78),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1235,Z5991,Z1235,Z1235⟩,⟨(R u38 Z2350 38),Z7237,(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z449 65),(R Z4934 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z6703 u118 118),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2546 49),(R (R Z7499 u88 88) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3647⟩,⟨⟨(R u15 Z734 15),(R Z5178 u78 78),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1918 u102 102),(R Z6947 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2837 127),(R Z7693 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4040⟩,⟨⟨(R Z1018 u88 88),Z5450,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2136,(R Z7096 u94 94),Z2136,Z2136⟩,(R Z3095 u44 44),Z4448⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4484,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1025,Z5491,Z1025,Z1025⟩,⟨Z2145,(R Z7105 u118 118),Z2145,Z2145⟩,(R u108 Z3105 108)⟩,⟨⟨(R u1 Z213 1),(R Z4777 u20 20),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1280,Z6031,Z1280,Z1280⟩,⟨(R u38 Z2356 38),(R Z7245 u94 94),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨Z472,Z4945,Z472,Z472⟩,⟨(R u26 Z1506 26),(R Z6717 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2551 49),(R (R Z7512 u88 88) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3691⟩,⟨⟨(R u79 Z744 79),(R Z5187 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z6953 u88 88),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u127 Z2849 127),(R Z7702 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4056 u20 20)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4660,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z5652,Z1079,Z1079⟩,⟨(R u108 Z2175 108),Z7131,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 Z3153 127)⟩,⟨⟨Z285,Z4800,Z285,Z285⟩,⟨(R u26 Z1299 26),(R Z6179 u88 88),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2386,(R Z7288 u118 118),Z2386,Z2386⟩,Z3433⟩,⟨⟨(R u79 Z551 79),Z5030,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1659,(R Z6794 u88 88),Z1659,Z1659⟩,⟨(R u113 Z2633 113),(R (R Z7544 u88 88) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3763⟩,⟨⟨(R u79 Z793 79),(R Z5218 u20 20),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1941 38),(R Z6989 u94 94),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2932 49),(R Z7746 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,Z5836,Z1095,Z1095⟩,⟨(R u108 Z2269 108),(R Z7168 u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R (R Z3225 u94 94) u118 118)⟩,⟨⟨(R u79 Z341 79),Z4881,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,(R Z6511 u94 94),Z1369,Z1369⟩,⟨(R Z2477 u44 44),(R Z7352 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3498⟩,⟨⟨(R u108 Z600 108),Z5055,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1786 u36 36),(R Z6879 u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2685 100),Z7593,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3863⟩,⟨⟨(R Z911 u90 90),Z5323,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z7034 u118 118),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u26 Z2984 26),Z7814,(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R Z4194 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4751 u20 20) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5859,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2319,(R (R Z7213 u88 88) u118 118),Z2319,Z2319⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4903,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1428,Z6615,Z1428,Z1428⟩,⟨(R u113 Z2532 113),(R Z7436 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3595⟩,⟨⟨Z679,(R Z5101 u78 78),Z679,Z679⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6907,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2750 u118 118),(R (R Z7641 u94 94) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,(R Z3982 u20 20)⟩,⟨⟨Z969,Z5412,Z969,Z969⟩,⟨Z2109,(R Z7071 u94 94),Z2109,Z2109⟩,(R u127 Z3051 127),Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4508,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1052,Z5506,Z1052,Z1052⟩,⟨Z2155,Z7112,Z2155,Z2155⟩,(R u108 Z3111 108)⟩,⟨⟨(R u65 Z227 65),(R Z4783 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1286 u90 90),Z6071,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2360,Z7253,Z2360,Z2360⟩,Z3317⟩,⟨⟨(R Z507 u78 78),Z4953,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u26 Z1517 26),Z6731,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2575 113),(R (R Z7519 u88 88) u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3699⟩,⟨⟨(R u79 Z751 79),(R Z5191 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1929 38),(R Z6958 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2859,(R (R Z7710 u94 94) u118 118),Z2859,Z2859⟩,Z4076⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4678,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1083,Z5817,Z1083,Z1083⟩,⟨Z2179,Z7136,Z2179,Z2179⟩,(R u127 Z3164 127)⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4811,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u26 Z1303 26),(R Z6227 u118 118),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z7296 u94 94),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,Z3452⟩,⟨⟨Z562,Z5039,Z562,Z562⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6805 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,(R Z7561 u88 88),Z2645,Z2645⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5289 u20 20),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z6995,Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z7763,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4726,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5843,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z7172 u118 118),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R (R Z3229 u94 94) u118 118)⟩,⟨⟨Z353,Z4886,Z353,Z353⟩,⟨(R Z1389 u95 95),Z6539,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2509 49),Z7394,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3545⟩,⟨⟨(R u108 Z607 108),(R (R Z5061 u20 20) u78 78),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u100 Z1796 100),Z6884,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2691,Z7604,Z2691,Z2691⟩,Z3874⟩,⟨⟨(R Z915 u90 90),Z5349,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u40 Z2040 40),Z7040,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3008,Z7839,Z3008,Z3008⟩,(R Z4228 u20 20)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4756 u78 78),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1185,Z5870,Z1185,Z1185⟩,⟨Z2338,Z7217,Z2338,Z2338⟩,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z426 1),(R Z4916 u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1444 u90 90),Z6659,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2538 113),(R Z7451 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3633⟩,⟨⟨Z695,(R Z5166 u78 78),Z695,Z695⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6921 u94 94),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u38 Z2773 38),Z7651,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3998⟩,⟨⟨Z1004,Z5416,Z1004,Z1004⟩,⟨Z2116,(R Z7085 u88 88),Z2116,Z2116⟩,(R u127 Z3062 127),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4628,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1070,Z5629,Z1070,Z1070⟩,⟨(R u108 Z2165 108),Z7117,(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3115⟩,⟨⟨(R u65 Z238 65),Z4791,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1291 26),Z6099,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2364,Z7261,Z2364,Z2364⟩,Z3324⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4963,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6738,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R Z7525 u88 88),Z2594,Z2594⟩,Z3719⟩,⟨⟨(R u15 Z760 15),(R Z5200 u20 20),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1933 38),(R Z6971 u94 94),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u40 Z2878 40),(R Z7727 u94 94),(R u40 Z2878 40),(R u40 Z2878 40)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4694,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1087,Z5824,Z1087,Z1087⟩,⟨(R Z2212 u44 44),Z7146,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3195⟩,⟨⟨(R u15 Z308 15),Z4832,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1307 26),(R Z6387 u88 88),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7318 u88 88) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3460⟩,⟨⟨Z579,Z5043,Z579,Z579⟩,⟨Z1712,Z6819,Z1712,Z1712⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7565 u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5308 u20 20),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2019,Z7000,Z2019,Z2019⟩,⟨Z2961,Z7767,Z2961,Z2961⟩,(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,Z5851,Z1129,Z1129⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z7191 u94 94),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u40 Z366 40),Z4890,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1394,(R Z6563 u118 118),Z1394,Z1394⟩,⟨(R u49 Z2524 49),(R Z7401 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3564⟩,⟨⟨Z618,(R Z5081 u78 78),Z618,Z618⟩,⟨(R u100 Z1800 100),Z6891,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2700,Z7631,Z2700,Z2700⟩,Z3880⟩,⟨⟨(R Z940 u20 20),Z5390,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z2050 40),Z7047,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z3015 u90 90),(R Z7852 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R Z4242 u20 20)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4763 u78 78),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5963,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2345,(R Z7227 u94 94),Z2345,Z2345⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z441 65),(R Z4920 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,Z6691,Z1470,Z1470⟩,⟨(R u49 Z2543 49),(R (R Z7490 u88 88) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3642⟩,⟨⟨(R u15 Z727 15),(R Z5175 u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1886,(R Z6935 u94 94),Z1886,Z1886⟩,⟨(R u63 Z2815 63),(R Z7688 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4028⟩,⟨⟨Z1012,Z5439,Z1012,Z1012⟩,⟨Z2131,(R (R Z7093 u88 88) u118 118),Z2131,Z2131⟩,Z3086,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1075,Z5643,Z1075,Z1075⟩,⟨Z2171,(R (R Z7126 u94 94) u118 118),Z2171,Z2171⟩,(R u63 Z3128 63)⟩,⟨⟨(R u38 Z262 38),Z4795,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u26 Z1295 26),Z6155,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u38 Z2368 38),(R Z7270 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3352⟩,⟨⟨(R u15 Z531 15),Z4988,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),Z6752,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2621 113),(R Z7530 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3758⟩,⟨⟨(R u15 Z767 15),(R Z5205 u20 20),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z6980 u118 118),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R Z7732 u94 94) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4708,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1091,Z5832,Z1091,Z1091⟩,⟨(R u108 Z2223 108),Z7151,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3203⟩,⟨⟨(R u79 Z331 79),Z4845,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,(R Z6399 u88 88),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7345 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3489⟩,⟨⟨(R Z590 u44 44),Z5051,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u100 Z1752 100),(R Z6835 u94 94),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2678,(R Z7578 u94 94),Z2678,Z2678⟩,Z3858⟩,⟨⟨(R Z887 u20 20),Z5314,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2027 u104 104),(R Z7014 u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2977,(R Z7794 u118 118),Z2977,Z2977⟩,(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4744,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1153,Z5855,Z1153,Z1153⟩,⟨(R u108 Z2291 108),(R (R Z7204 u88 88) u94 94),(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R u127 Z3249 127)⟩,⟨⟨Z390,Z4899,Z390,Z390⟩,⟨(R u26 Z1410 26),Z6591,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2528 113),Z7422,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3578⟩,⟨⟨(R u79 Z656 79),(R Z5094 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1847 100),Z6900,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2739 113),(R Z7635 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3959⟩,⟨⟨Z950,Z5399,Z950,Z950⟩,⟨Z2096,Z7052,Z2096,Z2096⟩,(R u63 Z3025 63),Z4262⟩⟩,⟨⟨⟨Z188,(R Z4767 u78 78),Z188,Z188⟩,⟨(R u26 Z1236 26),Z5995,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2351,(R Z7238 u94 94),Z2351,Z2351⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z450 65),(R Z4936 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1496 u94 94) u95 95),Z6707,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2547 49),(R Z7500 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3649⟩,⟨⟨(R u15 Z737 15),(R Z5179 u78 78),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1919 u102 102),(R (R Z6948 u88 88) u94 94),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2840 127),(R Z7694 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4044⟩,⟨⟨(R Z1019 u88 88),Z5481,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2141,Z7097,Z2141,Z2141⟩,(R Z3096 u44 44),Z4454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4498,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1038,Z5503,Z1038,Z1038⟩,⟨Z2146,Z7106,Z2146,Z2146⟩,Z3106⟩,⟨⟨(R u65 Z221 65),(R Z4780 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1282 u90 90),Z6035,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2357 38),(R (R Z7246 u94 94) u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u26 Z475 26),Z4948,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1507 26),Z6719,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2569 113),(R (R Z7513 u88 88) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3694⟩,⟨⟨(R u79 Z746 79),(R Z5188 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z6955 u88 88),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u127 Z2850 127),(R (R Z7703 u94 94) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4664,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1080,Z5694,Z1080,Z1080⟩,⟨(R u108 Z2176 108),Z7133,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z294 u78 78),Z4806,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1300 26),Z6195,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2395 u102 102),(R Z7290 u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3434⟩,⟨⟨(R u79 Z555 79),Z5032,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6795 u88 88) u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R Z7545 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3764⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5219 u20 20),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u38 Z1942 38),(R (R Z6990 u94 94) u118 118),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2940 113),Z7747,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4720,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1096,Z5838,Z1096,Z1096⟩,⟨(R u108 (R u100 Z2270 100) 108),Z7169,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u79 Z343 79),Z4882,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,(R Z6519 u94 94),Z1371,Z1371⟩,⟨(R u108 Z2492 108),(R Z7368 u118 118),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3501⟩,⟨⟨Z603,Z5056,Z603,Z603⟩,⟨(R Z1787 u36 36),Z6880,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2686,(R Z7595 u118 118),Z2686,Z2686⟩,Z3866⟩,⟨⟨(R Z912 u90 90),Z5325,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z7035,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z2992,Z7816,Z2992,Z2992⟩,(R Z4196 u20 20)⟩⟩,⟨⟨⟨Z139,(R Z4752 u78 78),Z139,Z139⟩,⟨(R (R Z1177 u88 88) u95 95),Z5864,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2326,(R Z7214 u88 88),Z2326,Z2326⟩,(R u127 Z3257 127)⟩,⟨⟨Z406,(R (R Z4904 u20 20) u78 78),Z406,Z406⟩,⟨(R u96 Z1437 96),Z6619,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u113 Z2534 113),(R Z7440 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3613⟩,⟨⟨Z692,(R Z5124 u78 78),Z692,Z692⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6914,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u38 Z2761 38),(R Z7642 u94 94),(R u38 Z2761 38),(R u38 Z2761 38)⟩,(R Z3984 u20 20)⟩,⟨⟨Z998,Z5413,Z998,Z998⟩,⟨Z2110,(R Z7082 u88 88),Z2110,Z2110⟩,(R u127 Z3056 127),Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1053,Z5507,Z1053,Z1053⟩,⟨Z2156,Z7114,Z2156,Z2156⟩,Z3112⟩,⟨⟨(R u65 Z232 65),Z4784,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1287,Z6087,Z1287,Z1287⟩,⟨Z2361,Z7254,Z2361,Z2361⟩,Z3318⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4958,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1518 26),(R Z6734 u88 88),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2576 113),(R (R (R Z7520 u88 88) u94 94) u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3703⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5193 u20 20),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u38 Z1930 38),Z6968,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u40 Z2871 40),(R Z7711 u94 94),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4680,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1084,Z5819,Z1084,Z1084⟩,⟨Z2180,Z7139,Z2180,Z2180⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4812,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u26 Z1304 26),Z6231,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z7305 u118 118),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,Z3454⟩,⟨⟨Z565,Z5040,Z565,Z565⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6814,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R (R Z7562 u88 88) u118 118),Z2647,Z2647⟩,Z3793⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5292 u20 20),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1978 40),Z6997,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2953 113),(R Z7764 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4728,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5847,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z7177 u94 94),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u63 Z3233 63)⟩,⟨⟨Z356,Z4887,Z356,Z356⟩,⟨(R Z1390 u95 95),Z6547,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2511 49),(R Z7395 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3547⟩,⟨⟨(R u108 Z609 108),(R (R Z5066 u20 20) u78 78),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u100 Z1797 100),(R Z6887 u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2692 100),Z7611,(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3875⟩,⟨⟨Z917,Z5350,Z917,Z917⟩,⟨(R u40 (R u38 Z2044 38) 40),Z7041,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z3012,(R Z7849 u118 118),Z3012,Z3012⟩,(R Z4232 u20 20)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4760 u78 78),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1186,Z5871,Z1186,Z1186⟩,⟨Z2342,Z7224,Z2342,Z2342⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z434 65),(R Z4917 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,Z6663,Z1447,Z1447⟩,⟨(R u113 Z2540 113),Z7485,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3635⟩,⟨⟨Z696,(R Z5168 u78 78),Z696,Z696⟩,⟨Z1871,(R Z6930 u118 118),Z1871,Z1871⟩,⟨Z2775,Z7677,Z2775,Z2775⟩,Z4000⟩,⟨⟨Z1005,Z5417,Z1005,Z1005⟩,⟨Z2121,(R Z7089 u88 88),Z2121,Z2121⟩,(R u127 Z3063 127),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4634,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1071,Z5634,Z1071,Z1071⟩,⟨Z2167,(R Z7118 u94 94),Z2167,Z2167⟩,(R u108 Z3117 108)⟩,⟨⟨(R u65 Z239 65),Z4792,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1292 26),Z6123,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u38 Z2365 38),(R Z7263 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3325⟩,⟨⟨Z512,Z4964,Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6746 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R Z7527 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3733⟩,⟨⟨(R u15 Z762 15),(R Z5201 u20 20),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1934 38),Z6972,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7728 u94 94) u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z4106⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4696,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,Z5826,Z1088,Z1088⟩,⟨(R u108 Z2217 108),Z7148,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3196⟩,⟨⟨(R u15 Z309 15),Z4834,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1308 26),(R Z6391 u88 88),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7321 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3463⟩,⟨⟨Z586,Z5045,Z586,Z586⟩,⟨(R u38 Z1729 38),Z6821,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z7566 u88 88) u118 118),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3800⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5310 u20 20),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2022,Z7010,Z2022,Z2022⟩,⟨Z2965,(R Z7768 u118 118),Z2965,Z2965⟩,(R Z4178 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4736,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1130,Z5852,Z1130,Z1130⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z7200 u118 118),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u40 Z369 40),Z4894,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u26 Z1397 26),Z6567,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2525 113),(R Z7403 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3566⟩,⟨⟨(R u15 Z621 15),(R Z5084 u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,Z6893,Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R Z7632 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3881⟩,⟨⟨(R Z941 u20 20),Z5393,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 (R Z2055 u36 36) 40),Z7049,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,(R Z3016 u90 90),(R Z4244 u20 20)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4764 u78 78),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1205 u20 20),(R Z5975 u88 88),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2347,Z7234,Z2347,Z2347⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z446 65),(R Z4921 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,(R Z6695 u118 118),Z1471,Z1471⟩,⟨(R u49 Z2544 49),(R Z7491 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3644⟩,⟨⟨(R u15 Z730 15),(R Z5176 u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1911,(R Z6944 u118 118),Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R Z7689 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4034⟩,⟨⟨Z1016,Z5441,Z1016,Z1016⟩,⟨Z2133,(R Z7094 u88 88),Z2133,Z2133⟩,Z3093,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4648,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z5647,Z1076,Z1076⟩,⟨Z2172,(R Z7127 u94 94),Z2172,Z2172⟩,(R u63 Z3140 63)⟩,⟨⟨(R u38 Z263 38),Z4796,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u26 Z1296 26),Z6159,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2375,Z7271,Z2375,Z2375⟩,Z3357⟩,⟨⟨(R u79 Z543 79),Z4990,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z6754,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2622 113),(R (R Z7537 u88 88) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3759⟩,⟨⟨(R u79 Z789 79),(R Z5206 u20 20),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z6982 u94 94),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7740,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4710,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1092,Z5833,Z1092,Z1092⟩,⟨(R u108 Z2224 108),Z7159,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3209⟩,⟨⟨(R u79 Z334 79),Z4876,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1362,Z6411,Z1362,Z1362⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7349 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3491⟩,⟨⟨(R Z591 u44 44),Z5052,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u100 Z1753 100),(R Z6836 u94 94),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2679 100),(R Z7585 u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3859⟩,⟨⟨Z902,Z5315,Z902,Z902⟩,⟨(R Z2028 u104 104),Z7015,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u26 Z2978 26),Z7804,(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4747,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z5856,Z1167,Z1167⟩,⟨Z2295,(R Z7205 u88 88),Z2295,Z2295⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z400 u88 88),Z4900,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u96 Z1425 96),(R Z6595 u118 118),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2529 113),(R Z7423 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3589⟩,⟨⟨(R u79 Z657 79),(R Z5098 u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1848 100),Z6902,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2743 113),(R Z7637 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3976⟩,⟨⟨Z951,Z5400,Z951,Z951⟩,⟨Z2104,(R Z7054 u88 88),Z2104,Z2104⟩,(R u63 Z3037 63),Z4266⟩⟩,⟨⟨⟨Z194,(R Z4768 u20 20),Z194,Z194⟩,⟨Z1273,Z6019,Z1273,Z1273⟩,⟨Z2352,(R Z7239 u94 94),Z2352,Z2352⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u65 Z452 65),Z4937,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z6711 u118 118),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2548 49),(R (R Z7501 u88 88) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3651⟩,⟨⟨(R u15 Z741 15),(R Z5181 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1920 u102 102),(R Z6949 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2841 127),(R (R Z7695 u94 94) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z4046⟩,⟨⟨(R Z1021 u88 88),Z5484,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2142,Z7098,Z2142,Z2142⟩,(R Z3097 u44 44),Z4456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4500,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1039,Z5504,Z1039,Z1039⟩,⟨Z2153,(R Z7107 u94 94),Z2153,Z2153⟩,Z3108⟩,⟨⟨(R u65 Z225 65),(R Z4781 u20 20),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1283 u90 90),(R Z6059 u94 94),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2358,(R Z7247 u94 94),Z2358,Z2358⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u26 Z478 26),Z4949,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1508,(R Z6720 u94 94),Z1508,Z1508⟩,⟨(R u113 Z2570 113),(R (R Z7514 u88 88) u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3696⟩,⟨⟨(R u79 Z747 79),(R Z5189 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z6956 u88 88),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u127 Z2852 127),(R Z7708 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4064⟩⟩,⟨⟨⟨Z35,Z4668,Z35,Z35⟩,⟨Z1081,Z5702,Z1081,Z1081⟩,⟨(R u108 Z2177 108),Z7134,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4809,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u26 Z1301 26),Z6199,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R (R Z2396 u78 78) u102 102),Z7291,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,Z3437⟩,⟨⟨(R u79 Z556 79),Z5033,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6796 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z7555 u88 88) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3765⟩,⟨⟨Z811,(R Z5221 u20 20),Z811,Z811⟩,⟨(R u38 Z1943 38),(R Z6991 u94 94),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2943 113),Z7755,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,Z5839,Z1108,Z1108⟩,⟨(R u108 Z2271 108),(R Z7170 u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R (R Z3227 u94 94) u118 118)⟩,⟨⟨(R u79 Z344 79),Z4883,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1376,(R (R Z6527 u94 94) u118 118),Z1376,Z1376⟩,⟨(R u108 Z2493 108),Z7373,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3505⟩,⟨⟨(R u108 Z604 108),(R (R Z5057 u20 20) u78 78),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1788 u36 36),(R Z6881 u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2689 100),Z7596,(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3868⟩,⟨⟨Z913,Z5326,Z913,Z913⟩,⟨(R u40 Z2038 40),(R Z7036 u118 118),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2997,(R Z7817 u118 118),Z2997,Z2997⟩,(R Z4204 u20 20)⟩⟩,⟨⟨⟨Z141,(R Z4753 u78 78),Z141,Z141⟩,⟨(R (R Z1179 u88 88) u95 95),Z5865,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2329,Z7215,Z2329,Z2329⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z414 1),(R Z4905 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1438 96),(R Z6623 u118 118),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u113 Z2535 113),(R Z7441 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3620⟩,⟨⟨Z693,(R Z5134 u78 78),Z693,Z693⟩,⟨(R u100 Z1860 100),(R Z6915 u118 118),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u38 Z2767 38),Z7646,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3986⟩,⟨⟨Z999,Z5414,Z999,Z999⟩,⟨Z2113,(R Z7083 u88 88),Z2113,Z2113⟩,(R u127 Z3057 127),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4512,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1057,Z5508,Z1057,Z1057⟩,⟨(R u108 Z2163 108),Z7115,(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u108 Z3113 108)⟩,⟨⟨(R u65 Z233 65),Z4786,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1289 26),Z6091,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u38 Z2362 38),(R Z7255 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3319⟩,⟨⟨(R Z509 u90 90),Z4959,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1519 26),Z6735,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2577 113),(R (R Z7521 u88 88) u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3706⟩,⟨⟨Z758,(R Z5195 u20 20),Z758,Z758⟩,⟨(R u38 Z1931 38),(R Z6969 u118 118),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2872,(R Z7720 u94 94),Z2872,Z2872⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1085,Z5820,Z1085,Z1085⟩,⟨Z2182,Z7141,Z2182,Z2182⟩,Z3177⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4830,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u26 Z1305 26),Z6311,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2401,(R (R Z7309 u88 88) u94 94),Z2401,Z2401⟩,Z3456⟩,⟨⟨Z567,Z5041,Z567,Z567⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6816 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2668 u36 36),(R Z7563 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3794⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5299 u20 20),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,Z6998,Z2015,Z2015⟩,⟨(R u113 Z2956 113),Z7765,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z87,Z4732,Z87,Z87⟩,⟨(R (R Z1127 u94 94) u118 118),Z5848,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z7187,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,(R u63 Z3235 63)⟩,⟨⟨Z359,Z4888,Z359,Z359⟩,⟨(R Z1392 u95 95),Z6555,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2514 49),(R Z7399 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3551⟩,⟨⟨(R u108 Z611 108),(R (R Z5070 u20 20) u78 78),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u100 Z1798 100),Z6889,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2693 100),Z7627,(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3878⟩,⟨⟨Z935,Z5359,Z935,Z935⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z7042 u94 94),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R Z3013 u90 90),Z7850,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4236 u20 20)⟩⟩,⟨⟨⟨Z179,(R Z4761 u78 78),Z179,Z179⟩,⟨Z1192,Z5872,Z1192,Z1192⟩,⟨Z2343,(R Z7225 u118 118),Z2343,Z2343⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z437 65),(R Z4918 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1468,(R Z6667 u118 118),Z1468,Z1468⟩,⟨Z2541,(R Z7486 u118 118),Z2541,Z2541⟩,Z3637⟩,⟨⟨Z697,(R Z5169 u78 78),Z697,Z697⟩,⟨(R u38 Z1873 38),(R Z6932 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2806,(R Z7683 u118 118),Z2806,Z2806⟩,Z4002⟩,⟨⟨Z1010,Z5436,Z1010,Z1010⟩,⟨Z2122,(R Z7091 u88 88),Z2122,Z2122⟩,Z3068,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4636,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1072,Z5639,Z1072,Z1072⟩,⟨Z2168,(R Z7119 u94 94),Z2168,Z2168⟩,Z3119⟩,⟨⟨Z247,Z4793,Z247,Z247⟩,⟨(R u26 Z1293 26),Z6131,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u38 Z2366 38),Z7264,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3327⟩,⟨⟨(R u15 Z518 15),Z4965,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6747,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),(R Z7528 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3737⟩,⟨⟨(R u15 Z763 15),(R Z5202 u20 20),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z6978,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7730 u94 94) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z4108⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4700,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1089,Z5827,Z1089,Z1089⟩,⟨(R u108 Z2218 108),Z7149,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3200⟩,⟨⟨(R u15 Z320 15),Z4835,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1311 26),(R (R Z6393 u88 88) u118 118),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7331,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3465⟩,⟨⟨(R Z588 u44 44),Z5047,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u38 Z1730 38),(R Z6827 u118 118),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z7567 u94 94),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3813⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5311 u20 20),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2024 u104 104),Z7012,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2968,Z7773,Z2968,Z2968⟩,(R Z4180 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4738,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1132,Z5853,Z1132,Z1132⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z7202 u88 88),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u40 Z372 40),Z4897,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u26 Z1398 26),Z6571,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2526 113),(R (R Z7409 u88 88) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3572⟩,⟨⟨(R u15 Z622 15),(R Z5085 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1817,Z6898,Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R Z7633 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3882⟩,⟨⟨Z948,Z5394,Z948,Z948⟩,⟨Z2083,Z7050,Z2083,Z2083⟩,(R Z3017 u90 90),(R Z4252 u20 20)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4765 u78 78),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5987 u94 94),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2348,(R Z7236 u118 118),Z2348,Z2348⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z447 65),(R Z4922 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1494 u94 94) u95 95),Z6699,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2545 49),(R Z7497 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3645⟩,⟨⟨(R u15 Z731 15),(R Z5177 u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1912,(R Z6946 u88 88),Z1912,Z1912⟩,⟨(R u127 Z2834 127),(R Z7691 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4036⟩,⟨⟨(R Z1017 u88 88),Z5442,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2134,Z7095,Z2134,Z2134⟩,(R Z3094 u44 44),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4650,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,Z5649,Z1077,Z1077⟩,⟨(R u108 Z2173 108),Z7128,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u38 Z267 38),Z4797,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u26 Z1297 26),(R Z6163 u118 118),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2377,Z7282,Z2377,Z2377⟩,Z3359⟩,⟨⟨(R u79 Z544 79),Z4998,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z6760,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2624 113),(R Z7538 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3760⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5207 u20 20),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z6983 u94 94),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z7744,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4712,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1093,Z5834,Z1093,Z1093⟩,⟨Z2229,Z7162,Z2229,Z2229⟩,Z3215⟩,⟨⟨(R u79 Z335 79),Z4879,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1364,(R Z6495 u94 94),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7350 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3495⟩,⟨⟨Z594,Z5053,Z594,Z594⟩,⟨(R Z1763 u102 102),(R (R Z6837 u94 94) u118 118),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u100 Z2683 100),(R (R Z7586 u94 94) u118 118),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3860⟩,⟨⟨Z903,Z5320,Z903,Z903⟩,⟨Z2029,Z7031,Z2029,Z2029⟩,⟨Z2979,Z7807,Z2979,Z2979⟩,(R Z4190 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4748,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,Z5857,Z1168,Z1168⟩,⟨Z2305,(R Z7207 u88 88),Z2305,Z2305⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4901,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u96 Z1426 96),Z6599,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u113 Z2530 113),(R Z7434 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3591⟩,⟨⟨(R u79 Z658 79),(R Z5099 u78 78),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6903 u88 88),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2744 113),(R Z7639 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R Z3978 u78 78)⟩,⟨⟨Z966,Z5405,Z966,Z966⟩,⟨Z2105,(R Z7057 u94 94),Z2105,Z2105⟩,(R u127 Z3049 127),Z4298⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4769 u20 20),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1274,(R Z6023 u118 118),Z1274,Z1274⟩,⟨(R u38 Z2353 38),(R Z7240 u94 94),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3295 127)⟩,⟨⟨Z455,Z4939,Z455,Z455⟩,⟨(R Z1499 u95 95),Z6713,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2549 49),(R (R Z7510 u88 88) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3689⟩,⟨⟨(R u79 Z742 79),(R Z5183 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1922 u102 102),(R Z6950 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),(R Z7696 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4048⟩,⟨⟨(R Z1022 u88 88),Z5487,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2143,Z7103,Z2143,Z2143⟩,Z3099,Z4458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21749 ok21749)
