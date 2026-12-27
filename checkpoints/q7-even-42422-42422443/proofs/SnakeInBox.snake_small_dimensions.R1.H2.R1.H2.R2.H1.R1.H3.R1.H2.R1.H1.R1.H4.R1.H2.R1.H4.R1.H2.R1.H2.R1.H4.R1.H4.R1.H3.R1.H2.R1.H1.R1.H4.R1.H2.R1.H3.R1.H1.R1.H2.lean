import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s22855 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568200896536) (lf 57349) (lf 57349)) (node (lf 7046750245) (lf 936846585403932722) (lf 7046750245) (lf 7046750245)) (node (lf 120410953392339) (lf 9002956945263654748180) (lf 120410953392339) (lf 120410953392339)) (lf 1153060609606975708)) (node (node (lf 15944059559947) (lf 9150368781461153497132) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583703087) (lf 990873291009523732) (lf 7583703087) (lf 7583703087)) (node (lf 9224371956933029675210) (lf 91263492030502) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490077)) (node (node (lf 15944596496389) (lf 116560312827956) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825655861) (lf 1044942874817134660) (lf 3825655861) (lf 3825655861)) (node (lf 1908841) (lf 1098989367538040880) (lf 1908841) (lf 1908841)) (lf 3227987)) (node (node (lf 15944730714125) (lf 8043744303011894837332) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 738671705970737172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 68727597867123) (lf 6346364587667236257808))) (node (node (node (lf 1089541) (lf 116558433779736) (lf 1089541) (lf 1089541)) (node (lf 837765199746654346) (lf 1044942872669577284) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 51132995510293) (lf 7674611236765148987428) (lf 51132995510293) (lf 51132995510293)) (lf 2105583)) (node (node (lf 5301739535) (lf 8855274919476792344620) (lf 5301739535) (lf 5301739535)) (node (lf 100067639189650) (lf 91268592304166) (lf 100067639189650) (lf 100067639189650)) (node (lf 123709890978005) (lf 828755793683021866) (lf 123709890978005) (lf 123709890978005)) (lf 3244331)) (node (node (lf 7822230218758660702340) (lf 9150422830154240180278) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1116994424628740248) (lf 6567707499954620760076) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 68727060930605) (lf 990889780730888242) (lf 68727060930605) (lf 68727060930605)) (lf 3260771)) (node (node (lf 188431) (lf 120955406639196) (lf 188431) (lf 188431)) (node (lf 1908873) (lf 7231889370199221420052) (lf 1908873) (lf 1908873)) (lf 16980549813) (lf 94567664025616))) (node (node (node (lf 1105927) (lf 810742494416699420) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 945870277333106768) (lf 33538393350181) (lf 33538393350181)) (node (lf 47834326425623) (lf 8560090981101837107236) (lf 47834326425623) (lf 47834326425623)) (lf 2105597)) (node (node (lf 44533509398541) (lf 9150539918246993887276) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864341) (lf 1098971776694517802) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827035) (lf 990889780730806320) (lf 1827035) (lf 1827035)) (lf 3359035)) (node (node (lf 7896026202252887867526) (lf 119860592590926) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33538661785629) (lf 747674507178983436) (lf 33538661785629) (lf 33538661785629)) (node (lf 7449960495) (lf 1062957271447273532) (lf 7449960495) (lf 7449960495)) (lf 3539313)) (node (node (lf 2214797329) (lf 1062926485121916940) (lf 2214797329) (lf 2214797329)) (node (lf 131405666967755) (lf 1098959680723877908) (lf 131405666967755) (lf 131405666967755)) (lf 13872528070710259417144) (lf 7896017190651223769104))) (node (node (node (lf 684626317392527492) (lf 14362001436) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129753983303820) (lf 76974941143052) (lf 129753983303820) (lf 129753983303820)) (node (lf 16711950549) (lf 1098968476816998436) (lf 16711950549) (lf 16711950549)) (lf 3375377)) (node (node (lf 3422724115) (lf 8855256906177794457646) (lf 3422724115) (lf 3422724115)) (node (lf 1098977826827436180) (lf 945853787410153522) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 942187) (lf 120952453562416) (lf 942187) (lf 942187)) (lf 3162439)) (node (node (lf 101715094446217) (lf 123159932829786) (lf 101715094446217) (lf 101715094446217)) (node (lf 565315) (lf 1098955282677366796) (lf 565315) (lf 565315)) (node (lf 111225344864161882050265136) (lf 8560235113882099269700) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3416479)) (node (node (lf 12148121765) (lf 909817291058266148) (lf 12148121765) (lf 12148121765)) (node (lf 1513271052884099088) (lf 7674728321559367811092) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 68727732084845) (lf 138548129792016)))) (node (node (node (node (lf 548869) (lf 9150359763266782461976) (lf 548869) (lf 548869)) (node (lf 3825606693) (lf 111057050353724) (lf 3825606693) (lf 3825606693)) (node (lf 981902380739747986) (lf 9003056024455457079316) (lf 981902380739747986) (lf 981902380739747986)) (lf 1056887)) (node (node (lf 9887652997285959254020) (lf 7600869300864496861228) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 62125695672337) (lf 747687707224096804) (lf 62125695672337) (lf 62125695672337)) (node (lf 9224371956382669815962) (lf 1098969576328527910) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440927)) (node (node (lf 46732801187861) (lf 131953475846196) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136281) (lf 990906276358357072) (lf 66524279136281) (lf 66524279136281)) (node (lf 1621361844068098150) (lf 1098992666072973360) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3424599)) (node (node (lf 51129237020685) (lf 9298240000213807661152) (lf 51129237020685) (lf 51129237020685)) (node (lf 13356277897) (lf 7231862348601457147924) (lf 13356277897) (lf 13356277897)) (lf 66528305913909) (lf 8855121781696298680336))) (node (node (node (lf 2483200005) (lf 136349643374616) (lf 2483200005) (lf 2483200005)) (node (lf 102266259726474) (lf 936857580520210502) (lf 102266259726474) (lf 102266259726474)) (node (lf 16443416787) (lf 90163980402724) (lf 16443416787) (lf 16443416787)) (lf 2023663)) (node (node (lf 9731956875) (lf 117659287601196) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286643) (lf 936839991085629478) (lf 33538930286643) (lf 33538930286643)) (node (lf 1135030266232520916) (lf 990885382684278826) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3457327)) (node (node (lf 1677910023) (lf 136351656640566) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550665754) (lf 7748299120674179547148) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1639378441399517228) (lf 8560226096787239862322) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3178861)) (node (node (lf 1319067) (lf 666609717040283660) (lf 1319067) (lf 1319067)) (node (lf 12175256455500754599946) (lf 8560054943508725055508) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8121147479) (lf 8264916043329066860560))) (node (node (node (lf 10134560903) (lf 1008900880973791260) (lf 10134560903) (lf 10134560903)) (node (lf 59927477755949) (lf 1098992666073096272) (lf 59927477755949) (lf 59927477755949)) (node (lf 16577650899) (lf 7231952429390097743908) (lf 16577650899) (lf 16577650899)) (lf 2105585)) (node (node (lf 10035389090458612408334) (lf 8265123224305089069100) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 64324987297813) (lf 107761266884656) (lf 64324987297813) (lf 64324987297813)) (node (lf 12986944728738600452128) (lf 101159096746032) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522875)) (node (node (lf 10330428900450345598996) (lf 138552290541646) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11658617006051033448476) (lf 765688905688498188) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 16175194319) (lf 1098992666072973372) (lf 16175194319) (lf 16175194319)) (lf 3309941)) (node (node (lf 1319065) (lf 882786897200971796) (lf 1319065) (lf 1319065)) (node (lf 8781650092566125297862) (lf 7748434233061047418900) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17249018101) (lf 100065222246416))) (node (node (node (lf 5033517067) (lf 16643981340) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 990868892963012620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1843353) (lf 8117504231320823922724) (lf 1843353) (lf 1843353)) (lf 3490065)) (node (node (lf 10134659219) (lf 117659421818926) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 101164197052472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1908933) (lf 909834881834975280) (lf 1908933) (lf 1908933)) (lf 3162443)) (node (node (lf 12416393353) (lf 136354475212896) (lf 12416393353) (lf 12416393353)) (node (lf 1613893) (lf 882782497342455820) (lf 1613893) (lf 1613893)) (node (lf 132507192107217) (lf 8707908145663846449220) (lf 132507192107217) (lf 132507192107217)) (lf 3383707)) (node (node (lf 3691372583) (lf 1044925280483532836) (lf 3691372583) (lf 3691372583)) (node (lf 132506252353743) (lf 9002893894868871446548) (lf 132506252353743) (lf 132506252353743)) (lf 68727329235005) (lf 8855446040869469945872)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98966247473176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940896786848202788) (lf 127550328922172) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1744981) (lf 7231871364596804927524) (lf 1744981) (lf 1744981)) (lf 1007727)) (node (node (lf 79174300680324) (lf 9297969755648862617644) (lf 79174300680324) (lf 79174300680324)) (node (lf 92487031301390908245950482) (lf 90169080774692) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332555816989) (lf 936839987327369254) (lf 53332555816989) (lf 53332555816989)) (lf 3227941)) (node (node (lf 83418980840616371656237060) (lf 8855364995867386429492) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120639513) (lf 1044956068956667996) (lf 8120639513) (lf 8120639513)) (node (lf 16712081641) (lf 1044956066809086000) (lf 16712081641) (lf 16712081641)) (lf 3375457)) (node (node (lf 85837127663781805736280084) (lf 90169081061412) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630345) (lf 9002749779680795328532) (lf 1630345) (lf 1630345)) (lf 13724918087124272185396) (lf 963849490866077712))) (node (node (node (lf 10000343173) (lf 8043735262827291246616) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 1062958370959122502) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 936838887815643172) (lf 117112149942421) (lf 117112149942421)) (lf 8658067577)) (node (node (lf 11745222795) (lf 136350985551916) (lf 11745222795) (lf 11745222795)) (node (lf 29140480991253) (lf 1062940780652232742) (lf 29140480991253) (lf 29140480991253)) (node (lf 138553297944788) (lf 936842186350624810) (lf 138553297944788) (lf 138553297944788)) (lf 3277107)) (node (node (lf 10268893331) (lf 9298167919530025418806) (lf 10268893331) (lf 10268893331)) (node (lf 102816283967642) (lf 6125057699778824273932) (lf 102816283967642) (lf 102816283967642)) (node (lf 139104396091565) (lf 8707908135768241799218) (lf 139104396091565) (lf 139104396091565)) (lf 3309933)) (node (node (lf 1269911) (lf 76972189777932) (lf 1269911) (lf 1269911)) (node (lf 14631420107) (lf 81367887380500) (lf 14631420107) (lf 14631420107)) (lf 16712130743) (lf 6641611572038928285712))) (node (node (node (lf 13355835527) (lf 12080021532) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 1098993765584724050) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101255893) (lf 9002839860469435924516) (lf 15101255893) (lf 15101255893)) (lf 3219847)) (node (node (lf 88520417976457) (lf 9298167914032467279916) (lf 88520417976457) (lf 88520417976457)) (node (lf 99517816152213) (lf 115457848393776) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305041) (lf 936849882931986480) (lf 15101305041) (lf 15101305041)) (lf 3350935)) (node (node (lf 84122774184073) (lf 131955623329876) (lf 84122774184073) (lf 84122774184073)) (node (lf 516155) (lf 828739301008605196) (lf 516155) (lf 516155)) (node (lf 62129856946281) (lf 1099005860212703292) (lf 62129856946281) (lf 62129856946281)) (lf 3424633)) (node (node (lf 303139) (lf 945837291984273428) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 828743699323617300) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056315) (lf 9150422809263519252496))) (node (node (node (lf 11476770955) (lf 1117009263874179100) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 738671711876317204) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398278171) (lf 8117513238520078680100) (lf 51133398278171) (lf 51133398278171)) (lf 3326229)) (node (node (lf 12013723795) (lf 138550143057966) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 114358336749628) (lf 101717107859607) (lf 101717107859607)) (node (lf 1941669) (lf 1044942872669356080) (lf 1941669) (lf 1941669)) (lf 3490127)) (node (node (lf 6107144219) (lf 138555109113976) (lf 6107144219) (lf 6107144219)) (node (lf 1459212463387459588) (lf 1062926485121630220) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1085498367919587536) (lf 9003056058540317540434) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 548892)) (node (node (lf 100617059360903) (lf 1044928579018416170) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174948497) (lf 9002920916466635718676) (lf 16174948497) (lf 16174948497)) (lf 114852675792889672121417788) (lf 9298275985030361579536)))) (node (node (node (node (lf 1138823) (lf 102264782405656) (lf 1138823) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 909834883244310596) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158341) (lf 8707610890496253411364) (lf 64327135158341) (lf 64327135158341)) (lf 909407)) (node (node (lf 94567664820356) (lf 8855256905078282829868) (lf 94567664820356) (lf 94567664820356)) (node (lf 102816485367955) (lf 1044925282631090212) (lf 102816485367955) (lf 102816485367955)) (node (lf 53332555767837) (lf 8707745999584586399782) (lf 53332555767837) (lf 53332555767837)) (lf 3162407)) (node (node (lf 117110136283269) (lf 8855401024664405458996) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622839) (lf 1099005861554978920) (lf 16711622839) (lf 16711622839)) (node (lf 7181262891) (lf 1099005860212703280) (lf 7181262891) (lf 7181262891)) (lf 3490145)) (node (node (lf 778273) (lf 108860778733638) (lf 778273) (lf 778273)) (node (lf 15637979273) (lf 8707610881700160389140) (lf 15637979273) (lf 15637979273)) (lf 139104933028053) (lf 6420241635954756255760))) (node (node (node (lf 13221601413) (lf 9298167903037351002136) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964965) (lf 990902975072010314) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832803989) (lf 1098968476816900132) (lf 14832803989) (lf 14832803989)) (lf 8658034785)) (node (node (lf 13892968591) (lf 8855364991469339918380) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286613) (lf 93467615658026) (lf 33538930286613) (lf 33538930286613)) (node (lf 778331) (lf 8707908131370195288106) (lf 778331) (lf 778331)) (lf 3424567)) (node (node (lf 14429642899) (lf 136351925076026) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 738667308729532428) (lf 33539064504349) (lf 33539064504349)) (node (lf 7584211051) (lf 1098979471933276216) (lf 7584211051) (lf 7584211051)) (lf 3375473)) (node (node (lf 1318945) (lf 936825694683004940) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 945837291111579668) (lf 1695823) (lf 1695823)) (lf 66528306077753) (lf 8855220860888101011472))) (node (node (node (lf 9731907719) (lf 1116992771199516700) (lf 9731907719) (lf 9731907719)) (node (lf 130303739125901) (lf 1099005860212703327) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101255833) (lf 936838887815741476) (lf 15101255833) (lf 15101255833)) (lf 3358987)) (node (node (lf 936836693155233932) (lf 98967723868206) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 134702591025301) (lf 134149546344496) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206689) (lf 1098979471933243440) (lf 15101206689) (lf 15101206689)) (lf 3227973)) (node (node (lf 12416393367) (lf 123159664394326) (lf 12416393367) (lf 12416393367)) (node (lf 2097336) (lf 936825693676109836) (lf 2097336) (lf 2097336)) (node (lf 62129722499121) (lf 8560226106682844512324) (lf 62129722499121) (lf 62129722499121)) (lf 3187075)) (node (node (lf 1351717) (lf 1098959680724262932) (lf 1351717) (lf 1351717)) (node (lf 62127843434513) (lf 1062930883168141332) (lf 62127843434513) (lf 62127843434513)) (lf 16980599003) (lf 119856431841296))) (node (node (node (lf 11476885643) (lf 6641611587432091074604) (lf 11476885643) (lf 11476885643)) (node (lf 130853629116558) (lf 81372987752468) (lf 130853629116558) (lf 130853629116558)) (node (lf 138003542139083) (lf 765703199339659302) (lf 138003542139083) (lf 138003542139083)) (lf 3490073)) (node (node (lf 14161436819) (lf 7822239241346715402292) (lf 14161436819) (lf 14161436819)) (node (lf 1107986675685277846) (lf 134149546344508) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1099008067021340836) (lf 1044943972181000240) (lf 1099008067021340836) (lf 1099008067021340836)) (lf 3260753)) (node (node (lf 14698111123) (lf 9150548944137946316878) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504854511682) (lf 8707800028486463782924) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7852679251) (lf 11677491246)) (node (node (lf 12215181446) (lf 114355585286192) (lf 12215181446) (lf 12215181446)) (node (lf 63228026183699) (lf 8707800032884510294036) (lf 63228026183699) (lf 63228026183699)) (lf 141304224653533) (lf 1080947480969052184))))) (node (node (node (node (node (lf 90117) (lf 7822194189957278826520) (lf 90117) (lf 90117)) (node (lf 3825606695) (lf 1098976173398679602) (lf 3825606695) (lf 3825606695)) (node (lf 120410819158163) (lf 8560280123490093989908) (lf 120410819158163) (lf 120410819158163)) (lf 1153060609606910172)) (node (node (lf 24740152582155) (lf 6715425585324827770924) (lf 24740152582155) (lf 24740152582155)) (node (lf 62125695688721) (lf 1044916486538067988) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191345281055680184474) (lf 882796790993518630) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3522845)) (node (node (lf 29139004497941) (lf 117659824472116) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136309) (lf 1062957273326649412) (lf 66524279136309) (lf 66524279136309)) (node (lf 7584161895) (lf 945870276460675120) (lf 7584161895) (lf 7584161895)) (lf 3277139)) (node (node (lf 51129237069837) (lf 8265123246295321624660) (lf 51129237069837) (lf 51129237069837)) (node (lf 14430101703) (lf 6567779561946705330196) (lf 14430101703) (lf 14430101703)) (lf 66528306159701) (lf 83572547584016))) (node (node (node (lf 1409392645) (lf 117657945423896) (lf 1409392645) (lf 1409392645)) (node (lf 102266259734699) (lf 1062957271447494724) (lf 102266259734699) (lf 102266259734699)) (node (lf 64327672045589) (lf 8707628904894762926116) (lf 64327672045589) (lf 64327672045589)) (lf 2105567)) (node (node (lf 5301723147) (lf 9150422824656682041388) (lf 5301723147) (lf 5301723147)) (node (lf 102266662445202) (lf 828753600028540966) (lf 102266662445202) (lf 102266662445202)) (node (lf 139103322218715) (lf 93462515286058) (lf 139103322218715) (lf 139103322218715)) (lf 3260715)) (node (node (lf 954862087049461892) (lf 116560447045686) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1531963) (lf 666609714691473420) (lf 1531963) (lf 1531963)) (node (lf 1639378441600868458) (lf 1044932977064640562) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3309923)) (node (node (lf 778263) (lf 127552476479583) (lf 778263) (lf 778263)) (node (lf 1044949476048404616) (lf 7453250299084138692628) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 139104664330421) (lf 7600833256674315042832))) (node (node (node (lf 4764852231) (lf 11543085084) (lf 4764852231) (lf 4764852231)) (node (lf 26941055082509) (lf 990906273606893648) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248672278) (lf 8707664933691781955620) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249018097)) (node (node (lf 10035244966473436872716) (lf 8265105209906579554348) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 33538661720085) (lf 97865662087216) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827031) (lf 1044932977064558640) (lf 1827031) (lf 1827031)) (lf 3391803)) (node (node (lf 1253401) (lf 123159127523406) (lf 1253401) (lf 1253401)) (node (lf 68723570810925) (lf 747674507984289804) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449927727) (lf 1062958370958917692) (lf 7449927727) (lf 7449927727)) (lf 3178869)) (node (node (lf 6509830169) (lf 1098955282677751820) (lf 6509830169) (lf 6509830169)) (node (lf 114912858300559) (lf 801722101559345172) (lf 114912858300559) (lf 114912858300559)) (lf 13872528070710125199416) (lf 8264952072126085890064))) (node (node (node (lf 1138699) (lf 14630469660) (lf 1138699) (lf 1138699)) (node (lf 129753983254668) (lf 801717708613107724) (lf 129753983254668) (lf 129753983254668)) (node (lf 2040021) (lf 8560172045895129923620) (lf 2040021) (lf 2040021)) (lf 3408145)) (node (node (lf 5570207763) (lf 102266258800686) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476296204436) (lf 1044932979212484658) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 13060808272824844697634) (lf 127550328635440) (lf 13060808272824844697634) (lf 13060808272824844697634)) (lf 3211591)) (node (node (lf 10268876937) (lf 131956025983066) (lf 10268876937) (lf 10268876937)) (node (lf 581699) (lf 801717703512834060) (lf 581699) (lf 581699)) (node (lf 111225898279995991998988336) (lf 9002956971651933814852) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3441021)) (node (node (lf 12148056197) (lf 936838888822538276) (lf 12148056197) (lf 12148056197)) (node (lf 15101206735) (lf 7748515297854340235284) (lf 15101206735) (lf 15101206735)) (lf 70926889558125) (lf 9150512881256066826256)))) (node (node (node (node (lf 90119) (lf 9297933715856727310360) (lf 90119) (lf 90119)) (node (lf 7046832165) (lf 114355585286204) (lf 7046832165) (lf 7046832165)) (node (lf 117661972979858) (lf 9003074038853966594068) (lf 117661972979858) (lf 117661972979858)) (lf 1056879)) (node (node (lf 95117487743115) (lf 7822230229749414133804) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703057) (lf 90169080676388) (lf 7583703057) (lf 7583703057)) (node (lf 1810525) (lf 8707664934791293583398) (lf 1810525) (lf 1810525)) (lf 3490079)) (node (node (lf 83418980840616371656237074) (lf 136351522422836) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3825639449) (lf 1044949471886901328) (lf 3825639449) (lf 3825639449)) (node (lf 16712081641) (lf 990907372917112880) (lf 16712081641) (lf 16712081641)) (lf 3244381)) (node (node (lf 51131384569877) (lf 9298276037806919712880) (lf 51131384569877) (lf 51131384569877)) (node (lf 1712327) (lf 7674584206371291693076) (lf 1712327) (lf 1712327)) (lf 68727329169461) (lf 774698303697944592))) (node (node (node (lf 4630683653) (lf 138548666662936) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 945864779774967878) (lf 1417261) (lf 1417261)) (node (lf 14295916693) (lf 882795691481890852) (lf 14295916693) (lf 14295916693)) (lf 1958111)) (node (node (lf 9731956871) (lf 119858310889516) (lf 9731956871) (lf 9731956871)) (node (lf 33538661834789) (lf 945847190340386854) (lf 33538661834789) (lf 33538661834789)) (node (lf 123160135155924) (lf 1044928579018031146) (lf 123160135155924) (lf 123160135155924)) (lf 3506479)) (node (node (lf 3691192343) (lf 138550679928886) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 8117234002149041668108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1639378441600868396) (lf 9002947954557074407474) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3195245)) (node (node (lf 1319063) (lf 738667311078342668) (lf 1319063) (lf 1319063)) (node (lf 12175328513094792527882) (lf 9002776801278559600660) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8121147447) (lf 8855211853688846254096))) (node (node (node (lf 11208302727) (lf 1080958476085461020) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 990907373118521426) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134423) (lf 7674674287159932289060) (lf 14430134423) (lf 14430134423)) (lf 2105569)) (node (node (lf 10035389090458612408332) (lf 9298140892434703007788) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 101716973740197) (lf 108860778528816) (lf 101716973740197) (lf 101716973740197)) (node (lf 12987084341976450695200) (lf 882806686598234160) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178813)) (node (node (lf 1261038683667218452) (lf 117661971955796) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11658900734477227950124) (lf 765688906493804556) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 16175194287) (lf 1062964968028782652) (lf 16175194287) (lf 16175194287)) (lf 3252619)) (node (node (lf 1319057) (lf 891794096455729172) (lf 1319057) (lf 1319057)) (node (lf 8191291231262545068174) (lf 8117369114535909539860) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712114361) (lf 8855256889685120040976))) (node (node (node (lf 80396297311661228071944203) (lf 16912449564) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 91277957943850287122137102) (lf 1044912088491556876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 2039961) (lf 8560226089090658467876) (lf 2039961) (lf 2039961)) (lf 3522833)) (node (node (lf 10403094675) (lf 123156980039726) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 936849886690279480) (lf 101717107957927) (lf 101717107957927)) (node (lf 1908901) (lf 936856480001851440) (lf 1908901) (lf 1908901)) (lf 3195211)) (node (node (lf 6789122479188201341064) (lf 138553498501216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 178126521409602) (lf 891789696731414540) (lf 178126521409602) (lf 178126521409602)) (node (lf 141303419347153) (lf 9003056050843736145988) (lf 141303419347153) (lf 141303419347153)) (lf 3408255)) (node (node (lf 3154436103) (lf 1062939679261450276) (lf 3154436103) (lf 3154436103)) (node (lf 123709085573265) (lf 7748524305053594992660) (lf 123709085573265) (lf 123709085573265)) (lf 68726792364093) (lf 9150593946049359642640)))) (node (node (node (node (lf 1106053) (lf 8855247886883911794712) (lf 1106053) (lf 1106053)) (node (lf 1333122668064800806) (lf 129749620351036) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 51132995625029) (lf 7453232293481722200100) (lf 51132995625029) (lf 51132995625029)) (lf 1007711)) (node (node (lf 774698310208405636) (lf 100067101294636) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 92487031319405306755432466) (lf 882795696045457444) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398294557) (lf 1044926379994873894) (lf 51133398294557) (lf 51133398294557)) (lf 3260709)) (node (node (lf 99516071190675) (lf 8265096207105371308084) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639157) (lf 1062970467466182748) (lf 12416639157) (lf 12416639157)) (node (lf 7449976939) (lf 1062970465587003440) (lf 7449976939) (lf 7449976939)) (lf 3408225)) (node (node (lf 85837127663781805736280076) (lf 9127583792) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1712325) (lf 747678905225494548) (lf 1712325) (lf 1712325)) (lf 13724936101522781667380) (lf 1008885487810871312))) (node (node (node (lf 11074084997) (lf 9150539907251877609496) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416811) (lf 1098987168514957382) (lf 59926672416811) (lf 59926672416811)) (node (lf 134704470319253) (lf 990882084149395492) (lf 134704470319253) (lf 134704470319253)) (lf 8658067569)) (node (node (lf 13892706443) (lf 138550008840236) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412517) (lf 1098969577671262246) (lf 64324987412517) (lf 64324987412517)) (node (lf 138553499295956) (lf 1044928579018129450) (lf 138553499295956) (lf 138553499295956)) (lf 3309875)) (node (node (lf 10268893319) (lf 9298276005921082507318) (lf 10268893319) (lf 10268893319)) (node (lf 137451504287914) (lf 6272631652368769122316) (lf 137451504287914) (lf 137451504287914)) (node (lf 16980484269) (lf 9003056040948131495986) (lf 16980484269) (lf 16980484269)) (lf 3342701)) (node (node (lf 1269903) (lf 882782499154460684) (lf 1269903) (lf 1269903)) (node (lf 119860593516682) (lf 882786895388868628) (lf 119860593516682) (lf 119860593516682)) (lf 16577650871) (lf 95667175669776))) (node (node (node (lf 11208417415) (lf 954862082686615580) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723149) (lf 1044956066809110620) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761493) (lf 882795691481989156) (lf 1761493) (lf 1761493)) (lf 3260675)) (node (node (lf 114908697043081) (lf 9150666019036560490540) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573461) (lf 120955406614576) (lf 134702322573461) (lf 134702322573461)) (node (lf 17248821469) (lf 945857082320945200) (lf 17248821469) (lf 17248821469)) (lf 3547567)) (node (node (lf 101715094462613) (lf 136353669906516) (lf 101715094462613) (lf 101715094462613)) (node (lf 516151) (lf 76969840869388) (lf 516151) (lf 516151)) (node (lf 62129722695761) (lf 1099008059235991612) (lf 62129722695761) (lf 62129722695761)) (lf 3449251)) (node (node (lf 319523) (lf 990873288258060308) (lf 319523) (lf 319523)) (node (lf 1712209) (lf 9002839851673342902292) (lf 1712209) (lf 1712209)) (lf 8389615707) (lf 113259361976336))) (node (node (node (lf 13624254603) (lf 1080987063388209180) (lf 13624254603) (lf 13624254603)) (node (lf 96218677297294) (lf 747678911131074580) (lf 96218677297294) (lf 96218677297294)) (node (lf 121510733439179) (lf 9003001990056021557284) (lf 121510733439179) (lf 121510733439179)) (lf 3375385)) (node (node (lf 14161207443) (lf 9298140893534214635566) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 120955406614588) (lf 135802102669479) (lf 135802102669479)) (node (lf 2007237) (lf 1062957271447273520) (lf 2007237) (lf 2007237)) (lf 3178833)) (node (node (lf 6107389979) (lf 7896161339924160348238) (lf 6107389979) (lf 6107389979)) (node (lf 1459212463387459588) (lf 1098955282677465100) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1153054011731837136) (lf 8707908158857985982556) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 1116987273641295907)) (node (node (lf 100067236438150) (lf 107758515421232) (lf 100067236438150) (lf 100067236438150)) (node (lf 1080987069898670224) (lf 7748569341049868779540) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 139105067245789) (lf 774702701744455704)))) (node (node (node (node (lf 1204359) (lf 8855274908481676066840) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 936856481008582724) (lf 102816082665643) (lf 102816082665643)) (node (lf 46734814781461) (lf 9002758795676143108132) (lf 46734814781461) (lf 46734814781461)) (lf 115457138689183988937637950)) (node (node (lf 1171471) (lf 9150404810258172526636) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 1062939681140604964) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057693) (lf 8560199068592405823526) (lf 68725987057693) (lf 68725987057693)) (lf 3424553)) (node (node (lf 810731505810817156) (lf 8855446060660679245876) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622745) (lf 1099008060578234476) (lf 12416622745) (lf 12416622745)) (node (lf 1941613) (lf 1099008059235991600) (lf 1941613) (lf 1941613)) (lf 3514795)) (node (node (lf 221207) (lf 111059801989194) (lf 221207) (lf 221207)) (node (lf 1908945) (lf 9002758786880050085908) (lf 1908945) (lf 1908945)) (lf 139104933028021) (lf 6641602564839673528336))) (node (node (node (lf 11074183301) (lf 9150666008041444212760) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898317) (lf 1044946171204460618) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443416725) (lf 801730897652367396) (lf 16443416725) (lf 16443416725)) (lf 8657969249)) (node (node (lf 7600842263877932630150) (lf 9150512896649229615148) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524332597) (lf 882798994580340778) (lf 64325524332597) (lf 64325524332597)) (node (lf 778327) (lf 828760191729549360) (lf 778327) (lf 778327)) (lf 3473719)) (node (node (lf 12282159239) (lf 138550948364346) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860085) (lf 7674584201973245181964) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584211047) (lf 8560226100085774745656) (lf 7584211047) (lf 7584211047)) (lf 3457393)) (node (node (lf 2214830105) (lf 945832893937762316) (lf 2214830105) (lf 2214830105)) (node (lf 44535523139655) (lf 990873288056373268) (lf 44535523139655) (lf 44535523139655)) (lf 13872528070710259515496) (lf 6862999522521609830416))) (node (node (node (lf 84122371432581) (lf 12482723868) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739076749) (lf 666609719791747084) (lf 130303739076749) (lf 130303739076749)) (node (lf 2040023) (lf 990882084149493796) (lf 2040023) (lf 2040023)) (lf 3244301)) (node (node (lf 936836693155233928) (lf 7822230230848925761582) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134702322458773) (lf 97865662169138) (lf 134702322458773) (lf 134702322458773)) (node (lf 9445746397716005126304) (lf 107756703416368) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3260741)) (node (node (lf 88520954912905) (lf 131955757547606) (lf 88520954912905) (lf 88520954912905)) (node (lf 17181376672) (lf 990868890009862156) (lf 17181376672) (lf 17181376672)) (node (lf 62129454063665) (lf 8707800059272789360708) (lf 62129454063665) (lf 62129454063665)) (lf 3219847)) (node (node (lf 3557138469) (lf 90166329212964) (lf 3557138469) (lf 3557138469)) (node (lf 62128917192721) (lf 1098959680723976212) (lf 62128917192721) (lf 62128917192721)) (lf 16980598971) (lf 123154966773776))) (node (node (node (lf 13624369291) (lf 95669054717996) (lf 13624369291) (lf 13624369291)) (node (lf 3288719405) (lf 882786899952435220) (lf 3288719405) (lf 3288719405)) (node (lf 121510733373595) (lf 765703200144965670) (lf 121510733373595) (lf 121510733373595)) (lf 3326235)) (node (node (lf 7748434236364146507923) (lf 102266661453876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986675685179542) (lf 909834885995774020) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7449944167) (lf 1098987168514752560) (lf 7449944167) (lf 7449944167)) (lf 3342673)) (node (node (lf 14698111115) (lf 8855446074954330406990) (lf 14698111115) (lf 14698111115)) (node (lf 12027664488512300269574) (lf 9002956940865608237068) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7852679219) (lf 16643981347)) (node (node (lf 100067236438150) (lf 115455096930352) (lf 100067236438150) (lf 100067236438150)) (node (lf 102158438020456222141603906) (lf 9002947938064399990804) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 139104664527069) (lf 1116976278524887064))))) (node (node (node (node (node (lf 155653) (lf 8264916047727113371672) (lf 155653) (lf 155653)) (node (lf 7046832167) (lf 107758515421244) (lf 7046832167) (lf 7046832167)) (node (lf 120410953375891) (lf 9003001981259928535060) (lf 120410953375891) (lf 120410953375891)) (lf 1139548161054703836)) (node (node (lf 24740957921293) (lf 6862999537914772619308) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702993) (lf 1062930885047582740) (lf 3288702993) (lf 3288702993)) (node (lf 9224371956933029675162) (lf 936839987327270950) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359007)) (node (node (lf 46731190542357) (lf 119858847760436) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655833) (lf 1098986070345678916) (lf 3825655833) (lf 3825655833)) (node (lf 8121032807) (lf 1044949469739221040) (lf 8121032807) (lf 8121032807)) (lf 3342675)) (node (node (lf 51131384602653) (lf 9298239996915272777818) (lf 51131384602653) (lf 51131384602653)) (node (lf 117661570228358) (lf 6789140490831622602772) (lf 117661570228358) (lf 117661570228358)) (lf 68727597867093) (lf 7600743184681767469072))) (node (node (node (lf 2483134469) (lf 123155503644696) (lf 2483134469) (lf 2483134469)) (node (lf 95669055742090) (lf 1098986069003329604) (lf 95669055742090) (lf 95669055742090)) (node (lf 64327135043605) (lf 801730896981262372) (lf 64327135043605) (lf 64327135043605)) (lf 2056439)) (node (node (lf 5301723143) (lf 113261241024556) (lf 5301723143) (lf 5301723143)) (node (lf 102266796662930) (lf 91268592402470) (lf 102266796662930) (lf 102266796662930)) (node (lf 139103053766869) (lf 882798990016774186) (lf 139103053766869) (lf 139103053766869)) (lf 3309867)) (node (node (lf 954862087250813060) (lf 123157516910646) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33539064487979) (lf 7231790286609372577804) (lf 33539064487979) (lf 33539064487979)) (node (lf 13429788193594314407980) (lf 1062947375842558002) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342691)) (node (node (lf 778255) (lf 129751499767903) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 7674611227969055965204) (lf 1663051) (lf 1663051)) (lf 16443416757) (lf 7822194185559232315408))) (node (node (node (lf 4765048839) (lf 954857684640038940) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416805) (lf 1044949469739343952) (lf 59926672416805) (lf 59926672416805)) (node (lf 12618104422856248573974) (lf 9002812838871671652388) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2105593)) (node (node (lf 10035389081661512728588) (lf 8855401020266358947884) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325524299813) (lf 101164197019696) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827023) (lf 1062947375842476080) (lf 1827023) (lf 1827023)) (lf 3440955)) (node (node (lf 10330428900450345598996) (lf 131955220676686) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570810909) (lf 8560036924712169029644) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449731119) (lf 1044949469739221052) (lf 7449731119) (lf 7449731119)) (lf 3228021)) (node (node (lf 6509830161) (lf 738671709124853780) (lf 6509830161) (lf 6509830161)) (node (lf 131405532717255) (lf 7231925398996240449556) (lf 131405532717255) (lf 131405532717255)) (lf 16712130805) (lf 8855247882485865283600))) (node (node (node (lf 2885787659) (lf 15033171996) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 76974941241356) (lf 1433647) (lf 1433647)) (node (lf 1745049) (lf 8560199067492894195748) (lf 1745049) (lf 1745049)) (lf 3440913)) (node (node (lf 5570256915) (lf 113261375242286) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 1062947377721999410) (lf 1499191) (lf 1499191)) (node (lf 1941737) (lf 129749620326448) (lf 1941737) (lf 1941737)) (lf 3227975)) (node (node (lf 12416393365) (lf 138553095848026) (lf 12416393365) (lf 12416393365)) (node (lf 614467) (lf 828739301277106188) (lf 614467) (lf 614467)) (node (lf 111225898279995991730552880) (lf 8560280149878373056580) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3539325)) (node (node (lf 98967590576260) (lf 945846088077295652) (lf 98967590576260) (lf 98967590576260)) (node (lf 16174948559) (lf 8117450179329202356244) (lf 16174948559) (lf 16174948559)) (lf 68727329366109) (lf 9298122862643030704144)))) (node (node (node (node (lf 155655) (lf 95667712540696) (lf 155655) (lf 155655)) (node (lf 7046897701) (lf 115455096930364) (lf 7046897701) (lf 7046897701)) (node (lf 119860996235410) (lf 747687701318516772) (lf 119860996235410) (lf 119860996235410)) (lf 1056863)) (node (node (lf 95117487743109) (lf 8264952087519248678956) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 801730902752641060) (lf 1466419) (lf 1466419)) (node (lf 53332555817045) (lf 7674674288259443916838) (lf 53332555817045) (lf 53332555817045)) (lf 3522847)) (node (node (lf 83418980840614172431630340) (lf 138550545711156) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120639541) (lf 1044950571398529106) (lf 8120639541) (lf 8120639541)) (node (lf 1974505) (lf 1062964968028782640) (lf 1974505) (lf 1974505)) (lf 3277149)) (node (node (lf 51131384569869) (lf 76974941528076) (lf 51131384569869) (lf 51131384569869)) (node (lf 14027382921) (lf 8560027921910960783380) (lf 14027382921) (lf 14027382921)) (lf 13724936103172250681428) (lf 810727101253779472))) (node (node (node (lf 4630814725) (lf 7896134288639582126104) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 990900776048754758) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330785989) (lf 891802890870849572) (lf 121510330785989) (lf 121510330785989)) (lf 1153058960071049438)) (node (node (lf 11745239183) (lf 123156845821996) (lf 11745239183) (lf 11745239183)) (node (lf 33538661834773) (lf 990883186614173734) (lf 33538661834773) (lf 33538661834773)) (node (lf 1135030266232520916) (lf 1062942977795948586) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3162419)) (node (node (lf 5838675991) (lf 8855401025763917086774) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 8559955859918876213260) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980517101) (lf 9002956961756329164850) (lf 16980517101) (lf 16980517101)) (lf 3244397)) (node (node (lf 1319055) (lf 76972189679628) (lf 1319055) (lf 1319055)) (node (lf 12175328519691862294538) (lf 801722100888240148) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7986798647) (lf 9150359758868735950864))) (node (node (node (lf 13355786375) (lf 1135001672419213340) (lf 13355786375) (lf 13355786375)) (node (lf 33538124849165) (lf 1044950569250971730) (lf 33538124849165) (lf 33538124849165)) (node (lf 16577650887) (lf 8560118002699601379364) (lf 16577650887) (lf 16577650887)) (lf 3162371)) (node (node (lf 79724190736521) (lf 8855446056262632734764) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740181) (lf 111059801817136) (lf 101716973740181) (lf 101716973740181)) (node (lf 106390194929471084095471648) (lf 891813885987192880) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3277117)) (node (node (lf 1261038684137005078) (lf 119860995244116) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 95509714816837451367415836) (lf 7674611223571009454092) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040714415) (lf 1098999263142838332) (lf 16040714415) (lf 16040714415)) (lf 3375481)) (node (node (lf 15100813457) (lf 909808494965243924) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092566125297806) (lf 8560090972305744085012) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712016057) (lf 102264245534736))) (node (node (node (lf 9597722763) (lf 963883575726948380) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 1062926487001071628) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1117015867253227672) (lf 8707800041680603316260) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3277077)) (node (node (lf 12013707411) (lf 131953073193006) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 1044936277747367992) (lf 101717107957911) (lf 101717107957911)) (node (lf 2007277) (lf 945863679390810160) (lf 2007277) (lf 2007277)) (lf 3244363)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (node (lf 1459212463387459588) (lf 936825693676208140) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9445818464107210014928) (lf 9003002014245277368400) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3506559)) (node (node (lf 6912663591) (lf 1098968476817285156) (lf 6912663591) (lf 6912663591)) (node (lf 16175079633) (lf 7674755343157132083220) (lf 16175079633) (lf 16175079633)) (lf 114852675792889672658419772) (lf 9150666003643397701648)))) (node (node (node (node (lf 1138821) (lf 100065759117336) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 129749620613180) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 7674593222366639472676) (lf 64327672045651) (lf 64327672045651)) (lf 974959)) (node (node (lf 94567664820362) (lf 7822239236948668891180) (lf 94567664820362) (lf 94567664820362)) (node (lf 102816619602099) (lf 936838891574001700) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725718605853) (lf 1062940778772791334) (lf 68725718605853) (lf 68725718605853)) (lf 3309861)) (node (node (lf 117110136283283) (lf 8855392017465150701620) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107974297) (lf 1098999264485212252) (lf 101717107974297) (lf 101717107974297)) (node (lf 7315742795) (lf 1098999263142838320) (lf 7315742795) (lf 7315742795)) (lf 3440993)) (node (node (lf 85837127663781805736230924) (lf 9127583804) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1908933) (lf 747678906030800916) (lf 1908933) (lf 1908933)) (lf 13724936103172250435636) (lf 1080943082922541072))) (node (node (node (lf 10000375941) (lf 8855401009271242670104) (lf 10000375941) (lf 10000375941)) (node (lf 33538124898341) (lf 936859779543466058) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832804037) (lf 1044925280483147812) (lf 14832804037) (lf 14832804037)) (lf 8658067553)) (node (node (lf 11745222791) (lf 7822347323339725979692) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412501) (lf 93467615559722) (lf 64324987412501) (lf 64324987412501)) (node (lf 1826911) (lf 1062942977796046890) (lf 1826911) (lf 1826911)) (lf 3326259)) (node (node (lf 12282175639) (lf 123157785346106) (lf 12282175639) (lf 12282175639)) (node (lf 137451504287898) (lf 738667307924226060) (lf 137451504287898) (lf 137451504287898)) (node (lf 138554573168812) (lf 936849882932019256) (lf 138554573168812) (lf 138554573168812)) (lf 3211631)) (node (node (lf 1237135) (lf 891789698409218060) (lf 1237135) (lf 1237135)) (node (lf 13826089098) (lf 909808493555744788) (lf 13826089098) (lf 13826089098)) (lf 136356019486902) (lf 7600842263873569800208))) (node (node (node (lf 13356032135) (lf 1080962874132037660) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 1062970465587028060) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843415) (lf 891802890870947876) (lf 1843415) (lf 1843415)) (lf 3285391)) (node (node (lf 114909770817677) (lf 9298239971626505338924) (lf 114909770817677) (lf 114909770817677)) (node (lf 101716973625493) (lf 127552476479536) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101304993) (lf 1044936275599491120) (lf 15101304993) (lf 15101304993)) (lf 3178821)) (node (node (lf 10268893333) (lf 138552693194836) (lf 10268893333) (lf 10268893333)) (node (lf 516143) (lf 882782497342357516) (lf 516143) (lf 516143)) (node (lf 62129722695729) (lf 7748569367438147846212) (lf 62129722695729) (lf 62129722695729)) (lf 3506553)) (node (node (lf 352291) (lf 1044916484390510612) (lf 352291) (lf 352291)) (node (lf 62128917192783) (lf 936830091722719252) (lf 62128917192783) (lf 62128917192783)) (lf 8389615675) (lf 116557896908816))) (node (node (node (lf 11476787339) (lf 1117024657037197340) (lf 11476787339) (lf 11476787339)) (node (lf 130853629149350) (lf 81372987654164) (lf 130853629149350) (lf 130853629149350)) (node (lf 138003542139091) (lf 8707908128071660404772) (lf 138003542139091) (lf 138003542139091)) (lf 3424537)) (node (node (lf 12013756563) (lf 8855446057362144362542) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 127552476479548) (lf 135801968418983) (lf 135801968418983)) (node (lf 2007205) (lf 1098986069003108400) (lf 2007205) (lf 2007205)) (lf 3211601)) (node (node (lf 85232590957988797898440714) (lf 8265096221399022469198) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1745093) (lf 7748515293456293724172) (lf 1745093) (lf 1745093)) (node (lf 1153054011731804368) (lf 9003056064037875679324) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 1116987273641484332)) (node (node (lf 12215238823) (lf 108858027065392) (lf 12215238823) (lf 12215238823)) (node (lf 1728595) (lf 8117504222524730900500) (lf 1728595) (lf 1728595)) (lf 139105067180253) (lf 10200776728)))) (node (node (node (node (lf 1204363) (lf 9150422813661565763608) (lf 1204363) (lf 1204363)) (node (lf 96218878664843) (lf 945863680263340100) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327135158293) (lf 765702099828031524) (lf 64327135158293) (lf 64327135158293)) (lf 2105595)) (node (node (lf 1140973575) (lf 9297978762848117375020) (lf 1140973575) (lf 1140973575)) (node (lf 837769598330101906) (lf 1098968478159634468) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 68725718556701) (lf 8560226090190170095654) (lf 68725718556701) (lf 68725718556701)) (lf 3522857)) (node (node (lf 954846693886673028) (lf 9298239976024551850036) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16711622837) (lf 6272559594774731063308) (lf 16711622837) (lf 16711622837)) (node (lf 68727060930667) (lf 9002839868166017318962) (lf 68727060930667) (lf 68727060930667)) (lf 3539297)) (node (node (lf 221199) (lf 114358336872528) (lf 221199) (lf 221199)) (node (lf 1712265) (lf 765693303735009300) (lf 1712265) (lf 1712265)) (lf 16712114389) (lf 6715389541134645952528))) (node (node (node (lf 13221666949) (lf 9298239960631389061144) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723179) (lf 1062960569982378058) (lf 59927477723179) (lf 59927477723179)) (node (lf 9003002017000365523092) (lf 7674647265562168016932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249050873)) (node (node (lf 1187857) (lf 8265096202707324796972) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 1044928581165973546) (lf 31339638464533) (lf 31339638464533)) (node (lf 778319) (lf 97860561813552) (lf 778319) (lf 778319)) (lf 3506487)) (node (node (lf 14429642887) (lf 8855446063959214129210) (lf 14429642887) (lf 14429642887)) (node (lf 33539064438813) (lf 8560027917512914272268) (lf 33539064438813) (lf 33539064438813)) (node (lf 7584211023) (lf 8707908139066776682552) (lf 7584211023) (lf 7584211023)) (lf 3482023)) (node (node (lf 2214830097) (lf 990868890211549196) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929465358) (lf 1044916484390125588) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13872528070710259515448) (lf 98965710602256))) (node (node (node (lf 9731907717) (lf 13825064988) (lf 9731907717) (lf 9731907717)) (node (lf 95119165653132) (lf 738667313829806092) (lf 95119165653132) (lf 95119165653132)) (node (lf 1761433) (lf 1044925280483246116) (lf 1761433) (lf 1761433)) (lf 3293453)) (node (node (lf 936836693155217544) (lf 8855247898978539700270) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1098979476296319140) (lf 882803392626851890) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 876647) (lf 108856349261872) (lf 876647) (lf 876647)) (lf 3293509)) (node (node (lf 101715631349909) (lf 136353804124246) (lf 101715631349909) (lf 101715631349909)) (node (lf 2097312) (lf 1044912086343614476) (lf 2097312) (lf 2097312)) (node (lf 111225898279995991999184976) (lf 9002947964452679057476) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3375485)) (node (node (lf 10773132750418740527108) (lf 882795693293994020) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1513271053890756686) (lf 7305793440084505690132) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16846119099) (lf 131951059927056))) (node (node (node (lf 13624500363) (lf 7600842279266732589100) (lf 13624500363) (lf 13624500363)) (node (lf 26941189365777) (lf 909808497716707348) (lf 26941189365777) (lf 26941189365777)) (node (lf 138003407855819) (lf 8707628905994274553894) (lf 138003407855819) (lf 138003407855819)) (lf 3375389)) (node (node (lf 1220629) (lf 7822257255745224917044) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 945863683014803524) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7047274567) (lf 936859778536783920) (lf 7047274567) (lf 7047274567)) (lf 3162451)) (node (node (lf 14698373275) (lf 9150593980134220103758) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 8707908114877520871436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7718199347) (lf 16643981379)) (node (node (lf 3288653861) (lf 127550328922160) (lf 3288653861) (lf 3288653861)) (node (lf 102158438020455122562727954) (lf 8117513229723985657876) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 9445872513900345131228) (lf 6641602569237720039448))))) (node (node (node (node (node (lf 286725) (lf 8855211858086892765208) (lf 286725) (lf 286725)) (node (lf 7046897703) (lf 108858027065404) (lf 7046897703) (lf 7046897703)) (node (lf 119861130461395) (lf 8707908119275567382548) (lf 119861130461395) (lf 119861130461395)) (lf 1153060609204256988)) (node (node (lf 9887652990688889487364) (lf 98967589650476) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583703085) (lf 1098959682066612244) (lf 7583703085) (lf 7583703085)) (node (lf 9224371956933029609626) (lf 1044926379994775590) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408159)) (node (node (lf 46732801155093) (lf 123157382692916) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639543) (lf 1098989368880562250) (lf 8120639543) (lf 8120639543)) (node (lf 8121098345) (lf 1062963868517138480) (lf 8121098345) (lf 8121098345)) (lf 3359063)) (node (node (lf 33537050976269) (lf 9150666047623862812768) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630405) (lf 738671706776043540) (lf 1630405) (lf 1630405)) (lf 68727597867061) (lf 8264825971336519286800))) (node (node (node (lf 4630618117) (lf 131951596797976) (lf 4630618117) (lf 4630618117)) (node (lf 102266125508746) (lf 909835982755938374) (lf 102266125508746) (lf 102266125508746)) (node (lf 14832804051) (lf 828752495148138532) (lf 14832804051) (lf 14832804051)) (lf 2056431)) (node (node (lf 5301985295) (lf 116559775957036) (lf 5301985295) (lf 5301985295)) (node (lf 1482805) (lf 882796795557085222) (lf 1482805) (lf 1482805)) (node (lf 139103322218709) (lf 936842186350526506) (lf 139103322218709) (lf 139103322218709)) (lf 3359023)) (node (node (lf 1677910035) (lf 131953610063926) (lf 1677910035) (lf 1677910035)) (node (lf 32439015923739) (lf 7453151215494289850380) (lf 32439015923739) (lf 32439015923739)) (node (lf 1639371844329750572) (lf 1098976173398392882) (lf 1639371844329750572) (lf 1639371844329750572)) (lf 3211625)) (node (node (lf 86441664369572614215221262) (lf 134149546344543) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519692063694914) (lf 7748398204264028389396) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1135043461982617780) (lf 8043555114444149587984))) (node (node (node (lf 9597689991) (lf 981879282806915100) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350157) (lf 1062963868517261392) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134471) (lf 828752495416639524) (lf 14430134471) (lf 14430134471)) (lf 17248952545)) (node (node (lf 82209907429036952849072140) (lf 9150548925446248644652) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64325524299797) (lf 9127297072) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843297) (lf 1098976173398310960) (lf 1843297) (lf 1843297)) (lf 3506491)) (node (node (lf 1261025489527685140) (lf 136353267253326) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 68723570745373) (lf 8707610877302113878028) (lf 68723570745373) (lf 68723570745373)) (node (lf 110620845065368920025317422) (lf 1062963868517138492) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3277173)) (node (node (lf 10805780625) (lf 81370236190740) (lf 10805780625) (lf 10805780625)) (node (lf 131405532717199) (lf 7674647256766074994708) (lf 131405532717199) (lf 131405532717199)) (lf 16712130745) (lf 9297969740255699828752))) (node (node (node (lf 5033271307) (lf 16107044892) (lf 5033271307) (lf 5033271307)) (node (lf 61026049777679) (lf 882782501905924108) (lf 61026049777679) (lf 61026049777679)) (node (lf 2040033) (lf 7748569349845961801764) (lf 2040033) (lf 2040033)) (lf 3457297)) (node (node (lf 5570453523) (lf 116559910174766) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 1098976174741028914) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2007273) (lf 134148203708464) (lf 2007273) (lf 2007273)) (lf 3293511)) (node (node (lf 101715631349897) (lf 131956428636256) (lf 101715631349897) (lf 101715631349897)) (node (lf 680003) (lf 8707691942095406694412) (lf 680003) (lf 680003)) (node (lf 111225898279994892218925104) (lf 9003002007648207601732) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3359103)) (node (node (lf 1368103) (lf 990882084351082532) (lf 1368103) (lf 1368103)) (node (lf 14027448465) (lf 8560172037099036901396) (lf 14027448465) (lf 14027448465)) (lf 68727329366077) (lf 9298140877041540218896)))) (node (node (node (node (lf 155659) (lf 8855220865286147522584) (lf 155659) (lf 155659)) (node (lf 7046897713) (lf 127550328660028) (lf 7046897713) (lf 7046897713)) (node (lf 119861130453138) (lf 6789149506826970382372) (lf 119861130453138) (lf 119861130453138)) (lf 1007735)) (node (node (lf 774698310208405636) (lf 8855247897879028072492) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 32439284441139) (lf 828752500516913188) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057755) (lf 8560118003799113007142) (lf 68725987057755) (lf 68725987057755)) (lf 3178789)) (node (node (lf 83418980840616371454885892) (lf 8265069185507607035956) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279119897) (lf 1098993766927073362) (lf 66524279119897) (lf 66524279119897)) (node (lf 2040041) (lf 1098993765584617520) (lf 2040041) (lf 2040041)) (lf 3318163)) (node (node (lf 85837127537679366701088780) (lf 81372988039188) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1908935) (lf 8707601874500905631764) (lf 1908935) (lf 1908935)) (lf 13724936103172250681396) (lf 9663905808))) (node (node (node (lf 9463472261) (lf 8855364980474223640600) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350187) (lf 1044943972181205062) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510330785941) (lf 909817289648767012) (lf 121510330785941) (lf 121510330785941)) (lf 2105473)) (node (node (lf 13892722831) (lf 131952938975276) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299827) (lf 1044926382142717990) (lf 64325524299827) (lf 64325524299827)) (node (lf 138553499295962) (lf 1098971775351783466) (lf 138553499295962) (lf 138553499295962)) (lf 3227955)) (node (node (lf 5838921751) (lf 8855446061760190873654) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 9002677717688710758412) (lf 138001260109995) (lf 138001260109995)) (node (lf 16175177901) (lf 9003001997752602951730) (lf 16175177901) (lf 16175177901)) (lf 3260781)) (node (node (lf 1826977) (lf 801717705861644300) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 828743699055116308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7986667575) (lf 9297933711458680799248))) (node (node (node (lf 11208351879) (lf 11677319196) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723173) (lf 1062964968028889170) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798001593970114710) (lf 8707691955289546227748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3187075)) (node (node (lf 114908697059469) (lf 9150593961442522431532) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025331) (lf 114358336749616) (lf 134702591025331) (lf 134702591025331)) (node (lf 12987084341976450596896) (lf 909828284765110320) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326269)) (node (node (lf 1261038684137005076) (lf 123159530176596) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 11658900734476825231388) (lf 8707628891700623392780) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1974385) (lf 1062977062656868412) (lf 1974385) (lf 1974385)) (lf 3408249)) (node (node (lf 1843361) (lf 936830092729516052) (lf 1843361) (lf 1843361)) (node (lf 8781650092566125265038) (lf 9002812830075578630164) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9445854497302812360888) (lf 7896044212248988041232))) (node (node (node (lf 10403029131) (lf 1080980466318344220) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 1098955284020101132) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 9002947946860493013028) (lf 1794139) (lf 1794139)) (lf 3293461)) (node (node (lf 14161191059) (lf 136351119769646) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 107761266884668) (lf 135802102669491) (lf 135802102669491)) (node (lf 1941701) (lf 990899676335603760) (lf 1941701) (lf 1941701)) (lf 3342667)) (node (node (lf 3959660571) (lf 138554572243056) (lf 3959660571) (lf 3959660571)) (node (lf 178125514752004) (lf 1044912086343712780) (lf 178125514752004) (lf 178125514752004)) (node (lf 1153054011731837160) (lf 9003002015344788996178) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 286748)) (node (node (lf 88859811120685952352403462) (lf 936842187357421610) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101206673) (lf 8560199058696801173524) (lf 15101206673) (lf 15101206673)) (lf 114852675792889672658288700) (lf 9298239956233342550032)))) (node (node (node (node (lf 1204357) (lf 8855256894083166552088) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 891820484734795844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995624981) (lf 8560036937906308562980) (lf 51132995624981) (lf 51132995624981)) (lf 974943)) (node (node (lf 94567463469188) (lf 8264961094718503436332) (lf 94567463469188) (lf 94567463469188)) (node (lf 100617462112403) (lf 990882087102545956) (lf 100617462112403) (lf 100617462112403)) (node (lf 68725987057749) (lf 8560172046994641551398) (lf 68725987057749) (lf 68725987057749)) (lf 3326245)) (node (node (lf 99516071190661) (lf 9298113875234985246772) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639129) (lf 1062977064535949416) (lf 12416639129) (lf 12416639129)) (node (lf 7315742763) (lf 1062977062656868400) (lf 7315742763) (lf 7315742763)) (lf 3473761)) (node (node (lf 270359) (lf 107761267105860) (lf 270359) (lf 270359)) (node (lf 1613961) (lf 7231871355800711905300) (lf 1613961) (lf 1613961)) (lf 16980582645) (lf 1116971880478375952))) (node (node (node (lf 11074117765) (lf 8855446045267516456984) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 945866978798223434) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443482325) (lf 1062939679261065252) (lf 16443482325) (lf 16443482325)) (lf 8658034801)) (node (node (lf 13892706439) (lf 8265069181109560524844) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286629) (lf 801734201287524394) (lf 33538930286629) (lf 33538930286629)) (node (lf 794719) (lf 8707800044979138199594) (lf 794719) (lf 794719)) (lf 3359031)) (node (node (lf 12282159251) (lf 131953878499386) (lf 12282159251) (lf 12282159251)) (node (lf 137451504222362) (lf 6789140486433576091660) (lf 137451504222362) (lf 137451504222362)) (node (lf 1957999) (lf 1062950674377441336) (lf 1957999) (lf 1957999)) (lf 3285391)) (node (node (lf 999887088542466190) (lf 909804096918732812) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14631395466) (lf 936830091722620948) (lf 14631395466) (lf 14631395466)) (lf 2039929) (lf 8264925050528321617936))) (node (node (node (lf 84122371432583) (lf 12214255644) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739125925) (lf 1062977062656868447) (lf 130303739125925) (lf 130303739125925)) (node (lf 16711950551) (lf 909817289648865316) (lf 16711950551) (lf 16711950551)) (lf 3293443)) (node (node (lf 720655664502898824) (lf 9298276000423524368428) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702591025317) (lf 129751499767856) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709890896033) (lf 1062950674377408560) (lf 123709890896033) (lf 123709890896033)) (lf 3195205)) (node (node (lf 101715094462601) (lf 119861129461846) (lf 101715094462601) (lf 101715094462601)) (node (lf 1507488) (lf 891789696731316236) (lf 1507488) (lf 1507488)) (node (lf 70926084186161) (lf 8117504248913009967172) (lf 70926084186161) (lf 70926084186161)) (lf 3539321)) (node (node (lf 417827) (lf 1062930883168428052) (lf 417827) (lf 417827)) (node (lf 53331750412305) (lf 1044916484390223892) (lf 53331750412305) (lf 53331750412305)) (lf 8255135803) (lf 117657408552976))) (node (node (node (lf 13624270987) (lf 1135039055815114780) (lf 13624270987) (lf 13624270987)) (node (lf 130853629149326) (lf 801722106659618836) (lf 130853629149326) (lf 130853629149326)) (node (lf 121510733439131) (lf 9003056033251550101540) (lf 121510733439131) (lf 121510733439131)) (lf 3473689)) (node (node (lf 14161240211) (lf 9150666020136072118318) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 129751499767868) (lf 135801968320663) (lf 135801968320663)) (node (lf 1613989) (lf 936857579513495600) (lf 1613989) (lf 1613989)) (lf 3244369)) (node (node (lf 12550627475) (lf 8043744299713359953998) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 9002893890470824935436) (lf 1630279) (lf 1630279)) (lf 1153054011597586640) (lf 11677319203)) (node (node (lf 11678310534) (lf 111057050353712) (lf 11678310534) (lf 11678310534)) (node (lf 63227757764691) (lf 8560226080294565445652) (lf 63227757764691) (lf 63227757764691)) (lf 141304224719069) (lf 1008889885857382424)))) (node (node (node (node (lf 80273610948740) (lf 113259898847256) (lf 80273610948740) (lf 80273610948740)) (node (lf 102815948431499) (lf 990899676537126980) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327672045637) (lf 765702100633337892) (lf 64327672045637) (lf 64327672045637)) (lf 2105591)) (node (node (lf 3154255887) (lf 102266124582956) (lf 3154255887) (lf 3154255887)) (node (lf 102266796671155) (lf 765703205245239334) (lf 102266796671155) (lf 102266796671155)) (node (lf 12839492374438441861204) (lf 9003074048749571244070) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3162411)) (node (node (lf 954862087250813074) (lf 102266795671606) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16711622809) (lf 666609713886167052) (lf 16711622809) (lf 16711622809)) (node (lf 68726792478765) (lf 936846584397135922) (lf 68726792478765) (lf 68726792478765)) (lf 3162467)) (node (node (lf 778267) (lf 115457848500306) (lf 778267) (lf 778267)) (node (lf 15638077577) (lf 6567806583544469602324) (lf 15638077577) (lf 15638077577)) (lf 16980549845) (lf 6862963493724590800912))) (node (node (node (lf 7231862348606289805445) (lf 9298275989428408090648) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403964941) (lf 1098989367538212938) (lf 59926403964941) (lf 59926403964941)) (node (lf 1761367) (lf 8117369123332002562084) (lf 1761367) (lf 1761367)) (lf 17249050865)) (node (node (lf 26939175854093) (lf 8855392013067104190508) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864357) (lf 1062942979675488298) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843423) (lf 936846584397054000) (lf 1843423) (lf 1843423)) (lf 3522871)) (node (node (lf 14429905047) (lf 116562057658446) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860061) (lf 8707601870102859120652) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584210991) (lf 1044942872669356092) (lf 7584210991) (lf 7584210991)) (lf 3506545)) (node (node (lf 6509830173) (lf 1044912086343999500) (lf 6509830173) (lf 6509830173)) (node (lf 114912858300615) (lf 1062930883168043028) (lf 114912858300615) (lf 114912858300615)) (lf 13872496543863466164280) (lf 7822230214356251344912))) (node (node (node (lf 10268844169) (lf 14227767324) (lf 10268844169) (lf 10268844169)) (node (lf 129753983303844) (lf 747674513084563468) (lf 129753983303844) (lf 129753983303844)) (node (lf 1843413) (lf 1062939679261163556) (lf 1843413) (lf 1843413)) (lf 3326221)) (node (node (lf 1204243) (lf 100067235512366) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319124) (lf 936846588155396146) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 942183) (lf 114354578489392) (lf 942183) (lf 942183)) (lf 3342661)) (node (node (lf 10805780629) (lf 138552827412566) (lf 10805780629) (lf 10805780629)) (node (lf 17181376672) (lf 1062926485121531916) (lf 17181376672) (lf 17181376672)) (node (lf 111225898279995991999184944) (lf 8117513256112264724548) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3391869)) (node (node (lf 99517413499013) (lf 891802892548751396) (lf 99517413499013) (lf 99517413499013)) (node (lf 1513262256791076880) (lf 7453367392674450538516) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2072701) (lf 136349106503696))) (node (node (node (lf 1155085) (lf 8855220876281263800364) (lf 1155085) (lf 1155085)) (node (lf 3288719377) (lf 945837294735736852) (lf 3288719377) (lf 3288719377)) (node (lf 120410684874907) (lf 828753594659766310) (lf 120410684874907) (lf 120410684874907)) (lf 3391773)) (node (node (lf 15944596496403) (lf 113261777895476) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515577) (lf 990899679288590404) (lf 1515577) (lf 1515577)) (node (lf 6912794663) (lf 1044946171204288560) (lf 6912794663) (lf 6912794663)) (lf 3195219)) (node (node (lf 981886983751221386) (lf 9150666037728258162766) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12027736550504384708614) (lf 6125057704176870785044) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2007157) (lf 684626310076760080)) (node (node (lf 3825524773) (lf 134148203995184) (lf 3825524773) (lf 3825524773)) (node (lf 102158438020456222074355730) (lf 8560235087493820203028) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 1153060609606975724) (lf 6715389545532692463640))))))
set_option maxRecDepth 524288 in
private def p22855 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4436746978da21a5a32fc6d10cbd1ad636886b480231c3c008465d8e1e1972392c73d0e751aa639e86a88e131d4c38447238ec21d7a361c7610d851a363b4868c8caf1da432b406b8ed201aa383c7690e0d1b063b486c08d6f1da435b47218e6e1d1a386c7370e191b3639b86cc8e171d2c38546f78e961bda376c74b0dd9196e3a5865a8a8f1d6c2a346f58eb61bd2345c7590d1519363ac864c8dfb1d6437e461b8ed6186a38fc76d0c351a363b3861a8a8f1cd42a344e38e42138a345c71f09c51a2639284e28d0b1c8c27141a78d16069a33dc68d034d196634481a68caf1a140d341758cf605d2035c65900d5004632b80108ca7194c008464d8c9a004233fc1bf096e133438987610cfe05bc0c8875f0baa17bc38887690d820ad41944dd983a23762194c35106510cae1a8832a888712ec2214445897611121d4c36507510eb61b283ac874f0d941d343fd86ce0ff270fc4b70995132625b84c8824b13040924e11863638c2706c1c51c19370628c8e1e9b43072c70844db86c237020b9c35102e50dfe1b1837e898700ec6d043d1898a0f42240c4c109010f2e26283ca879313141e443cf898a0f3a227c4c3089d12262608488890b130424244838982120a243c4c1090d12fe25f84da9d0700c471d811a9d03036c02781f69cff052473ec7150ceb1d4c33a4c49989210946284e7b81de048a73cc273016a02b403046878d0e069a73bc02b06d939d60878e199c320db234dc7530d351ae63a986b89ce7152c2b74e71838e036a737c5911cdb0db4735c6dd0e9139a607083709ccf10e408f4e6583920d72731c66f0e91398602a83849cbf02d4058801e9cbb37e47264e5b977633840c38b5a9cb310442364e5782de06426afc41d1abd3586212841d1ac139560bd80a9036d394e0df871d03221a0e36986829ca3071c0b544cf896e133a727c7150ea31d4c3a84e4d896e06fc24c84ca94d33934534818b031a296a534ca81030e29a2726ca7914ca06245794d6f809600c40304d67980a359c20d8d6e86e30d84015810d1c320dc2725c63f0a6217fa724ccf51782106c6874e4781f2102a722c869093225a2721c03300960182720c45d080d38fe077840c9c7b00c408e8e3b8036018271cc04b03f10a460eb82909c6f09241298b349c6b03bc2054e338bb60cd21adc64106b533ee67d8d0107763422718c1c906b51ce604f83530a7e18ec1ed8deb0aca1a9e39c86a69c5f027c1354e2d8bb60cda715c07d044d38a631885870bdd389e7138b4f169608cc5b84b4f9af208bc5a74e2796922d4c11e8b5e9b17091c6c5436d86c20db2712c1d500ca0862711c03b023538865588ad7040a2c5a1b9c02706e5387e0ea806904311b7638786dc8cdf1c3c3374e1d806e079270dc361031237046ee8e198dbe19c636886709c2f04240c84de58c96379270ac6410c05384e32581cf06b9384605680d89c1f19041ae4e0d896e18ec1ed84cc9c17072c1ae436f86c20dba704c5e70a51381e0e680988d5b1d643564e05915a14844b54e0381f2103a173c35305cd014602880b9070938061758d929bff01cc1d94dfd87b60f543e94dfb8ed21a9a0c7c4b7099a063c6fcc7131bef1d8433f48ab908612444554df58396026605680da812b025400a80989be701cc1da4df18c8a0c641af4def8396036c02880af070903760e580dc9bdb14fc14085649bd714fc0f4826a879b131405c83cc9bd301cc1db47198e361c626f3c1cb01b5175e01a8da3003d05ce2eb8173065137960e7835e9bc703e41504de1815a377e0e580d69b9b138c6e685289bbb0ad421280e1021d0dfe27f804506fd376e2a585729bb30b1412781dc9baf176c3164dd58e5a1a426e9c7070ed219ca6e8c64f0da9373e2718dcd8e521d6438f4dcb83a2009412881dc9b93179c295409381a6024a6e3c36f1b8b14a46e1c6d90e5b1d2c39646e98bce164a32ac6550e8e164a0adc6e90eb21b520a8c15b02a206da6e0c02b084a0dca6dfc2c903b919b639b866c9b7b04b42d48dbb829a17046dcc6790e361d526dbc43b023d36d62a485729b67152c13c4db186a604ac2d582e90b8236be35b87690e9904962ec8484823f049400b811e9b5b01c40474dab85e215de02981f88ae315c431085769b5314542944da780fa0ed26d2cbdb05ae2f426d1c0eb01d206da6d0c2d503c90f362a683cc8c0f13142a683d08c0b181430e86069b3f0b4c6c34d97898a0f32003c23d000d1b9e38786e68d3f365c34f47398ed21ce2370c7590dd1193e32786e09b3b1d6434f47278dc61baa003c0070006145c10b47038caa1c0a004c009000213f41be46518ca21c9a358c6550d611b8e32886e29b3714a46ccc6e91b2f1d6439446998eb21a62350c6af0ccf1d2c35040cb819604f638b813b8e7a199a09cc139027a007a09bc13b026e007a6cac4c1015e02ac00f8403076a120a098c1330262007a6c9c05503f11d7636087690eb936466c78b4904a232b26c7c245048608b45a74d8d966a30dc11f8c1c9b17092c1188cb49b13156c2ac8d3c9b0f03b41504d858b7216326c0cd8105760adc61c4d8398520acc65e4d81984e0b1466c4d7f9afe15642a98ce29aff33942ad8d4e9a6335fc662855b1a6135fe2ac8553198535f63118d7b809e014c0db4d7984a6092411e8b489aef08f4124824f1839) (q (ReplayFast.packedGroup 6 0x12bc58b80ad01a6012c7838ea31b4e03cc0bc8488903b20fc3b2881c9de7072c0568f0f00e23c946be83131e4136566be831b0396252448f87f49afb072c1ab4949863a19141af491f923e2524787821500fe35f475b88691de6070c49c868182de0cfc3404765867e1d926becf0f00e2089c7988f0b0ca6247c4a481c3098e072c0568f0f1e4a3b441ab83131dea01c46be8875050e025c29a802f15ad35f631a807100fe0d1c6be802f0a6a2bda6bec1cb06ba35f40b681770326007c6fb804b0e2636546fa4f31923e22c2785c653123e2524785896c8d031a0475a4f2b9e56083c1048c749e5730dc1068d16923f072c48f8356951f2b14576820b151d247e4a481c3039602b479281e7042a0bfc1898f31123e072c0568f2504e23a547954f31838604ac77ccef91e393cbe33c814c923f3cbc48f833f10ad3ca638a87170ea21c9479485c09e5f215c31a849b1c3e1c443608eb5123d3cae0e580ad1e4a0c4c7958f2d802607e2795cf1f1e1d3ca630a855c9afb35f40fc49499e52252235fc4cf1e3a1afc38e4f29839618bc1ae4949839602b479281e712923c9e1898356852f04dc00f829705f13c9613c8f238c420d724a4c0ad03960d7431082791e4a364c78386451d8e3b444b88f2312920f544b74f2583960d743228ed11e493c8e0e184cf0e2a1ae47914f2587a6070c26787150d7225c4791cf1d12553c860fc8013012d175e03885d69e3f01c404b49318e7624c2743c1bf02e212447438e1e81ef0c2407b4f1d861204ac2d582e89c0b3814128824b186938165ae82451679232e63a8d1704862df2426ce0512cd211e42388cb09222132423c48f0936211a72ac5071ca93c6e09f844e9e33070c0a64f178b5216f207bc12b1e1903ce07b80f3036d3c5620184ae9e2720ac24d87f49e2314844134f0f9bc20e746d04f0d8c723abe0e18eae9e1714844584f098026006404b497d87aa251a3f1c7e3130e1fb41eb897e8fc71f8c1ed83d912f91f8e3f583d50fc53c1e2a680b9079d3c166148b53046e328a781c07104493c063ef896907b625b2340c68103253b260de83db09323b2209ec1c5027a0322047c02f011d3bbe2a68eee9dff0e2c1e84efd8336051277dc1030376064277cc14d0d7b19e435e4ef78d02064277ac9691de7126c4344dbf9c3e36fc2f74dc78c6a371a778c27903e20c82777c0b904f13bb60d080c89dd70f347158e2e9dd3006c08d4ee782f206da772c2b306513b8e0d98d968d031a04363476582de17543b281929dc3059408f467f893619fa76fc1b3090d38be05c8e2e8d4b021c32f86de802300443524edd8ca21b5a25fc64b097d3b6e6df8e1e9db306cc06d45738a6215ca766c1bf020a3b347264ebb81520362358c6530a69087e10f86b0818f02840634eb79d76086c1ae81a9035a3ada76bc1ad06b93b563838711099d1ac614d801e8ca719247054129843638b2093c129024e0a4435886529d6705bc7594ed382ee06da759c33f1d653b460e58e0e9d9f133c766ce7d029d3b2e30f86250c051cce32f87329d933ae470643bd8a8a0ef2763c64906b93b162a282689d87188413c4ec184363a540d98e2c8a8706f475f833f0a853afe24d863509993af63208e649d77086c30e8621066e06cc74a4eb98e2e04ec145809f01913ade74a8627066d3ad60b78eb38baa0caa5a6c24316993ac632485749d5f133c756ce7d02993aae11382729d531a5c36f413d827a133a753cdfb0cc10bee09b82fa9d4b126c0ce460b8bba12220cec1bf07b60a240428e0d0c161c5c0ce813b018d3a8e046808b003d3a862448487080212ca74fc5af025e11122a1c5d502de0d4424d8635037e12dc38887130d8237dc391832b065206440c985f10bde019428b857b01c2149c3948d9d0d5a1a2c10b82910b5a150c3464e9d8d5a1a2c14885ad0a761a3274dcb3b169a08b45ac4e99806a024274bc0ab01b53a5610d82768ecb17c4341c6830ec93a4e05780da9d23012c0fb4dc79b8e1332747c12d02993a261288dcb1baa14a2305c1bf1d11159e0be85dd090d15862b3860b0ac13a360df84cc9d1702b413b4e899c1a3a1e6fc81929d0b00641134e558a7a159271bc7190e7d38c62a582769c5f153413b4e1b8a8a09aa6f5c42514e919ae064866b0ac9377638186da9b8f17c46dfc7230e2536c6706813d019136561e984cc8e831b743424385870a0e8a065c3db01963832335c66b0e812d3e047876d803201822b6c5490ad91dae05080c88ed300cc0f247678c6a1d8624d8e1e8ebf10645d9475b94c22b5c11f8ab48d931b2438e475981f20a8a3a9c0a91b291d2e1b08dc6831f06fc0c74747848e2d3a39cc28b0e71132e31c84ca8e7b0a046f5473b861236c239bc4c11ca91cd61278e368e370d54717470f8056386a378c6490ae51b4e0148dbe875f00ac6ee426986aa09a210cc1d50431085e0ea821686cb0d941d744cd896e13321bcc36306f10ba61a982e883df074c0f7426b86aa09aa1d5c365075509b61aa826c83bb07440ee429383ae0a4a1b5c36106d50dee1b1837a86fb0d8c1be438186c60e021fdc36707f50ffe1b383fe877b12f41de467b8da619ea364c6d30d911afe36986be8d3b1b4c34e466b8da619aa0d3c71b034d1a0638d86808da31c6c37846698e3619a233cc71b0cf105d636881748d9f) (ReplayFast.packedGroup 6 0x1d1c7e88abe973322bc27a891d040a130c27b85010a0e3f2464f8b991c420b1c01981e50596322c64c8fdb805610942bd8e6e9f93189c31084f50bfe3f24778491d898613d427b8d411aa62f64015842506da1b54356891c91433f6c45085978b2e17fa7e1c6270c423f0a7ecc57b01c20a4a7e4c6271f9e3f2419b82eb059603d4150491d89862f641028fd9192921de43b8343068e215243bc91d068221da7eecfdd0492091c59f4fdd9672092c62f4c4385960cd2450ca9b00963a447b082711f92310c61183251142141c4514fdb8c422a6c0258f611f923bc2007c10f001e02227eccaf7009600cc71c8f6103ca0b9469282a71faf03847d64fd58c4e188470e82cb1f853f4e0d4835c9fa338e406983151c853f3e1388fcd83ee3f2e00c82249f93189c199833504e23f1e03c82249f8b09c41114ef186ba3bc414581cb0f161e7c19f87ae9f870d747b6c1a906693bc6425868111a93b3e0b38060996f0bac7b0801b054932c66588249045e32da658cd47046632c23a9c1b30ea51a261b386889c0b070c76740b5816a3bc2374c2c70dd1232e70288ca8cff0cec33f41d183a23db2779c23d1de53a961a38ea4899712dc265473d86aa1cf239dc6390e75085e11f82169edf15247b7483b867e20ea75ac42b1d693afe0df8ebe86e70d841b946d383a21b4a708c6411c213f06016836e983706a40d980d896ff306c5bf842518213efe5478209041e2a6210bc0650a2e085a7dec473076d088675582209f7700c40b1812085cf16ac1734fb980e201b413b4fb7803a005c06a80909807107c2128c029f6b3ed415882c91a553ed65fd82b3178d3ece7d98d3305922f327d9c2b305623022262c4c5015e06da380c70b0e0121c63fd810710e13ec603d847b076d3dfe0168f7e9dcf01c4113417382de0ce431c81bf0922387c38a87110e261d443608df70b8605cc15a8190898313047734f718c8a3dc27d7c6391e2d3eb62bd82909dab18e40e18ed5031d3eae16782a09f531c1c3a64e878c723a1a7d3c0ed02453e96015836d0daa1ab407082911e3a0dc2291c6d90e5a148a7d1c4390955032e0e280ca9e6b075479a468981ce15f43444edd9dba0dba7d0c01d02353e7e17581f29e17145c7854f8d849a0b147c64f9d81ce0a4a7cdc3bb1f153e661dd87290dc23d8a256c5df09593e5e0188e3b02410fe632683f90d153e561eb80a102793e4e07682a29f231b8436a836e9f1f009c044865f0dbe0dba2b1ce370ac53e3601281dc9f17011427f837c9f13070c7c3c6391c3e3e1672785c09b7b0c446de4f838caa1b6a7c0c90710a212444824f7f86da3df67548f589ef710dc2ff40a587aa209a051c0a3014a1932731ce630b253b160538ec49ef31334311ce370ac906be31181af06b93dde0768e229eeb03bc2044f738bba05f419b4f7183920c7c1af4f6f87ca0f3a6ebc63f1bad3db612886d29ed73dac15982b514e13dae53b82c915191a3e03385150d1d3da61268ac69ecf2c6454e820b15b13d9628a85530a4d3d8e03385150755389628b823f1c493d8617581f89ebf176c2ff4f5d85d60a827adc5a10bfd3c6e2d98f1a9eb300b40ee4d9b80ce14546cd83aa9eaf007404b4f5588e638fa7a9c293075e0cfc2c94f5181ce15f41fe4f4f801e0a4a344c2930d6a1a22365c6ad0d953d3673685929e971b7426d44b18962117c2574f498a2e149a7a3c017003a02427a2c5170a520cfc6e046e9883a15e437447278e4e0eaa6eac5eb1ba91b9e114825c8d0b1b9c3424f43825a3c5c7a0cdb9029139a62128e689e7f006c0fd4f3d80e208a279dc065010d3ce636e836e9e6f01f41144f358a2e1a2a6eac1dd1baa36a2348c01901211a3e34786950d221b8432e872d0756021c1ec85269e67097c04b4f3189fa0de2792c4731bd13c86034851907593c4607c82a49e1f1cb42924591821a398c2c84f0b8aaa149a779c3250a2e389275ac4471c693a5607781209b7f15ec2c84dab809607ca346c3510baa1a326cac5d50be10ef605383bc9ae7187c314856e888b16a40968444927b07241ab49318b5204b431c81c3029219cc33a86790e0e1c543aa8445099e17041bb83d30a020e8a48fc6351b7d21ce05480ab003d016e02d8057003d20ee0b785d5065112fe0e784be818f07141eb80c6907316bc40ec12f05d11a061a3833f114105b60e580ad02da3c8c13b418f825a16a4221416d8396252476880ad042a3c940f3865302da3bcc75b8e1306ba0d5c317831b0626063c4c3898910e624f441b8681125d063e4b4818f10ca24d449288250d030cfc75a8f1d0d721b120c7c8390a0e24c20b6c1cb1afa0c6c4a4891f1da205b40c786811056148440046819b2a06fc6be831b0396252448f8f0f042a01fc7688eb71e261a04415481b851a15fc17046818d0220620c7cd95037e35f418d81cb1292247c32982151e1e01fc768883d0936063c75b86811035063e6be831b03962524329891f1da220f4788880682db36540df8d7d06260c6c0e58949123e194c0568f0f00e23c94138807f1da205b441d883d0c72126c3b2881b1d2a3c820b6cd95037e072c0568f0f1e4a35f41898d930636252448f84c700fe3b4431d835d0c3a188c77982551d6e3c4c40e85071ae636ac27381b703f238e40b6801b1bea0a941e982e101fa063a6b9c2591ae6))) (q (ReplayFast.packedGroup 6 0x4342a68e6110fe1eac08688cd1d9e0c9c778c2850fb93b3e46686390f2a040c1858e049cc30434049851b0a6e15762ae8c769097188431483190b9d1eae3f688d2864f0c9c3d5479590960a143ca48cd8fd20a14466455d850e0a2c2ae87a907aa1e8a2aec2870516141c2ae87a898ef0a1c46a48b99f6622e47308c7699633ed46378b8b056a30f20a7c14f19611fb614287ec9d3b3b4429a4e85809a0f2a730c2b5059231026e9c143020621c26e7cdd3029936ee1ea855d838615726adc12b0612324c33e4b0b9616082c54a4c1782560b9a5a3c487090205e420546bf8c721afa3a7c7230e9d1afe0e186be918b18ec26748b99f662e320c1c1830ce520e62d583090b81157631d855d099d1e7e2d5812b1b75180e095863b1d5d17f61ea80f6870313fc1c0417782fa05dc206459d8c72326222bc2b11a5107b6147879e832f189c310860283071adc17440938c42382c049414f83b23dac54382b115cd04363108e0a818b189c3108f5a8127024c04a81fd018a09146c782431f9e2d1a062c62106b204343d587990a9a22e40fe820b0412212c0cb887f018a23340a78f71062e234c44c81ed0b5616fc3a686b710721164462414f8f561e642a688b9018a233440381030306234c0f6814f0c12052c6dc85be829f053c0f6c57f0bf9060e08181bd0632226409581450ce61adc41c8456818b06f405084bd07ae03144038f71062e234c0f68898818b040c06288990632234c31c8e04818b06f41a9812b028a19cc33b86750d6e195c09d871505d2031430481830999065e18d831d0626201c46988990e76384c466410d8f3215343108359050e0a2c0fe820b0c42065c0868e650412384c1438b430b5a0a2c3d48c170c763b342ce87a4821b1884732828b050e082c0fe8197041216b41438b4303760a2c3cd81030f46189c3108e130bfe1ea460b810d07aa3afc18c87150f3a19d40958144832f0c6c18e8313168623543ce873b1c261ea20a7c5c30eaa19e40a5c14f032e052a6a8c19b0321065624d8ebf1bf2065260bc5ad050e0a2c5a188d50f361ea43d181030c6e0f54702487f911e0a143e245ad850e16b23ccc7b90f321eac13f887e8cff18d433f40519cc20144139491192221f141eb891a95db083c1018c1695472bb41028aa2967f354459f47b9850e1ee2636cc6d04962cea0f6c5ab03d9015602a81f695132a241028a98967f308c1188b3e957302c455c4d51849608cc5994cb19ed62a7264fc12d025624b264cc5bd19273cbc3aa47b9850a09ec3dc427d8f1209f44074bf98aaa356a5fbcbf917ed301e5f38c0318112fe62ad8559180d2fde5fc855517ed32466e78524991718c42c385bc8093012c02482fc98eb18e40e184ce88af115c462479985020a2c3cc4c1982563aba5cccc190ab22e6260ccc750ab631b25ccc55518d52df61f78e0683db18e40f645fd8c4e18842fe4b4385161e0255cc07104e5283e73f84ce91ab0a2c3d645fd8b12161c45f85fd11a921de6d1811a908b06d406b45fd894e17f2340c1cb06bd02fe2a683f2812718840498877017e0d620f6cf85099d02fe3138621017e139c27a8c5d049207b41ae81c90352212c34088d50b3e168445f811f111e04245c646818d020d1419a82cf111d1e2e08388448e3f0f046d341ed83da02fa2d6c28b0f1507b627a84e70ab231ac1ce8a98817f189c31085ff017e16b40f6467d8b5617022d6c2490b5a23542f38c7707422a722d6c2490c4215642d685e718ee31bc1cf8a9c83db02fc62e81ed1fba18841ae81cb012916b6705810c83db07b4457432787ae22e20f6c5590736316205fc6270c4217fc05f41e39c9e133a05fc4eb09ee130c05f824b049208cc5b78d511a7e2f5c6598e1d1dce0a9c16583231a4615ec0708b43052502fe27586270c420d740d481cb017e3bc419a82cb03ca00cc58c85e7021a235205fc62106ba072c0d681a90392130c27586271aa22f5c05f884b100e1eac081827f111e2bd443f81e305960c4c71c8ecf066a3a1413940bf89d6130c5eb84f71a7e18841ae81cb0372384c29b810d09b61b5405f851d064e13ac6598fcf1926074c35684f71a7e130c5eb8361054e0b2c691857b01c21a2c0f68fac817f130c5eb80bf064f07940198af4817f284450782a7059602fc691410d85161eba05fc0e10af6145c0ea85570ab2109401583610bca178426d86d50dbe1ab474e868b0ce23eb414987110cfa16b41d7810d064e133438f812b0326069c05f87a890ef024c55c887712392ae627384f518e921de31386210bfe024c55c8b99045e2df47ee8c2300e208941438877045e308c7ee807102da023c54d4b7d845e091c2758b7d19723f547734b9981262ae45cc8c1918e9157638b87250ab930661d08a9a9733189c31085ff09d6189c3108b1700660794165835d1eda3bc25a1cf4b0d652ae66a784eb18bd24763108358812718840498358914306a40d980d68127188404985551239024e0498c5f0c4e18841028c191f9e308c11788a081271884049855b123b22bc1428e0b0fb9024e48e8555012609244574093923a2e641258233040a2ae46488aa5168631ec019807101252ae67e78cb11c4e2ae47e88e1c97331554457491d8c4e188427a85ff17322474123822f050e081443b82cb1f86322c5a38ee718f9322e1178fcf1962) (q (ReplayFast.packedGroup 6 0x33bc68a84251775335666a8ea9184d407e3cd828b111d4076313861d0add406e79e825e9ef301fc13046d19afe337a355c6d10d550446321857482170444002810a9eef18ec0df8f78831b06240c68bb09b1b09c47484c9d884a3dfa60bc203041e3272466c8cd1b190b461688f7687f30c2460b436786ce0fe27a2c23d1e89049e095812697fb2ff44624c87990e07fc61a4ea9840231fa59bccd719962d446138b371d52372a59bc36f1f82009c59b50199b860daa807c0d30ae136461d085709b1b36348078d91046e2d7a80bc8a5115a0f544574ffb9b1e3fea80ac157036d3ff66188f7f19d539b66fd873c9c93127c385c70b0db12dd620e8b749ae335c420d8c088b2b00ac2128e6d0b291d7e7fe875f1c912d065ae8201168132066408ce2a027404c5e0841f1765404e211842119e93fee6188d0504023212640cc2904023202395c6f50e5614aa2b1c63b0ac52a265448ffaa0233c6c236500f9b1a08e46c8470f8e1e2a5a806caad152e0804588470f953a2a4c52e8a710e1e2a3245fc1cb06b522d645f88bd07aa22d2729c951129e0f5449f4a899ca62a221b8c0e308360dc2805cf591d523f02804c2e305d60b82803c01b03f140162158d5095fb15e42bd8ae094ff2bf453d8a7f08322a1a57ecafd084a106c5874afd960a107457e50038aa62b5a800c035085e35427fdcad51ff62a2a7ffcad5041a2a2a7fece49083a10946764f57802e3d5a7fdc20115413fe62bc85929fef2bd4548820115490eae0ad83aa9feb2b5c545823915693fce6f488709f5f006c2064f17805610947374c6d805229ea5bccc6d048a2de41218c6c9aef30c41288b58995b3c5c6bb8cad046a30da11fcca3047e33926bcc23b1af232b278bcca319ca08e46144bfd8c76188a4a6c49112992f965fe841917c93ace5ae85b916c11d7e3af8bb88ac338dc2b045638ac613224bec21b04bd1b2675f86c91d65100e0bc8402899b1334315c97d12d9078e31c81e31f5d0ca61e083b085cf18ac1148fe700ea06da0cdc2e703360ca2474c45111d1324e0d4835e8ec304b46498f168d7718c43b0419183223aca354c6a90d753fc601780909fdf01c412f4171868a05c23b2c51b0ec9322e1618bfa8e9b1d346454807838a201a7f6c6270c42096c2ff487f8c7221fa7dacf471ed503e607c840c87030a547da8334808b01141c0469180261a427cec57b1f3909b6053826c9fd70a3c73f4fe9866e0a8a730c49b1cc13f9e03c82288b3b070c2ce4ef59dea25c2695cd2b055631ba7f2cc591a3e0acc6a44d5181de04726a3c1031aa135166a385551a89100e201848890e302bc1e54833906621c2201c487080612ca187c30f1ded374e2d485ab125921160d588449067374c08488329f9306ac7e44fe3866a08a20cac1bf03293f8624a89609fbf01bc03681b69fab01bc04b41138262044c00f4ed983523b627dac1b105f13e162d186009b5f007408e460f83860c3c307475d820a127431a8d508ba706ac7da41918eba36520b8c5d3092a05c40c8460f8b0e18e43074d8b8a42243263bcd8b1c4d21fe40385a91f091e56143887e8b5b16b43ca47ed98ee1fb229bc2870a6d19f66d7867c8227044c0b5487d8ea216fa341c09f10f906460c886831c511b2e365834c9fa3189c31086009f9f0ccc7e3cfc706693db631a81031ed93f260da80da9f6b06d406c4edb893a3b6a7d9c38b089d3bde31881bf1ded1a260eb86889c2f05bc19c8e169f5b39f470f4f6d893635427b5c03502353d6e72785be9def0d1477b4d518376387c38a87130cea37dc6a881489def126c2c3860f8c1e387a73fc83b067e05bc77b480385fe37920a3c499020a132473e81468fe700d408e46098c4e18842ff45c38386041473f8e4c821b04343fe880302121fca2dfc5c30c1216fa7a5c5cd06b123562d485c091a72354469460f8e2a1c4c3a887230b7a183c71447ef8fde1e827a0c07504493cbe4b8858912193b6e2f7868303213b3e2c5890a9d03118c4734e619db63652729c20b03fa2aba6c7cd8f18d607f464e427b9d223a02049c0930ca609ea6c7c20b040a30525a1c3a308a637ba59fc453115123366c78b3e91330fb42b8486f9e8216f242ac8eb07ae2392142c1030509201e31c84ce8fdf0f5c45240bb803a006c05d4443827e0bf213dc0930a9609ec221427d84fa1e823d1c4870f17122421384b288871e84049854b04f90a161a2819484fb09fc43d427b850a09ec3d940938126188473240938f16024c403827d088605b413d880e88870a143c4427d8c42382c049878b1026201c13e854d1c2620bc3c48807106e0f5c72987f8825f04bc221478b8c42382c14380930c4239945a140939c26024a29bc2850fdd0c9e29b832710a914de081810512290c9e083886e821b04343c58840821b040c082888a812704343cc8537021a23342a68537012613b427287a31d9e04347308ef1064d1576095867502990c9e44c832701ee234a29bc10d0f32024c27684e50f463b3c086851b0a6e15342ae4ecf8c4218a418e85ce9cc3188418983588f4704343cc87a3021a3bc44574e538682021404a83f316d9212e1eb89448f4715343d147ab9ca613323d1c7ab021a024c27284ed0c4218a473085cf05fe0a1c145879d0f521e8c095863b07aa3aba3d5c10d0f32024c27684e51096) (ReplayFast.packedGroup 6 0x154c11c84f113ca277c10989e08473293c5188a3d042711cc2238427080d000e0028003083206961fd8703033f1b6c1b54003800a00340a8819f097a12e40d284f113ca3c944f084270426277c4ff86e50c9e1bb436a83a900060dba109c4bb1d6a111c4e2842512950696002800d02a2067c24584bd097612dc10989ff034a109426d86d70dea0f742a98a4f1462111c213894a842712f425c84b70dca193c37b86ed0daa0f741b7855300060ea44f841a5897a12dc0d283dd0aa6293c4eb8eb51461069625e84b90de61bd437086d706de000c1d48239034a28dc75a8a26834b3c945158391133d067e25e84b7135613c44e0855307ba1bcc37a864f0dae27fc26d836b0832067a0a8c00d0a0200140ec84f902a2122c4e18009017a156c109802d06de1b7c34b851b0c2606640d2860d097612dc11585331eb2030c16286630e4617c44b5845512bd084e04a89ac82a300b41d3836f13861b5436f80c10c9e1b8434b89ff1f1a01ec4fb84bd097212ec5068a0708e625041c1895680f712f425c8a3e801b001400689a309ca13ac0a886d50dbe01ec3708697134a26441c4802d074e266c4cf84731e4a084c4c681d1131d08e64e68f2513a1067e4dd89a91d6a26d20a8cfc1132101ee36d870d134a2684026c41f00d50036002807b0a36003427c8033009a1044212841913aa29340b18d50809b12f425b836b0dae1bd41ee855913f9003603d84bd09760544020804d033e0dac36a86db0c9e1b8437e870d06f60e241fd806b1456289c516810b0019084e2178e3e833f0544026804109d601ec25e84bb083e109420c819f0daa193c1bd86e90d1e28aa0cfcfc106de279c4e289e5004e058c80089aa82a313ac1ff819f0daa3f041b784db004205444e2419f87fe0034018815182c60182085c42f1ea9003603d84eb097a12dc00689c509b61b5c37a83dd0ab2276a035c4b9096e280a006c07b0dc20e240cf8199034a270c7e080090dbe156434b81510186157c330823900d600b47e086df0d2e376436d870d0e4219c434c8d9d0c3212e40cf8199034a12dc0a880c30cca1984331869b0d7237ec3608df7051209a42af85210cd2271c2128595093e164c0c984df0af6043c08583f9001a0c440f782128cd30b244e3455f9f821b7c34b86d3138d0a260168dd90c26067c28b823904323b947ac415183a2271a03dc3ff0c3206640d2860d13d200b41d389c31f82002436a86df0dc21a5c32789eb09ca293c508807b13ae1b4c144855f0e7e19a4061824d142901ee25e84b9096a00c4077801f00c60ea451e807b00ee05440304a11897a12ec020804d06f628c24f5c9e91f821b5432786df0d2e12f425d89eb13aa2844020804d06f628ba508c02d074e293407780311f821b5437084bd097212d400f8063075228ec03d807702a240124f5c6190332069430686d30512157c39f86690186093450849e993d6295c27889e887ff02f41ff8041009a12f425d84b713860f7c379864f06f61ba651784eb13bd0ffe05e84bd097612dc37484250832270c1ef86f30dea193c36b836f00020ffc1bd84eb13be271475a89e48dd302f437449f194aa270451e8f25149d0fee25c84bb0af20fea4f5c4e509d627aa374c4bd096e0f7c812836a87ff00ac013802d096a27a44df89d509e203440668a57201e27f42eb8da30ab227c47518233115d04ce3748a0481bf15e425c84bb07fe0fec06f80e30822272401a801f01220474099815f0989276606089f28e0312e425d8579082a276438083fa93b312e425b85e5082a127a4e5c55913e50e9e25c84bb083215e41d3836c8d1f00b44ec89b504a228947ac8f7f0d1e104420f8425144e28b47aa89ca944b0a9c16489cb085603bc7dd49d9897212dc4ec836d0daa1b6c370870d0712289c7928a2d1407179424f49d9883e109451689cb02c640021d3cddd07f50e6603680731b2d0e2625e84b90a2a0e9a002c9a7000a28941c4839914b10e264ec86f30c9e001451289ff071228ca4ffc4bd09763cc24ecc9d9074229624ecc4b7097a280a002c00513b200ac1b784bd096e1b5c37a83dd13fe29641d089a6947f019c1d44a0387ba27fe2ad89fe800b00145128397134d27b6077801e938712f425b8fc1204a0f7a002c9ff000a27b425e84b71f82002436b86f505160f7a004c4bd096e40a2002c4bd097212ec25b803b206e270c2758a59134e27fc2ad83dd0de61bd432786e10dfa1b5c1b78003000a00241d48a33147e0134039801f01de03b45288a030afa0ffa81bc9ff0182009c25e84b707be1bd436b836e852315f414850358c820d62135c5150759029e053826a921f0f6c1ec890ea067128c25f503187b603da6dec1c11b7940be03e83b69af735ec0fd40b1803202c40fc8db29d9f16147674c71883e1064638502d92aa24042c38952a0570ed46d380b104ed40a67e0902507b9409e0dd81bd0f05409637b86d89c37029c70d50238a8a07a438d502187d2152432385748d0319143404cd580760792643c63b190d323e1c18f068e7b141c31b809f1bda1a9c39e45bb8c6e0f6c64387150e2e1d4439285bb0c2a1592643c1c507b6133a3a7c3af0af6398a355ccd5190e08341038c0c8bdb007c72f804b04f10ef60fe8209191d09ae2a283bd0d5609aa0b5c74f0bd904d609a816a9ae335c46b54ea9a026)))) (q (q (ReplayFast.packedGroup 6 0x29467c1836a8d5718942ff43bd877a1aaa527c1c507b6158a374c58719f51b9637486e48cd719141ac40a18c6e02841ec853d0516141c3354a4d85e607e2525c31d0c2528863228a20947f0bfc81a4a3b8c3a0d724fdc33f13f528de31b85071b7928ce0428b52945f19047e98e328b1704242c58eda94570cfc6ca4a258a920f22063c0c71d4e3b12303c0b90c0d288618c8358943f0c642d882f9035637c250bc3130c2528466c98eee941b12744324a07940e0b143724a07940e2e441578b82940f0ab41638c448bf318b423e840c8beb17e42fa862c90f721ec14088ae92af126c0df8dc6877b0ef4576895692f3281c0fe8978940f2d141058b30940b04ac1848f1894073b44358497792ee0d72469c26f1da6089a3f6c7ed11a527f619387f90212204a4fdc635093606424facd311a5127c677783b493db06b4310827693d727ac2ad8bf893d735642ac8d6893d30f6c33f49e59afe35124efc6411ebd276e013836e8d4b009c35249d9849237224ebc473095d275618d893c93a33c5425949cb880612ba4e2c09304f1270e1568c40935726ac608820518c526ae10581fd192d266e4cd820b03fa326a4cdcc65040a304a4bcc205167925de0d6827892e700ac1b7495d815e02a41da4957877a303c1028c4c877b082c1de4941840a323248fcfef04c521b612a8f0284330c947a78218905b089c111807504f10a1e7e082871ef9200e7dc85ec8ec700ac2108e748e9b0f5c7fd4747825a373c2224735815a09e2395ce270e8e35e2380c70104823f72380c735186e09345af46fb812615ba221c5b308851be666382b117811bde23980f8826b072409a46f388f20eda1d9d02f1c5e0eca376c479076111ee23d84aa8dd30acc16282c917851b9637282b10586349a372cbdb05562f3a34fc23d0a521a7c6e0419382de0cfc0c9469b883e0dca347c2150a363de2334c411023e3aa22c8c57901c61642326c03113d9188e41280a5814a207a30cc645063a0d6230bc09514c1184e32483588c1b176c70a460b9c5221f43b14561856a30e226fc6451c1512fe322835c896b0f6c2b08e0c83370cec0cd44a1851607a404f853f0e363a9c064449f8c76321c1ed8622889b0c2c188890a852340b47678f2e81cf039c14843ab87760eaa217c023030e0222203c5170a5106360c68b1f03162d4a200c85f12aa126c4a741d583aa019432643ab87563f021fec0e3083a0f762bc83fc86070c0c5e7841917910c0e212841b1a59066e181828f0b5617540cd874c878f19242b7419b8d6e1b040cd41b1893606fc48f417b83560d7a001c4bd000606c425c849f097611544bb400380060f4c25f849e8007127c0d880030afe185c25e81990346183425d84a108aa119c234886d12e620b4347897882f305ec0bc407780ee0ed20d8c1b1097612dc1e38959000617244b486170332068c306860a8427084c23643c78c9606c2109c38309be0f3a0daced1096506c630c8613000606c421b8288836312e430c84b70362084c3098453130506c610983d30362101c223842e8363084c0d881b3078e06d43128449090906c610983d30362189c1c183ce8363186430984b7129e084c25a83d3080212140d883dd0c5a11341e7461988aa084e10986138c2619a424f8469093e186430980030afe185c0cc81a30c1a12ec411868f820a200c43746698976218224fc613093d1996708846c8cc705f42ee83348c3312ec30c84b70c26256230cc6130976119c4ae41b5836a12d41e9862d0706113c23e83c88c1711742bf860b1049184e001857f0c2e06640d1860d096e115422e845b104a25a4305c311193105e60bc801e8abf0f241e586211dad137e0da844e893f12ec25b8958885f0f241e586271dbd101e24084830c4e3b8a1ffc17d0c150f7e05783ce87bb18a41e2844e87533b440484289896e253a134c0151b5d08e625c84b712c1069631f85fe81bf1b8c4ff400d804e3e4403d4005805e265a001c003000a13dc0068397132500361cb820b1321002600d811c800b000c27484ef14ae0f4c2b889fd096e156425d895b08aa259a001c003000a13c44ee84e5001a2882002c0090006001425e84b71446069406f86f313960f7206fc6e10dfa0e2450c80731e4a37cc1db8a1d08f6037a0d2c0031366000c5118005097a12dc0d283df0df61a5c11c84eb13ba00946ec8a048473000c25b84bd034a0f7c379864f144227fc50b8391132d069600189d882a3366c2c58dca8013000c00280091442139451184eb13ba287c2f289f3097a12dc2ac82450e560f72004c003000a287c0048a2309e22774006c20b13e5002625e84b70aa61c041ee8a1d0de61be4327870d13fe01ac50b84231d6a2722001c005001a000c00482390056054420f836b0daa069437e83fa82a329544e981510de61bd432786d713fe0dac51684191d6a292a11cc009074e0dbc0d2c6d50dae193c37a89ff02a229545278a31083e111c1094151897a12dc2a983dc801313c40a886d50c9e27fc00441519f820dac20f89e6801313c40a889df0012156c4fa415189e2054411c8c71034a279211cc02d00120e9c2ad89fa842712ec109894a82a3111c0a88213897612dc22f895882a3111c25d83911296107c4d04003801a001425e84b702a2000c01383a706de1b5436b864f0dc21bd44ff807b07ba) (q (ReplayFast.packedGroup 6 0xe404b40e795ee09c40568071005e012c06885ed0bae03cc5ec8d4b083608240738d3698470914120822d07e232d41218b710456308a632c1fd1929308e038808f15ed2d2e69c82c917a10fc60d78c23015a08ac4e284e5169635dc0d78c2304560fc42bb8df48eb31d646a448d384162bd22bbc07104e202b401780d11006234c09b857698bf19044bb4c5786ae06b44e24c239c0613946bb4b4b835e08ac5a58c1f81263a2a5a5c2411c062d2a0d7c1af0ca637541158c571fba308c6ea8c1f18af06bc62aced1191906be6ea81af1c063f720d7c4e5035d30ee1248a9a835f37540d78fdd045630ec611c22f04923c0c6114c3b9baa06bc60fcfdd0456317c1198f03183d1ee662b83bb18a906be3dc81ae96673194117824716651ee61158a0282af059c0ab8e6084630e7452e41af9c0606bc11882471baa29720d7c2311baa30ec3dc8247045e08ac599822500ea06ba118ce031baa2ce41158dd50462307c1128075003230ec0d781f71fed37566ea8e6904563c0c6ea8245045a09042728cb49cd3090c122824109ca2dc21f8c09507e23a726eacdd51aed380e11580949bab08ac781822d0482082c65947b9805e08ac3dc8ec703922d3a6bbc2430482082c5b74d4f83960362630c2c118c1329e1ce8c58991b08ac29a4c3b9afa184c3dc46f98bca17ac67345618df2158260ac0471d092de615e8c308cdf2de46bb8d06801f003c34a465d98622d641268cde801f008c337865d001d1be616486f897ab312c66881fd19192d36101820918291e1e74d807f169a30c411b8ca68eb30b245ea46e58052375234fc5eb0a551a1e28b869e8be31d642b38e02852b0b0c1628bc081f7036460d80fb10e50756165826283231b9461d8b8682f70a540bd405380a6013c0db416182c213ac6a7416195ee339410281611c7232520b0c205041632540b08c5e83030f543c34043804e15ec1b180e1084a136c6f882b5075e1b5436d81bb1cde060435687211fae0a4c2c9812b0baa18c42f881910e460754021868681cf317c07382b11a4a0bac71c40e780560db436a86ad1c720b9417580e71a4938662e5832082c3012c0198e691d2238645ec816100c202b40e588769c330bac69282e509ea354c15a8e189cd30bac69282e509ea354c15382d517b238667eb86b30dba0e5c26d8d409bbb0ad47eb43af884a38641d74c01806221da5f2cbe51bba300420f8be29bbb104c20a8be897cb2f9460246018bb6180205cc0b91edd36e631c88391b7228120d8c5d5067e06c264ec2c9193906be0d78ddc8b8b06bc2e248d3835e234a2fcc1af0bf117d60d785f49cc306bc7ef4d7b835e35ea6ebc1af1bad175e0d785d681e706bc0794da3835e368a316c1af0c5906de0d781b69cb70bfc7df8ffe90ef06bc43b4e5789c2164a053c1e9014d1a2e75684ca89ff13fc3454dc98af23722725c2551c3938fe00e82269c53004c7744e1788723eea6f8c2b51cd1046e018811a92cb0b341758320929b00ac73a48d58b261384704474f856a1d3a2d7c12d141d15ce247896b12c21254432448f891a21ac2478862891b124424d896487030e0424c894c8703218c246885e85f318fc2b9412f8b5e04ba0bdc31311aa0e0417c861d02f522fe18e88be9bbb005400c807900c2059c80a4dd98386040c24d8efd1df5373e2bd85e70a2e164c3a18d9d0d5a08626e4c02d08323d326e3c41f0bca3d326ccc4071b323c826e0cbc1175a0acc5c04dbb8c763a326d8c6411f0936be03e8224987730ec63040b7816e007a6cac31d2069360e78480d69af30f6c0e28db08d0b1a141be4d698256283a6acc5d90bfd151624e896a84db15141364c219be60ffa5a6cc21045a2d32610cc2104622cea401c05d100603626a6c5e50a5515862b08c2498f332ac1008c7898c7190c6314d2d837e34b2607c1bf181d351613f9022939f19246ed4135862e04d2001c003139d27e600189f89437000c50d499d80062672522c0031489290e0018a429403000c50049ef800627ba4f1c00313c526e600189b8948f000c5234a35800628d2520c003148129260018a489453000c514455d860a15723d5c1bf0f5534b631a8e60828f06ec0a3412783ae049a693c3451ed91e561158794850b06ec142453d8a7a36ea35dc1bb0d7501467178050969302bc6cb4235969208d459a4c9b82d201822decc75061216f438a4a0b8006282a64cc58719cd325e0e283db1d72321a649c635099d1596283856498e3168c302435f8c4206b41af4c65967208c460f4b4b845a090c5a54c638a2215b262dcd4d18b60acc6904c3b856a30ea51dc331035228ec199405b863e0c6c2d34057838e318c02b805b1d463aea631c0dd1ce202ac7514c4d837e1aea46ac6250c3e324c19a481b820a041c42845bd8b5604ac33a86b90ea205241fc85bd01fa206a315c62b12d1172646a8fa9088917162e285c90c5931060398e989827244c1ed87be961f0f6c3d04afd9b06339a2becafd15ce15f4587418d831a396a241c489090617642594c118c8639ca607c4991c2d2fee2ed8e4a97f319042ff4bcf8c6e141c2e04bc98c4a18025e1cd7d01212e0e0e28eb896bf2fec20c8be0941f070c50747419cee13f43a04b4583923b1a598c53f1eed2bb673e84ca94b30cfc72b46a1864a0a4c3508dc094af0eec4ed815b1ec5) (ReplayFast.packedGroup 6 0x30fe42888fb121a0cfc61f491b977a30d41588cc29207246c481812d102130fe428890712ae243233fc8b3115a221c421867f113d30ee1578dce985f362c44343af80560eba3a7c4250e9d2d060218cac822f18dc08b45ad84aa16b23b3c1bf0ecd18063208600885b11cc2168a5d876e0074206494d8c6e3ca22c5c3450b15164620e85908e9b18dc72a408f9efe25340708c2480d330bc329876d011e384c329876d07423ac42a483b5185e024c2a5822514ba36442788237072201a211bc8ad0f421d3445240698f0e01a45a0823718f109f6021827c985f14bc6c848e391e2213c19f88e280d330b46068069185d2cf61648b3d1779308e48688fb120e34b4428485584fe21521d5cc2716a2332c6668cd11942333c03283aa983f0b0c1628bd28edb00543b64b4f805e2d3a60ec94f127e0f5c3ea4c1396a233446658ccd19ae295c667406980d230725ecccf518560b245d94171837605c2548c2c5055e30fa469cac711a62a4237ac94f1042217c6938954882f105c37a8d6297ab00640fb4b93841634ea5bdc5ab1f112dce412881910561b243fa4aa395462b124a0cd3b128233425b8cd19187208046444b6f8c0a2db66ac84aa849705e400f84af04952dae43489710cfe24e25b4cb3b15a5175e6b385d71abe2f925b3c4c716cd1e2e3c584ae96cf100424b849910d51af678e86bd1409158607e856096cb0cfc6964b4d8a9607d20ffcbd5169a07fa5b1c05303ed2cf61008b9296772ab40fe8a96915322c445688011daa22a22c4c6390b123d6c7264b398bb218b2599ca9120162bba591cae915ea08345484af19fd20bf2254d0190a4d11e623c84a895733b74284449383d2386a1c0c38112c2253c2498864951f396c5474a5d8a963a420ffcc31190a07fc668472795f22bbc53c8fdb15b5044e728811319a914667e3822280d3146403483bb0e4e3e6a50ac1e5002a0ed2509c0431942335c11e8cc88e572d4466b8253199108fe3958043047e389a4fec0431fe9044e0e381131ca127ae0218b5d04a6345a4e2cbb10592339a32ecfbd0ebd08ee021865c846b010c4e28235049a08ec60e4235808608d24e2c0431e092626021870118522d4c1288ce4875714641d5475b80861d6a48dc90b10223c3448347c18f82161c3f2407980f2089a416c0591d2d1fc631b85c0822f18e431889888227045c08947ed8c7e15ba3f5ce61012d050600c814082e3040c0b84247848e242a3f4cf3f05411f4606a80cf036d013e02781f88f973bbc1f947b9896612bc21383fe8f3300fc00f47979e5a0792193c40f064d1e56626855d0e291bd62108be48baf2f942128d668b5b00dc6d6441b883610945bd458181e6102a29bcb25165e1064594451f8f2e1f443f586c90fe10f860bc8486850f2e6414389ea864f10f42364141803a050213ccdfd0f85092e079843c84931f2c3c486bf0fd1091e40989191daa246a122c32713fa2082119ce63021d039e0aa815f036d010e073822b008638743b484f1048d010e07384eb0085058618e8d7c8087010c0b080e7045608cc63b8093044608941e380790f3235f40e582cb048a0d72119c4f101cd08be1ab8359035a3b0a021c22b01ce010c62b82cb012609e413a897703660914416416184560254073822b09e200dc2758043049621b46be822f07c2039c1028161046632ca117c22f049231f41028cb88497024c13c8275015a36b2123c24715ee092c53241af835e2db21f0cc7b04663252021c0e709d6010a123c249048e29b2122c61d066906be0608af080870f84073822b008613c47e68c7680870f840d780e70086152c27883c68087039c11585ad008640d449e85371c860d1c27882450a3e0d1c1258af68a3f083c5b7404381ce08ac2788c77008614dc320835d0352147c0f28013002a3d8451782268a3f0b2c1898e33044e00640fc40438bae039c115804303ca1e5400984f503f228843f6858716e6092c6a940438bae039c11584c309ee0b5c165831d06261fb46c9851f04962f646a08a13142a354c6928d430312010a28fcb6f16e22da45918b7316c62dac28f8361084a16040eb87408baf039c1248247068e14dc75e8e4314d915de31f80c50add0fc681a8534848b0914124824716cd0f860d78e02848b2d941258d36845b114c2238483095506be07384eb035e08b40e581f700b22284029422d835e039c1158e1d1afa0c4c0fa41af835e0e7411580e71bc200dc0498fb9012d06be0d78e91045908c61898d7c845b039c27b81af00aa0e8a0d7c0ad1a9e08ac60f822b01ce00dc78f40e7845608b404a8653035e039c5488231035e039c61d4243871e3c1a118cc550461090660989148463380c11641af845a08ac12181af045608c412080ad1389090611681af04622ae41204231845a06bc11582310aee06bc118822b183d08c6118822c8487034c04a42418456023a118c02f0096018449e831703f108b612080e70462039c123822c848309046d081ae8483039c7ee84e50482091c0738a5d073a0904123897901ce2ccc0d782710482091c59e8b3b1d62156c778424181ce08b654883a101ce2a440738fdd045a13bc629422d81ce31745998b39194e156c06089db0dae1bd41f083b90722369c3dc40e7848209141f88c65035e308c1228241045a0fc465a824316e201c411580e71a82))) (q (ReplayFast.packedGroup 6 0x46c6f2802500d2074c340823b889a188a0e9c04105fe0e4408d8de5004a01a413c830b0c45046e1e5835f07910106012839702362d646758cfd19a2009c1b780670dbe197c02080bd1b42353c04380a904561da4112878680830e5c6758b59004e34141b786d50dc2193c67e8067072233dc27e8c65047600cc2788e4300c2341c64280410a2a09ac0e9837f06ce11bc21f840f1a0508ee1cb81db804a30c411d83ab0642118c2e58f9703b627121d5cc311ff635bc1758bb7056232fa08dc3970722046c24783ab1c260e440e58871004a01a43118ed1097e18ae47f862b0a0e259c4a2896f0dd2193631c81c30a0e15fc3b0895b08a632347668cac891f046c6be8e130236072c25f80250642244407e802509e2046c6a780a91b42017402c839110e201a43268f1b08da10ec21c86230c5623fc3a98ed1091e3a442c38b70891f045c4b5848f1335244601284f1023601a41c888710c5623fc276887118fa141c4a28cfb0b0e3b444b748ff91fe24241ea890682370e5c1c8811b18260eac7098c650722009403488dd0abe34b246ec39708c6116c2e58fbb192a102c3af43ab99e22d7467f8cf914ae345a08dc391072e009403484f1023637946138b51199e33341d58ccb13b60eec36a864f1f1631fc6b78d8d175e0f2446e8278823700942788c65072e01a408d846708c6116c2e58fbb1939243e1638c3884f324444878278823731ac6328025023531ae7098025072201a42af8b370c4634b467f8cf9177a0eec081885c987b083c1048c6a93570abc1628c3c9337052c0e18fac8d4b010c4d5899b12f2019c35289da96f32de45db4c9d992a312c59b4c7d9a8630d2625c75f1c8e28425c9c91b18f927166758c311a1232745db48dd8586332243dc04310f51ec64e28c288f132e4c62547858f0a09fc14588dc8f0b1f1414087b083031e240c087849913010c6504b3d92120a2c3de4201966e080459e8c889a97221c18588009a872ef41648d1899071e0c41383db10492cde48487bd07b6241a508c5611b8121566038c03084235d23e5c1ad06ad1ed64f88c768ba71ed442a87dc85f7198c81742878cc628bc257422192ba353a07dca111e0d03666aa84151ab900961cb80fb1afa0364019802507220e7407d8de500d21db4721806105f619ac0238359045e18843e540d9804a010c1ce83a101b20a9c0348263050e22ba012c02503c203ec33580fb1afa009401980fb1c860184110835906ae08bc30e81a91f960cda110c0fb004a00cc3b68e4305f603646f28069044208fc6a142fb85f6187c1ac4025854e036407d839107420e7401285b704c6174a314ce2f1c56181a012cb370c52354c6a58c8316aa00946154c83805a320a6a5cd4b06de1b5c328820d0a1213f46164d538c5219bc2a98f2a9a970834615474f96ba2ef468c8cc319e2061c2f3874e87b31f6c4a183d912cd03ee18e80fa961f22bc58788ac8cdf19bc69c4c77a05e198c79b45fd98aa20044218c77020a2ef207dc5fd01f5207640e89e481f703ec02180690626384c6a1cc55116220044568db9112503ee1cb80fa90e721cc6a742218eda018402382209973141c46040fb81f617f606c81e104c508de6738bb1084a336a07dc0690626384c1ce85d30066130c16580fb0626174c01982cb1c7208dc1d084f5098617f406c8d4a846f05b43b68c651cbe08da2e9c3a101b20a9c0348d42846f32e475540fb9da2306c2e981cb1a9e131407d823710e5352e034876d18aa089411f4d439312350a6a4cc37201633ca6a1cc550c5134ee6d788cc99431e8414588ae8c53232c63e404998ca1db403085ed0c5201224e8ccd9175e109466540d981b227443354c9f8c0e0fca64ac94f0faa0f6c4a849d1863a036211dc23b1a71207614088e281b313c406c47b7992a337a2fec7b719c508de4e8818d10ae219c43487f510ba17f443240d9846e072c0b6881d1c1618741ce8c1b01b202a4373833505320174439481d846e3b4465047cb879e34ea11bc4f10f9608dc27682e2846f207412e87cb06b2187c3b680311ade0bec11b481d80d21f2c1f847b796ba2ef40c38c9e8b83374c70f87150cea1ae43a887b70b82205c41a82051039327e6788cc31a320ebc5de47b7993e3c623dac28105161ed41ea87b69a832d540118bb29a7330c48058cea99733f0c2f64c83804e2cd2640c6411dad1f2e1898cb9046f13c4709823700d2139471c8c811a721f2c7fd4c819e0225e406087c90f061f6c62b8db8846f01a43b6823704560a9c03484e509de31f471c8391073a3fec7808d2d1e0e141c641892711da402c0f48c0c846f08942728e391dde0fcc11b823b1a5a32045ae824d186932e6189806909e232e269dcd391e02188c6968d370f9236e43ed4d399a6e1f243c187df01ee1f6a69bc27f051623b264acb59176e061c64a4d2d9e02315c283894507ae259a65cc25d1c2608d43d08893115a22bc4589031100132d6433885d07aa2192659cd6b08463592656c8670a0e21a2653cc292016336a650c0690a6932566758cbf1a120ebc5db4c83990608046154c8d92a6141c4a84c7d99e2402c61a4c7b89663aa263cc50718ef33c47bf8c3498cb005c71d4c578fba141c3ef405180a2015262ac8af0a0e22c2034c39d00d1314e28a84a8989b313416182ab1799313669182b117ad) (q (ReplayFast.packedGroup 6 0x1222012c06100b2009406884be811f090407a4059872e023c02c8321027101660478025005e0804078839100c2194c069805901a203340458c011d4604dc0798069098206dc1b38ff31da235f470982ff08da092c27a84ed066e0a6c5fb8b990562082c4fa433791fe240a078c2010456023c012802f00c2194c069805901a203340458c011da235f47098e0b1d4604dc17f80f10c4203cc03484c106ce0edc5a4839108da10f427a8337172618ac31143ab9762339c15a8cbc866f2edc69c8cdf058630c2135c90f170108061358d7d040109ae135802504023d5c01280cd01a2034c049880306fd09ae0478025040203440668c01004a023c10080591c3a3b443588f57004a00bc0688653003e01c4730826b16820bb462a891a811f01846be808f004a018406680d100b2194c16a82d91da2368c751853509f1088618883051135023e04781399afa0182047c02500c2034c04780cd01a2016401782ff04420ef404583131c1605b47688e130c5e187c30e8ea301e604e423685a51d4601a4079808b05c2092c21e8255066e122c32983c9103a25b441383ab12cd0f26427828110cd0ef6030808f02da0dfa1d5c1bb0b810dfe329887a8443009403080cd01a2016427882211d4601a41d5422194060182047c0611afa0184768816d004a03340688059054e00bc1898dab06fe08ac0458e131c16187c30e8ea301e601a409c83bd079213d412f87b51396329c6a482211cb2023a1e4c37f004a018406880cd00b23a8c03481e105c10ef627883ab89da0b8209cc1390722113a1bfc061004a016476883131c261ac41bf84f51eae009406880590ca600bc00f87eb0282112c229875f124620844a9894f191a36e21bfc025054e3d5c0128653005e007c038826a86cf0e4478d426b968217f2110cc2b176633a43728cee811f402c5c08c330316023a030c025005e1a440304201969e0092090cda3024107fe2eb8be50846105a0edc043203d03d6410891311f2180c48a40f1826e1304257406981ea03c40db4025873a0092023c507129a31d2020c2c3056232f2012c39706fe0094721876d008e010403489f106f90096023802500d20d9a012c04104420e8402384f1004a01040ed8e911b1d076e1c8876d1e0e0ed2023c37f004a076c66881ff008e13ac1358d0483ff00940ed8cd109e230c41d0820d1a09076e3b6802519d62d64013804106de1b54327839119ee076c7218c851f160ee41da41db804a0e840ed41eb96da12ca023c02505fe19bc5bc8d6f03fd00961d08025075607ac1c8820100660184023891d079d080601283ab07223c1c74883bc83a7301c42a8cb281f7190459c4025808208840e98467004a0c64034820101f60df2012cc6503a6009403488dc83a7074c1bfc2210081074e03481d307220804783837d9a6e1f7414087b28403384c1bf41d387420eac0e981eb815e353a0e9ce13004a0e447418c65072e0c8417f804100d207ac236813f0b66074c7808c95023613d410041eb87220eac01282ff00d207ac01984f109ea018402383cf0c123c0459b829b0a0e35fc5de82c71a3107ae1c883ab1e0e009419082ff00d207ac780820189da08044658263161d080628389670c9a209a0f5c397009210441dc83911e022cdc5ec8a1118fa0db417585070a0a1b5410088ed0c9e30b460681eb06f90eae709837f1a9e02a41da804086ff01a41afc3ab07b1046e08d8ea8866b08ac69d41d3881a113a08dc4730ebd01762398408809335040158027163d010608d83a1008201246d0805d1d22305c4a0414b987a1e2202ec11b0092353c0548da100ba306c03483a10082009443d8873029613c40e9429b8302209a11dc8d9050224220a5c14b1ff5046e03483a100820e440248871004a046c2788ed105363794340862311fe08ec6c481808537046c01284f100921da402e88731a9e02a46d08c1b03a7098470582290c3a0cd426f829b064106064b3896f1a4e219a0a5cda11d21046e02483a1008236841cb8e9103a501261d08041023601240a58e43182d052e1d08c3d0081012608d83a1008201243c48e4312810126709811b18ca01a41d08041004a052c019876909e2390c27a818105160a043c187db0f6618ec75b8c19054601243e4418198ca1db44b387dd1a6e3adc2f68e79126e182410a896f0d92219a0a5c3910abe052c08d8c6500d20e8402080251ff635bc1bf832105d63fec0c0835f0516155c28d85550f061f6c702845717310dfe18c8e3886bf060414587830fb61f4c31d853d1832315c18c87c8830332244b387dd1a6e3adc0c085cb06320a746584181904e0c844b682eb100e32c438a857f0c9a21f20a5c069074201040128b3c823701a41d08041072200940a582ff1bca046c1bf820f061a0c2c3f1818108c603041458f97048a2cb20a5c069074201041c8814b1bca046c1d5835e829701a41d08041029600cc0308c150756384c1af43ab9bfa212c3ee437f8f0a0f3413c436784c632221afc96705161f6a0a5ce1300d200941d080410722157c59e8c65072e0d7c0a583191c72074a1afc3971ade074a0a5c32106be15fc3f18c891a5a188c2e985bf1d6e1d541518679029631344e18c5c86bf074c1758d2d1171074e35280c112f1010602082ff03a634146be826b841a30c472182071909074e02082ff0722) (ReplayFast.packedGroup 6 0x1edc7158834888b070c247429d8086208445e88950d7e2302125c24b053a11146308b86888b0aec15c8b908497092c60f8c51058e2e12220c4f107a2139449e82bf804a2a3a123c163004906be12381ae853b0af415b82bf17b5091e1238bc10572339a123c2bb05822ec20d7ccc919b20b1c5d7406980d20a7206cc90b120e18e40d788070e2a036438482471232204c22284411d5d133e7f0896a87a313bc00e42e785ce0f42227ce130965101605983ce803b0074193c16900490a6e02f802482ff05fc0fb425d9a1233ac6e48d0284b30304533424987060d7a10fc1fd152900762728e13003906be3e280d90f1a06bc3e141b1840a2aca0d7c1bf099d03d6569862b007f082c54b401d803a382c310803f062e03d412d82591d16061207ac01d007e0c5c1248106807f13c400e81af09be06c41908a89003a00fc12c8ed109da146c1758a3b00eb0184337403f84ba00fc6f08ddf01ea01d4055821f045109260e581c99bc222846bd41b1835e00740d8811f0ffe2d0a0d8c01d09be03d44b28a8881eb378407a41af89e20c4c00e816d030903d6705861d04ba377c45080751fc5007600e831701ea3adc278818481eb007418d84ed062e059407a83a3022f364c083c4f1151103d622e84651d7a399430e81c91ee20e2c1f983d3053e146c25980f5078613c42c0806103fe23f448b891316ca214a07ac4b30c0e2d1c72081ff020d007627684f1003901463bf85ae803b00741d180511d6e015602a8a8880a300741d185330456045c189805108a60e0c223835f023e12cc0ff80f480a32a2408b8319003a11b42088313074614cc11582ff05d6014412c80f5166e3c04198806101fa399c32681b10d0606ba0d8c73d1e2624c43e087910fca06c43e740f581ea2c2c7fe4117803a02de1d18d9315110076278801d07e602dc75b81170706114c78d8a8905d607dc3318fae822f02dc75b801d15120c6418982eb03ee198c143801b1c520c9a05bca89016e07dc22780190dcd02de00e82eb0a660c6418983f3045638bc2a680b504b2087405b838308a63c6c425811f080a1e6205bc3f31c5e08541e9851b05fe02dc08b828b158e0cc4340411785361a0459940b78f76018407e855f0c9a1cf43ac8f12803b02dc278845b0642092422983f3003a002413481f91d32045a05bc3f30a660bfc05b832108c612cc77084f10a3e01846f181ff0de9147e0478ea903fe1e1420590071ddd02de05b851f04ae0b2c51d451f816e092675b818583ea2a2205bc3f3016e13c400ec2e1054a007400d8f4703f2045e77786e6816f1864236841107e60f4c29982ff01fa157c16a80b703ea232a05bc2a70456146c7178eef042a079c46d8117016e06f40e281c10fed02de153851f0492141c2de80b7030a1e4a08bc2a7022e237456386790bd2207246ec2a716660a2c37441178a3e045c12480d9099e1cf246dcaff1efe2a5a465c2d515111eee3e387c30f1a27ec3dd48b983ee2a2243ec90b01b22422439c0fb094a1caa438ca7505622b0a42cc20b152521566768cf5082a33ba425ce2f205e181a41fc02b14e10cc657e8331184a0abc61c48358716327a40ecc39201633d2404c2eb053d200e156804118491ffe7b58fb501d203ac3e8470f84161c3a3f7c421083e36923f1ceff07e51f4e1688e2301d20bf23dfca7515922b0c1d78ad88f6b12bc56947899cbe09da374c96f10ce0cfc49b468386621a0a2decc5d1efe34fa2d7c86b0676216a05bc0b70b5e1ba46b4883f09361fea2d7c789038616bc63a85bd01b224b23c4c48f099e21fc06c8834878b0f141d1477f868a0ce449d47599c0a02de08b86350c76262a059c0b3016d19be3408c2281eb03d47c9866e8e7b1f6c4b3882512b228dc4b4472b8c3e2f22250c1c1094117b67d885ec8cdf19bc7f246e990b224cc19f89208c5718ac54c46e5927221a419f89708d633ec40db46a5826e0bf2198c2ab058a2b9a0bbc01b1ec103e67b980f902ee0cc2078c5071bd90366283894c8013004c00440d181e2034406c42419042244c46d8241122a1efc5c18c748c9b193462d4683953a0abc5464681921a214419f88fa8cf325c4495882b12de1f84818896a8cdf26ac695464d952231cc1558d2e862b0c54012410791ce1f5449189530e7a254207ac0f5020e31bc1638b8a8c57402c58046238b4a149a29bcd711ac22ffc20c8be6865f0cbc71f82a4883714dc20d8b7516ed15b61f2856c8c072d9c506896a835f06bc2fec0c114c917e622485f88bdb0f0c0db45d78ed61a0c06445d399ce33942f28ce08b8301f43da45a59b860dba226c44d10220c34414455f887212ca2abc6391f2914f63dc82228a471fbc456448f838a06fc3bf44578a460dba227c69103ed105e73080908413082454a417f803605fa207c85f010a1f52204c30710290f6603482a08403010c39541399b0204e41008ce686030c34180889a879b229463a8e370e9908861108809060e1ffa182c305125105fe00c817f00a50f2e0218cf319b6094c5aa43bd95ae2a2c1288a60814307040504367889a202418687fc866f02b47a0424b9696311a100c2bf1851064603482a2827336046644109886e12ca083c2c5191503d63ac8c5881e3355c8058c6881a3402c633841918dd033608481070fe901865038190804b0e84012405982f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac20dcc1b915ad0a1e14e8ae280d30cb403442758a52370c26d423f9e56335c69e820b189d08b64b4874d1285088e423822c8357338468a8d1319820a7465440b19a2e1d3c67140a785de375a02ac0b1014e119423180550736013c0d58cd509f106ae1cd804f0c9239cc6b983211f6a38a413181f70fa5061630486f080ab0154058c04f0a1a15c202ac04f0c9201541cd901d0bfd015605880950736013c058839d08c6119422983e507da0f4c05386491ce61bec17f818507ea109c45489030356088c2f885670ae60152111c3b5066a00540f241ab84461d6a0c2c43d0c9239cc80e8ec703521e2c1da80150032079445c40b18736013c27c80a708ca118c190839b0c92013c7398d73203a02c412a8f470d223b1c0fb81a903562bc2058c04f07360f1c30486491ce6118c232845307da0f4c05382ff047e0ca42b984af087a0fd42f880b11206061413f8054847f013c1cd83c70c1240741f6823f1ee605f438f87a2847f013c1cd83c70c121924739901d07da08fc38f8fe70f4508fe0278260830b213c47788f11dee23aa0a7c4451f0d029e28680a7009e15c2068d027088a2192053c04f0736029c1ce80d0814f061404a8313009e0e6c80e857705960b541ce83e507da0f4c0c283c71d8e024c2a581a91f9e146411f814f074a2b1c4718893014e22920a7c78b029d089e5648a9303fa2a9a0dccab5158e2b6414e8ac2831b009c52d4185809e06141ce8d90830b143402781e101a30344544414f831a1efa08bc859160104565888205155903461e38313169902de1558bac80832ec40208c2881631f5c3c187db1daa1f7a02acbbb19820ad468a404f80aa173402a85cb00aa11ac012804e811f107c2098d0e809f013c1d180550632045a027c05501620fc413a804f08c60e7423385c7063213c404a80b70c02047c17f80d10cd2023c14f814e81a30a7c06840b789e20fcc54485f50a9a07d2058c115009f14b41f6805507e2118c32185c70ad218b4278802506320614058804f044e06e414385dd0702123405b4185863213c4012818484eb0c7402a404f9c62013c13a423585b236da02ac4ed008e0c9c02a41db912222344208b6511090156272805480eb076c68a405580ea3ac42a584f100a904561f8853480eb0fc404a807481eb010c46d407580ea13b402340d18086053c38781d3111501d629683f10a6a13c41ce839b07a60fb41f2856b0ad201d205bc0b701e901d61c283f10a363b1c5a281ad022a13b419080d112ee40ac71882eb00ea159c2468573091e02de0218ad280eb089c05b807481a30c8427680d1151207dc1758019044a28ea068c223046a2a240fb88091c52018406880f4822b3b1c0d68b45070a0fc4189818512ee40ac71880b1044e159c27682a7081e259424780430229103e2b982a705c206e42da8453089207fc2478043081e2d6a1c2c4ed07e2146c7638b45035206b42af83851b6640ac3dc878b196e17441708061187d0e161c283210a3e1bb431682f31511147e3dc853d046a19fa104cacf04122baa106c46b0049052e0a58d051862083466844cf84fe2362247c4af091d0fc627683f08993057401a8153082d1256354826c891f15cc07a448d8ae619321f8c52f07e2011a220cd0b083234521f8c52f07e10ffe1058a7087e30f443354357920e240424b890c865f1234267429d847a30ea14cc3451bb109a61b1868484bb06a443b424986c61d02120c63d0b2d08b646888c9092a21220edccef17760ebc660411986b227b41ab405580aa0e8a08ac1151ed2298208acc29185630e46198c250bd2107c2bd8a5081a32244420849b111902de00a8fa0808f011c22085351c22384c05b84ef088213942788241008e14d408a846d012a09a471e83a305320924068829d0f0e180411340d189de38f41d18eb509e20a9c06884ef1c7a0e8c29a86411fa608b2068c0d1114d045605b84ef088213c412080470a6a046408a842b08723f440ed8c89065e0a9c29a85df04b9076e02384410a6a02dc21c8fd110e6180404a8453082213bc27883b71c561db411a82a703b50926124846c84bb0974618432f86be02cc6cb429d9d6a025421c8fa304d211b414c83ff0706089c1af8786853309a4236838307690906709838b073a110427280b709e20fcc29a8047206a0b34189811b0309076e46d88ab0e79046e42586630c5102de70984f109de011c27281db02360c4c01280b68237011c170844109ca076c29a83d3073a0e2c1f982410c820c4c197846d07e215344258eef0c52181c0f382990bf2046c53f829c8237025408d88a7081e29821f8c04709ca0e740ed838586260612197c4530b6a06e42a6818484830fcc1ce804709ca076c1898e2f030906e6197862c81b316e42ca4047888214d475e8441008e13940ed83210a6a047c22f8e831c5219042778e6708a61cac30080d91f260d740d582fd037207da0edc44107e106e6314838b1dd503661f98384808f11040238ebd0a69011e70980d90882139427880950a6a146c28f81db166e011c11a802509de19041ae903503720bfc190848f166e242c120890710fa404c264404792160d9c02340d988be110429a903505fe16bc28d845301b1123e24782eb1511036659b80d8808f1ff44468047111d16be27284f10a3f0184125832105d60094544448f945e) (q (ReplayFast.packedGroup 6 0xe6c5d244a985aa0b2c16b800709fe10442da85c1088a16bc5cf8bcd0a2e171c1ca84a88b8f15641cd8bc68b830b2c2da841109fe0b5c16a80070b8211162228bac895312a45e245c185960b5c16a800709fe16bc15385550b7a0c9c53b45bd8822179c2bd85930e8a1cb429545b584aa0bec77344ff864e16d21b1c36309fd16d616a8a788b5f0b54021832714e91596577823d157515365428ae516360ebc581452381ee2382246c6370ac9111614e8b9c88830bac7d54431a02e194c29144178122247c04a411d858e03842bd86a081d300d420b811d01d603a47a34417806a105a13dc54d04f50f5632383d487a30f9463141318ca604c2137c6530262098a12bc575015615ba01ec03d086239ea0b3c67d07f104c6768853507a235f2003c007150d02f62468444800f001c5c883a11812082c5e0408988820222003cbc1074230240038769004a083c18d8bd2800f001c1cb8be8800f2f0402183a1181202f460585550262110412a8bdb1756001c7a4413197820e8460480bd18161554021803306de188c36c85170a2a1cb45d58bf10a56083c102807d004a2f4c5cd8bdb0262059c2f58e91180a09bc35840bd9782010c12b825b17562cbc220836f0dbe197c79d80bd07e1001e3948d9d000e08141328e911735165e12b811881eb15ac04a40698ba603d4034456b83c2159a2b4cd250bca34822b3cfb502ca24f2147c28f15b5047621c811c85fb1a9417e808d1089157e0c587628a9b02b41bf453d9c8e340a297ce5d181d147e574820f15e91466348826289db11544324417807e057c0aa841681b3179c06c44e9885638d218ac3151c71129e018816320090a5614a8c45198e129c1058d32894f0e84573408986de022436c429589d634cc14a8d1d041e331a247c93d0049123632983f0890f11cc8174295864e2b9a0abc1570ed9022603286670cb61cb47128089067e101a0d8c1b1163109ae3d8829504d5120e3298395009d11262ea833f12ad11163298094869b3bcc19286a30d9a0d320c6c18d06dd11060158027165d10f630487ec881f3d6c63a440b8c3e1aaa201ced107e10fae27a8604814320844a8893f12a602843ea43e98e160db2047c855011e1102074c0e90fa10f865728adb0bce2b9a0bbc1771eb90156329805487ab0fa46da43cd87e2098a02dc05b159d04f60d0813c846715ec070823286ff00fc01280da86af070c5768148866b00fc01280dc84bb10ac74a40cf807e033c12e87d0849300fc32988b1115e20044569017079907260e581ab85363a4a0a0c6491ce5045680e824081630ad47ec40ab8726013a03acfb308d901be7688075062602ac0b681cb09ee0b2c1f7865306ba187403788a118860dfc05883e1158d01be0fa84f7007e3d5c01b886d012e1fac039806f02823a842b984af08a610340ff8335035502ae03a831302da072c05481f3151102a60558d8280eb0fbc12483930626382c30e86410396377c13181c903aa098405480ab03be170400f8403139615cc08a8a6900e9092617f831302da3b441c984f90596095451d838b04910cd625984010229092612a83ef049212cc19a8ea9080206aa19ac65306ae12cc5778af30fde1002124c65308220f54124833507c31b9428386e88493338c66e8aef1762339c65e8ce51946075c2bd851704910f561ea865306ad0f560fa83a595ea0814552435791c60a0437442ed894e1812109c62d05e607ea0e9c2131b4d071e0e680af07d6036a0c8c2ed032206da0dac9431d8a23aa0bfc9710a4225b20acc4d11d51044e2aa8b10803b194c00e8e9c81eb17a437c8d1a80d3344c2f38d1480a30144340405f883e2fd202dc21f1551015e4f286d0807f24f4234805f022611940e3803f07260e5418b8ed11bea379c70584f7096620b402b861d12ba07cc2018381201900fe234805f022611940e3803f00b601a418b80dd1bea379c70584eb03ea0234416895d0c3a0f841c08b6880d3117401f805f1bde0e8a02dc46908ca06d201fc31b0ca6044c00e80f504be056413187d1019e05940e383171da2016c034806108d211941ab84b30736017c01f40f580b60c6c1f3839b0ca6044c00e816508ba11a402f8465038e03d406782551be6160418b8ed11c160f64259861d0c420ccc0ff84811d1610040d5817f022903d61f3839b0ca6044c00e846b08d2017c23281c7114209846d383171da2072470584b30c3a121c1488381074900fe569803f03a603d208bc11715910e9608a8d14870b393c3f8405b88ca3b4402d4335995634646618cf11a2e2ef4212829c85df145c13a411380be11ac6be8113038e056417780370fd50bbe0e3833501b602bc04c816508ca194c1c2831b074a13a4234845d10f6139c17788b513890e9619a8ed9038e02641d242ef89ce312c80982ee870b071c19a8ed901320e141d2c3171af62a221c2c1c701b602642728f4113f90cd608983350636387219ac113062e0e6c78481f91511044e235846901ba0e6c0e380d7015602a4422833502262a3a19ac31b02ca194c06e839b038e035c05688a108ca0cd427b81e509ea005c22e840b12ba120c255838103fe21ec6468d10866b071c18b81c915110cb62da862c85df0bbc4858841111e21e4446850716610646196819085df222444683d5111d0b6630f86251ef63b2a155cb17040a) (ReplayFast.packedGroup 6 0x1c846ee80a30a021e7a038c06f064e017c153810f011215ec2f3811d00e213dc533818704a6038c1a6842315762bfc243836315f501c6153805f011201bc2bd85e7023a043c1938071031613dc04b8afe823b00ac2128f4c812f069c55d8565023a3c9457d40718112179c037832700be0a9c1d784f700e22aec2b2832506fd01c612a80710b5a05b41124089821e017c03780e1064e0b2c16b82d5054e02240ab84f7006e2c14015818d03162c5404b81a71582145c4b9874b0daa1b642ef8d9d0e5a3d145838473029a275a0d3c03704aa3c7a04bc22b047a025c0388ac0831b2c140c680430f7d063615389730dbe1b3c1a4408994de061c12984f7160a022456087631f1e2c540338487160d043e02f806f01c20c9c16582d705aa0a9c2be81a7031a071c5378023030e043c33686db06e613dc58241c7864e0b5c02f806f01c20a9c0ab82930d6a1b7c27b836b1609055e037832705ae0c8c19281571581063616a82d7064e069c037805f054e179c071818c834f13dc53f418d8bce0b5c19382cb0afa01bc02f82a7053a164c3a187490d5a1b7405884db0646063427b8a66831b0c9c0ab84f71575038e0118187046501be27582cb064e13c457284f705960b5c14a818d0bce038c19384f100be0b541538add034e071c03785b70b29071e56e82950bce16b455b823d05dd069e21285e704320734531418d85960c9c56d40e385ae0b2c19380e309e20a5457281a71a46347c2b4818c834f0b2c1938ae305960b5c14a84f1064e038c57285e715be063627882d70c0a154c2b8896e81c7038c165832709ee2b720a6c0371bfe01cc0e3809081c70b2c16b829500be10942788327054e136c36a86db0dfa1c840718ae1084e2b942b8829509b61b6c3908425005605346948d3112a1053614a83e115be154c19940e381c63fe41ee85df08de12c2051c4250af6164c2f08dbf0c621ab46ee85ab1be204ac1d781bb016205bc0c6836115ea028c0a6832b0ce60c5479a40a38b560d4c09580e103ae00ac1b086c50d8e1b0c35c8751034e186c7d28839014613ec2a8851304ce151a1bfc6cb01610d8e129851500ce3824399842e8667395c22b418d884a063218ac4fb0d190c0e12981fe8433298c1298ae483ff179c46a41cd83fe138413a418d81c215ec7a9407d95f22bbc1d78ada803b0074027405f85aa017c278807c82af0954773407d864e2a1202fc2d705aa001c2d784ff0bce073402f802700fa1694295407d89d6073416b82d5000e0a9c27f85e7031a017c0ff802702ae16bc3a5836f0a2e1b6c390858f00fa141c5d4407d86d20b5c16a807d0432155429b8fbd1805086632e8ea883ff164c735837280bf0b54165805f16420b5c00384ff0b5e0a9c0ff81a5163907fe16a82cb00be2c840e68369031a055c16b800709fe179c2d7902f163e07fc20d841f08e62caa0ffc46f000e146c15385930e861d1437e872d1ea22ca42398b2b0c0a03e46a641cd89ee0b541938a7a831b0b5c16a8007059615ec0c684f71789063627085af05ae0b5400384ff0bce0b2c02f857b039a2c820abc05f05ae0b5400384ff0bce16bc16584f702ae13842bd852916422f1439880271e71055e16a805f05ae001c27f85e70b5e055c0ff818d164e2fb44ed86d90e5a14ac2ac8bb4831b07fc16a82d7000e13fc2f3805f0b5e36a439886dd064e06320ffc2d505ae001c27f85e700be13dc0ab85af164a2f7c5f08d9b07762f741c88a7a82af0b540ab832714f9055e16a84f705ae001c27f85e70b5e0b2c28a85290e52055c5e281d714f60e4418a8bdd06c62e5a0abc2d705aa001c27f85e70b5e14540ab81cd804e1d2a0abc2a705ae0b5400384ff0b5e017c1658b2103fe0e6c596405f89ee13ac02f82d705aa001c27f85e70b5e0b2c1538219039a0c0c0d28a7705363fc414d815686072e7c5d181ff1741086601b82cb04aa3f544598e331dcd07fe1b0857b03ae179c28a8da91b9a1cbc39085050b1d06962f38517080e1ca46ce86ad034907365e68bef17520c9434341a58af6086207cc281051623c40b687e080bf00dc16b82d5000e13fc2f3851b00e6111427b80f9034a18142548ea900be15644b786530121017e02f8be0834b111407c81a508e637fc0398037012212ac05781cd06fd069616585b500e61bcc19980f90606111427b82d705aa001c27f85e70b5e0a9c0ff8517053a0c943af851b0b7a2fcc2ac893b034a24da2dec00716be3e742ac8f0f0d5d07fe27b80070bce146c5d08ba708322fe44aa40f985ae0b5400383030af60b2c2da844509fe179c15380f903fe0a742c987430dfa3c945d38f5108de37a20ffc2d505ae13fc22282cb0b6a0c0c07c800703fe10642de8f25174d16f616b82d5000e07fc20c836109fe111416585b5060603e42bd81d709ee145c79282d705aa001c27f85e70b5e2ee41c58beb073614dc27e8555192107fe16a82d709fe111416585b5060603e427b82a71742145c192838b1e4a2f745f1868909fa0e6c29b40f989ee001c2f3851b0c0a12a40ff80f90b7a2e84192893a8b7b107c1ce8a808953179c4aa430385aa0b5c16585af000e13fc2f385b5173e13dc5e28007080e1cc436e84a90606107c7928bca895313dc1b58bc4888b104427f85af05ae0b5400382cb054e16d42e0844509520a742de8ba90ab2))) (q (ReplayFast.packedGroup 6 0x3adc1e981b112162dac22f8968820f03ac0048115007e00940c6846708c60654083816d023d041e2598009020e219442f8b67150205b440d41078966041c540840116ce15120cac03f001220ac3fa88251bea05b46f08eb707a60334028807f0329041e004816d020d06360758115007e00942338181807e002402188b31002210c4568df502da37841e9888700fe0a1208ac115001206047b88eb70c320634145896f104e219c49b8909038206ec24e849b12a211844b341bb9ee2209c0818feb1cfe06ec493418d9ee21f743f087830f1e1f343de8633204e17540b781030b161f540c68feb1cfe1f240ddc28d143d063624d84610fb5060608a800907e2304208ac043012622cc6448eb107a6210c0218f711002384c4568ebf0e2a1c4c33a8df71496221c6a5829881d703ac08a863f0a5a15ba08ac0eb001203e47688f71004a3224760861914420a7c0c0828b10ce24dc4848115124d06063e687bd0f1e1f2408ac339051d03ae004854b01d603e64b6828b1da21f7a075c0930806189c1204009801206040dd853101f203ac285811481f306040dd903505fe384c0f780090a6207340c6863903ae15dc2b880f907a6040c70241bb8376002432987e104fe23c20ebc50d00110736004865303ad06ee0ff81bb0012194c0c681cd0f1e0c2c69341cd837607341a281ff0936063430780eb061609fc3ae8e8083ff07fc23381ee83ff07bc00481bb054e177c5a28653089a03ac318858703fe1e0c101c78f204e040c0d88f4308a21f5a0ffc1bb01d6161c3188009168a0a9c22681ef0bbe063413f81c1109e1d8447481b083df002432981ee837706ec00486531c2607be3ed827f11d506ee0048b450ca6131c07c8a1701a21864075818d0376157438a86bb03af1e3c0e6c27f109d06ee00486530f9209fc46f418d80122d14329880d04fe1e0a0c0c0090ca609f207cc0090ca6133c3de40eb8012194c3ef827f11dd00261be83c9007e0734768800901f203ac0c6830b050206020c6c8eb061e137c47741819da20602075c0eb11e103e60048ed1007e073411d86191afa0bfc189818d01f225ba0c6c18d050223ac47788df0936141c5bd418d837625b4493879512cd002622f800881d70a044b7400990f60f24004803f1da2137c6be826f00be06c2004c3c9007e3b4443d808d09be35f47058e130c5e1874259818d03620c4c02f800901d6139c0b3c1f5001503ae01f8d7d039a009402f831305fe384c025828d03ea002c59d85011c8a12740b3892a801300fc01280090fe603ac6a881f3090a0e0459d41cd904e0a0440641b1823e0334087418d91ce0a044a8410f8522169c00340cd820e20840668810820f040c082890081c7047c0c640979e6e0b9a043c45d1c8d002e0058025127a0c9c005c1d7001608cc071809700862a241d281071c420dcc36d86d90e421cb410c825c8017038c04b823303ae2a2455782031546002c27882aa80170e94557825d06e61b6439686db0e421b7c32f86d50d32017c013804303fe043c4ec8e09055e2a0c145828109ba2b8c043800b1b0e0b940f7410f858e179c0e640e38466075c54480e3155e080c551810f04ce2a0a087c05f007613d40d88419038e2c32071c23303ae2a2410782051546017c1338a73007613d40d88419038e2aaa04bc23303ae2a2404b80e3021e099e212825d89ea06c2071c233012e10440eb8a89155e29ac1018aa300be13d40d880e3084a2a0a119c1d7151208cc10284f7154d08ce54484f71601025e0eb8a89074a08cc0878aaf14d62a0c10184f109ea2a8c71081b100be392c04b82871579043e0eb8a89041e08145518a5f14e6017c66a856b012e022c087423383ae010c5448233155e29ac10184f11546388427a805f0362392c2f382ef157908ce0eb80431512083c1028e771546297c36c805f09e21cb47258e211e162a7a10cc5e71c1214ac27085070b19075e54481d7040f13d456c41d7820e2b5c544857f03ae29d4103803714c213dc564842506e61b6c36c87210e5a2b1c1638302840f2a245508ad5040e2a8c02f84f715920794278822b15ae08645308255156a2b1c2f382ee84332a245508ad5040e2a8c02f84f115ae079411584f7159210941b986db0db21c843968ac7058e07fa0ebca8915422b541038aa300be13dc5648ad919aa00ec278821915ae08cc53083730db61b64390872d03ae08ac56a8579158e179c2c685070a5508ce2788cd504aa025c0dc4219959210640ebcad1038f059412e417780be05da071c0f5007e047a025c0e305c100ce0e38bd700662e1c1058bb0806729e40eb804b031a00cc5e881c717ae083c5d841d797622e540e3820517ad071e1d08a78831b00fc0128a7882af2e3c5c085551719053648f8ff104c5043e01f84df1c160c8430f82fc817f08ac05f8e1d00be1f2a071c05f05bd02fe1158337168102c62a580be814709bc1e640338066326a04bc567007e0b42044c39b139d01f617d8e2a80e3024c745887a80df072c13d405f80de0c9c278805f05ae01c458d8af700fa2afc19280b10d661b7426d84f7160501f6278832700e22bdc02f82cb05ae0b5403e84f70a9901f60c381a714d901c627b82d7064e01c457c806f0af6265402f82cb05aa0a9c17f8aef00fa1c9c26d8df1023a1b5436f86db0dae06ec2f186ad0ce2) (q (ReplayFast.packedGroup 6 0x134520842700fe12e425d84b706d2136c21281790daa1b6c23986f70c9e1ab43908981130628042238459056a37746df8a29008a20c202ec00d021e0004523804d1482109c03f84bd0972000c077803b1416094c2f38d9b146a11cc37b805d1402111c15781a513de369c2028f070a92182447989f9066a261414187e6807b12f47b186ef0d2e013452081d11b9600f4001404d809a066c50d404d804e0e9a022c3090332068c0228ef8807b0a9c01e40479ec61bbc34b825102a1011625e84bb008900360068393026d003605e838b008e043c00680270002013451e8a31022a104420f8a5508e61344255404d801a009c1b786d50db6193c38689ff144e036c0268a2c81b712e425b847309a2258205ec39b073a268a023c0db021d000608780bd037606540b880470002036e01383a7073a267a000c4bd097626ec20c83a707f6000437f898d0dc60e341bd89b4808f02f40238171073a2632023c10f022606ec0ca8171008e036c29a85df02d604c41ce818107c608e423989a083030fcc03b845f08aa13642c040db897a12dc1f283ed1285011e0dd8195001a05c4023818101b5011e08781bb032a00340138a09008e0db436f86971f1a13c44f040478226043c0dd8195084a2734274845b1406011a0b8c171148a0e844ce41bb8726066e1cb899c832b04dc50d4191801227e20c6c0431359060602189f682f326e451a8a1b084a01ea0b9c009138d05c627889e3041627e20b5c4b9096e1a6c20f8e4880f701ec0ad8372826f0e744cb4121873a268208ac36d1ba227fa05ec0bd022704c41f840bd817a14d47688094821f29241ce89a681b712f425b865307da0f941f888b681af035c188840881af0c1441440bf985e242204bc607012d02d630a87f0815b02fc06d40999626044c5694093819a217a018c8e7039604540568031097e024a018c03f024200c401a80d681270454049829b1afa072c05680d7013200fc19080b51d4603cc1f7838b2021024e0878ed10b4e02b40e5803f0536035c6be83211c3a05ac39a82730126064409b416b839602b406b8e1d007e0bac0868043026f1584480410f9da2043a08cc0430a42158a08ac16d11cd041e0868a7481f31e3c434885d0aae2192071c29b1d05034624d81bf1d7e37e40c940c1855a0abc0034071819a038a00fc46310bd002600f893d003e03440048025018232240388de102da37d41cd8e4b151d030606080f9004a007c1cd851e8183007c0048119004a00246fa801f01f205ac068851f0182090c1af40c182d6007c0048eb7206a085407c80c116e60c4469a40f9826e03e40b5801f01a203040048d7d206a3adc083835f031a0454647833f10c2219c3c78a370fe9041e004801f023204dc07c80250412165c12a8106826f007c0688d7d191103e600f80f91afa0fc207cc009020e05c407c821b09d6097a07cc16b003e00246be80b1206a04647dc805104aa3a6407c410782d6007c068800904c6098410e821b1afa0d6481a822f0c3e01440f381df026e041c0f8829682e3009400f80090232007c12a8fbe82d7379400fc0d10012007c0b683130636017c08380251c2604dc0f38eef06be0fcc10f413781a2030409b828b0a0e1e0c39d87da826f209c35e8966803f034406085b70012010c0ca8025064205ac05681cb003e05e409b8071113e06445178e13030104de00f8179018200240b581951d6e3b4440c88fb1276216c0b9830f1269007e0ca8025001205ac6f081cb015a03042db832101a2010c457882712123b44046808b016a25bc4338137003e05c4260896282f305ac021817903363b44459419b82f2030431b8323032a0094004816b1bea0f4c6f081cb015a16dc1908ed1011a022c05a882b121a014443581371d4605cc081816f098225ac2b987aa82f303041918195004a00240b58de100fe072c6fa80ad0b6e0c8402185df02f2221c046808b016a014442881371d4613044828e8707de241a0bcc5d50182141c0ca8025001205ac6fa83d30b6e0c8417f80430b0e0cec0b981791002103c4564179801237840e580ad05fe16dc046808b026e06dc05a8179033502d60e58f230169066e2c385df0ae6182a0b9c195004a00245be816b818216dc0ca82ff01a200246448b3d1d6e06340cd87dd18ae1e0c31b8173022a161c19d85d502d6080c3ed416b8c6e103c2df855902d505ce70987db0f1e05cc29787d90faa176425285331c29066e068800919123adc0c68b3d0182065401282ff0516209c709896710ce18e4081833914f238147da85fc832b03440608009007e0c5c6448eb71d7a041c59e81150336063649b828b0f9904563f0828b12dd041e493828b0f91034630986490012152c329825709061924068800881f3139c17140eb8a2a188a068c39b1bb50306060850f01d503060758009008622c406080f910d2194c2a585311d8224e45a28c5f206a20a4068890b142e017c28c81f881a30a9c19c810300663ed427582628183010c4588009022a25c402188b100121f7c145896d1c2619245a28eb712d23bd449c886901a218d408383d301821d946ed410790d224e44b8877d0ef62dac2a140eb8012010c0758107116225c40c687df051625b42a58eb10282384c75b83d30a3625a449c844910d106360838043116203ac0048115807e00944348df502da) (ReplayFast.packedGroup 6 0x1a090c2a706410456016883e805300ac0148a92821f0e4c087839500df01bc005411180122b4a087c4f701bd03e64b783db12d503b616182c5000d039617a83d881bf00e404a809107e2247a06dc009175d029e0538a2e817300342ba40b583d21c6c30a82e881573dc4004866b063a02e405a800b0f2e02ac0618e2903f1030e14f8040815719ac2e5866b063a02d400587971b2602e417f864506ba072c0d68e131ee200940048ad90156036c14f856f01860fcc1e987971b2618a404a89890f36220c3fe88790942223a06dc00b0f2e364c7e28b4d03ea18245a086291122220c44687fd03b609e42f18c18815719ac18e80b50016364c05c864506ba072c7098f71004a00240558b4d03ea18a413c80b1159d02ae322866b063a02d400587971b2602e41ae81cb035a384c7b8802500120a7c05580c3879e030a05cc66b0b9a19ac18e800b0f2e19141ae81cb0352384c7b88025001207e400d82a10cc638cc05c87b48187044456782790b960cc205cc02504462b1c545824d0c2d026e2bd809a816b19147a5409b856a3c5a041c3ff150501762f985f70c59007e21b8054801b120c30940018012007c2db800d0ca6384c00080f9108615241f283f10de1000606d87f5003e02d4430800d0ca61e3c06f81c11d1e19cc383818f07ea19d438a867702761d1c1bb812d0b5216dc3b787710012384c43280f909963dbc05c848b013606cc42780c306aa020c02e86390b3a10540728dbd08e215e41ee850510c61c14381812502ea138c43585410001036e5a2800d803e16dc656886701be02d443085a90fe21d5438c800d0f1e28dc64380db0fe9003643380df003e02d443085a90b6e32b43f887550e3200fc3fa829b1c26219463a83d3001a32d206fc01f01be0c443fa40df803e0c344ea885081b711a443240b581b6192422a8865016a007c2db800901be1fd407c854907ca0e0c6478a25109e03b442b85b31e36114c316847d14b903b618885ab140a04ac0f4818281bf2d1406dc0db08ba1fd206dc86708aa219405a878f00c6007a05ac0b50ca6115465a83d3039102d600f865310ce00fc3fa85b70012036c22a886518ea1c543a880b50919036e01f87f5003e1cfc38c8c7509d9007e06d878f003e00fc3fa401f81b61e3c07680df098e072c00f83d3035632d200fc0ed10ce037c08788690632215c09582ff063a18ec507881b003d036e08780df01da219c31d886907b6036a087c66b10d103b630980df10d20c6442b80ed0ca61e3c0e280090a961524427885d1a8a0f5c753876a81db194c3c78869063e1fd418c885702560bfc06f8f190cea1c5433b813b038a00240768c930ed621ac42e852d07a103b6434851107a63ac206fc86508ce21a205ac8690622153c65680b481b70bfc18f83190fea306442b40d583ce002a069cf991ec902f601d82db024502de2328024811707dc005407b8ca62d343248256808b1eb43ce80450f51000e01a80031f6901b634984e10ca901ae02183bc80c70a2c1ed8639062204f4786400180021a3202ec0010cb101660008656809b000433d40418082200c05b8b80808f143421e40458c721e040e1812b061216ac02287150996122c02387af1086170c24887a50f4e17646d8879b0206052443786730afe1adc30081ed07f1011e3b38842808b0c2409586751e3100f621881c9161d0006000805913320e2c4ce4005a00200fc74c4001837606540c8800109ce13d4002864f0daa3f040264005873a0012007c2d31f4d00164ff89a2800306441c98000800702440a9815d1cc100060ca80050322043c000841f024100060018045000a00040078a551342011c4e980f513ce00b401e8c411471011e002819100560e345168115073e294a007c001021e011c015800f134a01661ce8190808f0114001804700b203d40b94059832201361ce8990808f0644000810f005a003c1ce89a48007043c0028003000227044de841f00d61c340cf4045808a000c14d898c808b064406980091325003e1f4806a800b01140078005008a064400780e913920004511810f0972011c2138a1d07fa1bf43a18132808f064426884ab096617642ef8045001e03a44e4810f0002288c25e84b9008e286428a804d00c60064036836500b21bbc37086970e52017404a822b0da614944ee854f1fda1f8a02ec4bb096e035439b808b13e6112c02188c2809b064426884b30752003a023c0450322003c07489c909a2043c25e84b700e63c940488a1d07ce10744ba4045801e06440748191073a043c02283a7032213444c784250512109c4cf40458056263a007c0031366003c4d480030056043c2128191071626d408a839b137d00f61c4815b06d9003e001800f1376000c4d8810f08320fec37e8743000600044e085e71ff20a9c15789af01da385c4c6400f8006042c4db80030002270428a83890dc21ca400180011382043c4d8818d1c1100360578de6800700340878001148e00f452185e502d6286c00184f713c5000e12880450006108c0c481d10592003a022c04d1482129c4ce403d801a043c0008a47009a2904213804513c6094401e8a1b008e28d437b8a010566402a023c4bd008e01ea01ec04d148210b401e8a34808b00340878001148e013452084bd00ba011450d842d070e28d41ca8a291ec6291406f86ea808b)))) (q (q (ReplayFast.packedGroup 6 0xfbc08280c71da20542082c39b0016072c14d88a11bc22d8a07bc4ab01f612ca063c39b001600fc26f80a906420bc43e882f307de0a6c08880c70955034600e84f1057d02a676880a8819f01c40828000818f11dc03a40a982da058406380a907de0f4c01f823107ce033c77a80d10e2237ec0048929128e124c47740d18c7600fc3298dbb099a070c3fd40cf819e1cfc38c8c7500e1033e06880090e9a2392054c16107ce08c46be801d00be031c05483d3007e194c07b87f9107a203c41788171d7e07a406740f7818e0f4c32980f70a4623da07bc653124e031c05483d30ca603dc0f4898b10ea25fc75f80cf8e2237ec12f821504d9031e05483ef007e194c0e5894902da35f400e805f0626097c1f38215018e20dc4c388f5125e25ec0f484951e39031e0548d7d003a017c12f821503960f9c0b6894907de0f4c06386a7019d02a60e5829b015205340b681cb1e4e07ca0a6c39b001501960a68b16802301940088216819b0f9c0664175805a0772018c01d006105ae02f801d04c500a60148b8881730fcc0ba40ad9c5e07ea002c39b02d61394302840b0c1202e4275826304be247c1d08f3d02f20b7402580ad000a3a647038ed91f46176425284890482074a0bcc4eb09ca098c30482f9123e05ac7688e131d32018459b813282d702e465b9034817313944ef40a1841a29d2049c189176500c6131816a801b00c40068467004a003405089551b2a002404940a1801a137c3ea8645129e002431a81790142026c1f28f95127d00c6235800d806200344a9800901360fb44a7863907ca24fc3298f950fa90036018817f12a600241e980a108d200940388311158a003400e8570801b00c40bf86530faa00340508469004a254c0388501127e0f4c0048455071e252c5658dbd077618c4566895520660ec2006c17f006202841ea800d204102861e98653183a152405c8db4806300c41e98e13192a07247294031830200c4004809b07de0f8c050418188d200c64a88c8d006239940bfc64912a232340bf864b006200fc0bc864112a900c64a78953001201c403181c317fa00c43ea417f8c923234310862f12a6192c1e98c951ca600fc1ef807106ee0e0c18885c9129505e60bc80091ee2083430c80938126047c53a41799c2632344a987d512a2253c031807112a6177c00485bb13aa0a420bac35f026505ce0048a7515860ad41588ad909ea2a2a0b8d00315a902ee26984d50c5a11d405d40ad80be02b41314119823216fa0b5c395011313ac241808902d600242738055089e03c20b5c39b0906139c0c24089845626245a080891e050076277801c810f1194043415d94e2109454e40318a7e00c201ec3d30079056e7768f0c829f0c6405540bb817610320a3c3db028e06846bc414d95ae082c54d41199c9e132a079c2c71759030606083aa81e3181403488b281a318dc078402d805a31b205ec4330179033e004822c819b002412440c7801206d2062c259159102c601a80ce815b00fc26440a5864e123a03dc17f116101c603888011c262094027882b00f6209c05287831d4a0002052c0010396013c415807b104e01c44008e13104a02941a381bf0936148408c861112ad01c6709882500f6209c027882b0c6601c40e58001014a3afc38b8725015a05b430c880d01e220a2052ce13104a01ec1e981ab014902b6027882b00022044709882500e235f426f82ff1dee20a2038ce13104a01ec413878300e2384c03d8c83104a013c415881900022dcc224868f01a101c675b807080ff02b406e4071992e2032027d03505fe01ec41380091da2384c0008783204e320c412809b07e6013c0ad88290a0e21fc411838300e201fc189805f102a098c39c8691101a3bbc058884b149a03ea03fc2ff10221624229882080e320040a780950e0213ac4f5404f9da201c4233804e80e300043c18071103201ec413859b0b322044410811f019a00cc1a088011d6e20342338ec9104901c62338070809f01fc277804f206901c603d8827104a18ec00080710b361664408852f104101c603f8001104a118c410849900f6209c2018801067a06743c188bf00e2000203fc63d08c62dba03dc0c500f6204400080f306720d0440c880117f614c403f80a789ea098a03fcec70352031403d8811000203cc19c88191c5a08541a088011d6e20345fd8a2f1c26209430986530f06002403f8f47018e3eac40f8549014d03ce06285df00f6194c2a78009029e08ac2988ce50a561cc436e80f3029a2b1a079c0090ca603cc20884f719b60db41b9802b16a603d4019414f80021e0c0048801012a28ca062c82b00f6204400486131c2620940008f13068a338425980c508c620a2062c2ff1ded01ee309807b0c92194c0ad80c50a1a15ba03dc6191052384c41286530c260bfc18988150b563c4c0a7850100f6002a0adc4ef009d054e1cb84f7151d054630184008297277c6cf8e328293152c2a48bd5076904f60048ac481e7000408f80cd006502ee05d80f2826f002467141338012026a092c03b024902f607780bc8137026c567412d82ca08d204dc327072e33441238bb719d60e84682812d197e04cc68485b9013504ce1d084f5029504b61d0814b025a13d4684412d99d6091c5db83a11a0a00ac66882c10b7200940a1859108ca117429e412580be071a091c2bb0572) (q (ReplayFast.packedGroup 6 0x32a40158dc6816f01a400f8411016e33d40158dc506d902de05b801f04ea2b22060c091016e013a05dc3ab018203cc14a40a789ea0244208825504b602dc0dc409189ea0242050c03701ad024e5d98b9d06d6370c2034091801a002412a803704b603d404986050c12102c27b818501221e2407b875f02b20e6405d409389ee03d4004844f1d5101162758009022a0e542738a8b00ea04e40224089808e2a2a022c247008901d6193801d01c6011e03a80a7008e0b14027407595b204b402ac1d90141011e0ec8045008e026c1ca801f00aa154c56a40558026098c4574047872601165648045012a08ac805404583b2262480540318456025200fcad7048e2b5c012839719e62efc0b483a1047e007c27a8d1a803f00940a181691be2335c66282c106e2021c686401988ba3dd2009c15d01ba007c3098089018e007c004803101f2184c00580fb011607d40098019062607941128a61119a01d200fc22b0c2603e40238b45000201140b581b106ea104400486130062153c02a801f0126314c566409381f2024c5aa401f8c26139c0c181410062031c00f84291a261204197409380aa007c096809319dd01d6063854f15ae2b340758ac8808b144418c80748063011430980c900620524084800a806303e40188166821303e401840c98c26017c6d380c9142903761ca80dc819303e4098409d813a032207cc50d01f1041615283130545040e61b8c290bce30e207cc0fb02fd038e01a80f50329035e0398090819727ac09b40b589a20422036c5e50592108c03640a189ce2a3a04fc64101f101460288e130141014604f8051000102860cd804703820284492896712d2141c31b8d5a8143050c0cd80d7008e02d40958001022a066c00481c101c602840c380cb0d1625b2071c48b0932041205ac92700c624a2050c1c1028a0d5c33a896d0e2a383204fc19b008e050c484890b0642018c6f2890680a3050c153830b0206028407183410672027c08a8051008e066c19080db06b606a40a58935126e018c49c4051838224ac02888b302563adc0a288f10ce637ec35b80b4813f07040a18de5039e0c840cd892b00a222cc0958ec71d6e05144b788f10ce6027c73640e382860a9c08180e3006502861a2830b054e050c00481270142038e071804e824f050c15381030012036c0718ac48143050c15383210206028203bcfb10bda01dc0db40818a72293a02cc49f118a18541c2404d8336242a008c49b1c1a1c4c3918df70e221b0438e83db0c6a0d44515883b02de064c2ea86c9010217bc2bd8127009a016404e80108337066431e8463022a119c5b741998b9619aa00fc435003d060600e81d4800b139c0024167818e0f1a0a0c0c7203902d613f80b481870a9c061413f822a2dba07cc11503d501e607c807880db372c0368e8881bb0e4c06e40b987820f12042c0011162021405c4115803a40d4066c113019903ee0638140817f40240fa404587ca011203ac0c71822059a026c355013e0132022c50d01b900b602285a30b36384c3324029822a00b401440458b4213d4022406f9f022c22022c4e7003a011404a897d0312022a022c045012a007427a891f0452097a022c45d1c3202540c282a3030200742d98443027e13d422e8e13143e383c05f891f035a09c42cf80fb00de0ecc20680751b2d00fe01f8044832b00fc20b40bb807e02ea06fc03f01bd000e01f800281eb00fc07a4191807e1f8a0c7c03f166d063601f835e831300fc3484185807e3d1a048c03f0121025601f809482f300fc3e3415b807e1eba0a8c03f0f6502e601f87de815f00fc3de40a9807e1f72046c03f07e501fe01f87a080f300fc3f0406f817200fe01f829b03963a4c03f806f05360442037c07900de13ac7688e13096612bc01f829b1bea109c6108f3d1afa007412f81cb1c260232037c03f00dd02366be801d01520a6c01f815a80ff3b4401f829b039635f400e807f015e02347098150815f384c2b9408d891602bc03c8e1301520a6c01f8431011a1d4c6f3415b9f923b6403f84c5086102be0578178820b31c400640cf819e0032033c0670a2a1b5436c86e10e5a0eb46d4846f095903560bb800a814f07644c4404f80122b1a023d035008e060406380a7008e013c27a80c703022622027c0470b962d1402780470c7e139c063856d0df60504329810507da1e841e982ff0382175c06a815b115903563308dfb1176220406a8e1a820b0414023c0c7008d060628681808307031c44c4181818e18fc739817f8ca61a44045415b98ea1c5c09d815a82f30a6c01f8de682db171421b847882c300241938ac682bb0e841ce80dc81d7009c075414d854e169a098c0c704c1041627380dd818e15c2066c535018f007430940bfa06a383c00e8261035a097c13b84f51fd902c605880bf018e07f41938ac8818f02c40fe89d0817f02c40fe89d1064e37ac56c40b1817e0c9c05840bf9892036a058c15d152502a601f813280f30a6c06e803f89be0e6c0e5813101520e4c14d803f0ca6002c06384111afa0c8417582f1020a398405880790456023400480bf1c9601044858c79121102fe0048f3309ea06e203cc29b026200241cd81050152387456b800b1afa00fc26f832105e202c43e882eb0ca6033403c8a2f008202fa066c4df07de03340988105015238745a040c79afa) (ReplayFast.packedGroup 6 0x29407a803d0042026c0338085001a022404386d70db21944396852b0a4e13742848585040d022605281531591019e02280a515a900f6052804515aa10e402384f701ea02941c5806700e611ec08583c301ce2b2403983c10772003405280870daa193c5658ad109fa0de420c843f15b211b401e816c80cf02945648439008e03d4052808700ce0294566408793b62982033c115003e03d4052800700ce2982023c115014a011c0748088808f02940228047151d021608a802280a7202c029815a80bf017c018401182de18cc1ed849b13d2004203dce13013d00ce15e803280d7012c018405784960b8c01840538026235c03188d0809b05ec018ce13006202ba008c01101fe1eaa018c03108c6242c018890700a6018c2328070806300c448040119c1a1c4c6fb81c50022040452c4031800200c44858f7100ae00c402640578822241c24c84b3023e00240678bba809312642c185b9096a3ddc29c8dcc806300c451f8031120e06fc02984990822190409f857f0a0e0462018c411120e12cc24c8053006201240bc85070516026c1cd8d10809316dc20885a700a600c42c28d6d0736141c6ba40438b560c1c5e74039814a04f201bc025027900c6709807a805f00bc130402b814a01aa011c55b0071001e003811500622622003c0070086045400f80f50046058c0454023800e010c08a801f01ea0212003c4f7000e04541e58007022a008c27580ca8047010c27a84f7000e0124011802b0a02015c1b686d50d5a03440058201045600dc3cb82e50056009427a804302ee29d456c8ddd1585015e02189d10116007400f4007800e00de02b802300be045401b40578046017c08a8200806f069c509402b89ea13dc015822b09d6002c18b808c8057010c0a1802301b633646658df11976021c66981af06e1008e08a84eb0046010c00f802b006e13dc00384f5054e29d456a8ac901b22b6201bc2ff091d00ae01b80430066337409b84fd009e0e5c1ce8cdb00ae00ac05040378722013c0118043003e08f41c88037008608ac78f8ab48047010c00f802301220e4404240238086007c04a84eb0046094c4f58a6109fa0e5c1ce80490796026c2a98ab909ea3aca011c04316a604dc027802309fa0e5c1ce83cb00ae028655c85b909ea339a04ac0430066094c58f409180862d5c1298cdc808b0e84022408d80be1e5a045c025010b010c5308253009d001e0038e1c80db045c210811080d73794010c047004213dc5644021803a026c0b8804700be008403582068043008401381e5000e2982035c06d00d62b52036c04700be014a035c01d003e0dbc36c872d008e002c0bb806b0456130c0b9406b8c4614ac26e85871571011e5458047003a007c03a802900d601b41278ac680db077434a86dd06de045a035c07500d6002c700887080d70e8c023c4f301360dd41c3801d003e043c56a8a61151601ac5658ad9001a011c069806d14ea2b3420e842d15a101b653a8ad3151601b4530407780ee04ca009c013115d01f6009824480f3004c03c407b8026063a03bc013031901be00980a880c3004c47640538026242201ec03d09ce002a01ec5a1007a01742fd82d9007a017402982f32069014e01e807709ea17ec029807d04c606240fc40538026014c046803d0be606642fb832d08ba017427983c300ee01bc27a8fb10bf6039414f82a11f6e04a44c4801b073a40d4004806080df01bc63b407789ea01742fd8b4104be40d475e812d05e638e4004810680df0bd43f44053807a01747d884a309ae40bc1d8807700a60bdc056403d80260f0401e832880c3004c09684e7011a0efc05c8a75086e084c08682cf023500f6251808c8073154c00f403581aa02ea001c263001209ac09c8165054e047c22f8013006a033401c82ff0012007c4268003007a053c03d80610b0e01fc0e281e3167d0186009801f029e01ec42688af02b6018c232880a8007004c01a80cd0072002400f814f00f6000c03c83431931000e01c80090136000c2618016800700e40048035019a000c1ce806a80070a9c001826a80730024153813919aa06ba01ac009002640d417f81150c0a0254176819b006a021475e89df0072210c45788ad0c6e018419c889e80c3122c6a380708073007c1298160806b2d845a982c7058a2c7c2618b34802f02ec00b800b04d605dc0d7401789d609aa002c08b002e00d481a80050b46190408a804b0bfe176c082402f800e097a002c08b006a005c08a8007000a00bc03089df054500be002808b000e00d408a8017086e1834151801580120102002c01301160054709802f012204541db818f000a10dc0cb806f19020642002c0070116045401c80a10c12317c00284f8814304544ef80072035024608a85d9094a3852045c115032a001e0c28007031213ac0454007800e024412a80370f12167c7f6409389ce06ba003c009000d01ce009808c800f13d407a80a7000e035c0d74007821e13d4060825b003e0244208825501ea08ac03980070bce024a039c4f50182096c00f809104aa01cc67a802b08220db436c872d0daa367465780a11a023d140004073806e029c12d84f50182035c063822b04aa02445e18073016e032425840d789d60352064cca519d2007c2f3846f1b31031e12d801f0182179c115827509c2047205bc01f016e138428b8ca5195e))) (q (q (ReplayFast.packedGroup 5 0x1812018c2a71011000e0018102805b00b4018405984ca02fc0184055854e01f2028c00302ad012e15382650fd101261538796808f0a9c1b3404593aa00c201fc1e1006100f60018c34800309c4000403b80060842019c003170100860018a8a803f000c613401d9972004a00cc00301622dfa001c115001e076401d80090006003c00c4003803e001c00180a503b200c4007804b09ce002c56188d3004200741c980e1022e05d42af869502221b741c584d100e6276c08d8a611e1207da00fc003014a076400780190062098c025810f005a139c56188d3003a008408b80e10abe02d4088401d814a29d200dc31b0061006600f84e70036082c00c401b800602944384019989a000e05281d900320e545478019021e000c16781d900320e54052831b1ece007403288d30bce384c18e8047000e06040048013007e014c56a80510a0e20a2001c019021e00642798115006207640014019814a076400d8031003200cc09684e711a60b0c0418a748067006c018800f003f0294076804e8033076400c801b001e00ca00dc01f00360e3c1cd8f071c2601da00dc009008a00c400d84e703b2003c135401b801e00240228031007a0764135800b1f3e006c2204045814a00f416681d9059e0a9c00381750d2a1b7401480bf06de089a00fc03d0012007400f80a5059a076416782a7000e05d434986cd008a08dc3af80471e220c8c1a585e71ecd011e175800a808b001c05281d91efe045a00cc4e7003100f600781d9007700ec02b4033814a00c401980db05860764591403b814a0152019c2b7006500ae0b58030804f3adc0004023862600c2008c33f0021006600780568003384c475806102a20064038806311de0004004819b11e2126c0a38e8080333dc400481510002384c47588ef00c2141c3bc877707b606f4003846500b2127c2dd88e70a761614024400f801200ac007811500d213d401e400f807a13dc01e80f5014a019c003800f022a026c00f802300de14ac06287310dba021a007c03d00760e2c08a800f004e401401e803b01de02cc21580bd0056001c0aa815f0032039c23f817d012e00bc07840279c2601ca007c047007a03d401d80a500ce00ac0228007022a007c03a809900722b245688a610826009c4ed874b0db613843908d8515b20b6c21d800f00622b0c154804e80eb001c29587310dba021c56440478056011c096801d00d1011e709803d024a04b401580a5008a00841c9808f05fe059407e800d00e2118c229804712d625c4498895e808f04b400e8604807b029401e8045151d00f603a80a5151500ae022803d09a200aa01ec439008a001c08a801f008e) (ReplayFast.packedGroup 4 0x402340358002130a019c001113900c600088d6805f0004451402d8002231a015c0010ee9009e00087728047000444d40198002225a00ac001119d00360008804800b000403f4003801e024a000c00109ce003c000800309d6015a001c00107420004275800f00060004273800904d5000e00084e705fe0e5402f800f002a0064006800100be003c273801502260e6c02d802b1c26001403c800900050056273806b00be01640138cb68003003c0528001002a24f400dc4f5057d005600a80010072048c0274015807e000402282be8003002400a80010016006c0bb802280370104175804a802b002400d40018012009c00a801b005a13dc0008467033600342e58c7a8003044c00a8027003600b40188ebd024200bc1f5800b05d60bcc000805d017500c600a8027003600b40a68034805b00b418c80c2805b00f4019802d1d7a20cc2838054805b053450880310015006e00a801b1c26017c05180250066037c01684b300da0032011c4f50175005600a8023001200a627a8016802b1194011800b08c60484175801480471044089822b0046006c02f80a3004a01944698061022e00a41b686df0db21b3c3968067086e04442f5869f069e062c028406791a601ac7b385e706960c8c0c282a480c3017c08780a2805b00ac016811300f6)) (q (ReplayFast.packedGroup 3 0x242478003026a010400f8047001500460068025002200240108035001205cc06b80208023001c0068011007200da008c0090c8a012c18c85b10006006c2e7400d808a001c01380a500be40d40158011002a0074006402b804e017c3354027801200940104013800e004a011c0130062010c01940018026321c38b83db038a04ec04e87150e1218ec28385030002009c011802d092e04bc74f83f71f2a09a428e80808023013c038801300c604f4013802b007e0134017801100910076188813c8003000400e404f8002014a009c0010025012e00080aa80930004421404780020122020c001060100fe00082208073) (ReplayFast.packedGroup 2 0x384c00380050026001c0088f71001a000c18b800b190e1c543a880011d7a008a000c00d001e00240148013000e003400880030012002c1ed809b07360c5c7b8803d08ca1174000400b8026001c008800d00060c5c17f800f1ee2002400a80190a0e010c3ab869d0076079c00584e7002d000e003800f1ee2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22855 : (runProg 6 (evenMask 217) (s22855,get4 s22855 0) p22855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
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
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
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
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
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
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h4 h20 h38 h78 h88 h94 h96 h100 h102 h108 h114
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s22855 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4943 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z974 20),Z6423,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2110,Z7162,Z2110,Z2110⟩,(R Z3226 u94 94)⟩,⟨⟨Z249,Z5325,Z249,Z249⟩,⟨(R u20 Z1189 20),(R Z6744 u4 4),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2342,(R (R Z7309 u88 88) u94 94),Z2342,Z2342⟩,Z3456⟩,⟨⟨Z470,(R (R Z5552 u38 38) u102 102),Z470,Z470⟩,⟨(R u20 Z1396 20),(R Z6845 u4 4),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2647,(R Z7545 u88 88),Z2647,Z2647⟩,Z3701⟩,⟨⟨Z676,Z5838,Z676,Z676⟩,⟨Z1791,(R Z7039 u88 88),Z1791,Z1791⟩,Z2966,Z4735⟩⟩,⟨⟨⟨Z35,(R (R Z5022 u38 38) u102 102),Z35,Z35⟩,⟨(R Z1070 u81 81),Z6559,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2154,Z7195,Z2154,Z2154⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z309 15),Z5360,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1285 u81 81) u121 121),(R (R Z6765 u4 4) u88 88),(R (R Z1285 u81 81) u121 121),(R (R Z1285 u81 81) u121 121)⟩,⟨Z2375,(R Z7399 u88 88),Z2375,Z2375⟩,Z3521⟩,⟨⟨Z509,Z5596,Z509,Z509⟩,⟨(R Z1444 u84 84),Z6888,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2768,(R Z7584 u94 94),Z2768,Z2768⟩,Z3771⟩,⟨⟨(R u15 Z735 15),(R Z6015 u4 4),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z7072,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u114 Z3009 114),(R (R Z4790 u38 38) u102 102)⟩⟩,⟨⟨⟨Z88,(R Z5074 u78 78),Z88,Z88⟩,⟨Z1087,Z6631,Z1087,Z1087⟩,⟨Z2204,Z7224,Z2204,Z2204⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z369,Z5401,Z369,Z369⟩,⟨Z1304,(R Z6792 u4 4),Z1304,Z1304⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7497 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3589⟩,⟨⟨Z562,(R (R Z5791 u38 38) u102 102),Z562,Z562⟩,⟨Z1517,(R Z6918 u88 88),Z1517,Z1517⟩,⟨(R u63 Z2821 63),(R Z7695 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3832⟩,⟨⟨(R u15 Z763 15),Z6095,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2006,(R Z7094 u88 88),Z2006,Z2006⟩,(R Z3096 u44 44),Z4820⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5159 u38 38) u78 78) u102 102),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z6717 u4 4) u88 88),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u108 Z2280 108),(R Z7247 u94 94),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3392⟩,⟨⟨(R u1 Z414 1),Z5440,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1339 u94 94),(R Z6812 u4 4),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u49 Z2518 49),(R (R Z7518 u88 88) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3642⟩,⟨⟨Z605,(R (R Z5807 u38 38) u102 102),Z605,Z605⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6958 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2882,Z7756,Z2882,Z2882⟩,Z3875⟩,⟨⟨(R u114 Z908 114),Z6203,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R Z2053 u36 36) u38 38),Z7130,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3182,(R (R Z4875 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4950,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z981 20),(R Z6503 u94 94),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R Z2131 u97 97),Z7171,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z272 u38 38),Z5332,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1198,(R Z6748 u4 4),Z1198,Z1198⟩,⟨Z2347,(R Z7319 u88 88),Z2347,Z2347⟩,Z3463⟩,⟨⟨Z478,(R (R Z5556 u38 38) u102 102),Z478,Z478⟩,⟨Z1404,(R Z6865 u4 4),Z1404,Z1404⟩,⟨(R (R Z2668 u36 36) u50 50),(R Z7551 u88 88),(R (R Z2668 u36 36) u50 50),(R (R Z2668 u36 36) u50 50)⟩,Z3719⟩,⟨⟨Z689,Z5870,Z689,Z689⟩,⟨(R u100 Z1848 100),Z7043,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2981,Z4748⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5027 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1075 u81 81) u117 117),Z6575,(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,⟨(R u108 Z2165 108),(R (R Z7204 u88 88) u94 94),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z5384 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1289,(R Z6772 u4 4),Z1289,Z1289⟩,⟨(R Z2395 u102 102),(R Z7407 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3540⟩,⟨⟨(R u15 Z517 15),(R (R Z5623 u38 38) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1470,Z6895,Z1470,Z1470⟩,⟨(R (R Z2778 u38 38) u50 50),Z7615,(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩,Z3810⟩,⟨⟨(R u79 Z742 79),Z6031,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1893 u38 38),Z7079,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z3024 63),Z4795⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5084 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1091,Z6651,Z1091,Z1091⟩,⟨(R u108 Z2218 108),Z7228,(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R Z378 u4 4),Z5408,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1308,(R (R Z6796 u4 4) u88 88),Z1308,Z1308⟩,⟨(R Z2476 u44 44),(R (R Z7501 u88 88) u94 94),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3596⟩,⟨⟨(R Z588 u44 44),(R (R Z5795 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1521 u32 32),(R Z6932 u88 88),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u127 Z2840 127),(R Z7717 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3848⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z6131,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2024,Z7101,Z2024,Z2024⟩,(R u108 Z3109 108),(R (R Z4829 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5163 u38 38) u78 78) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1153,(R Z6727 u4 4),Z1153,Z1153⟩,⟨(R u108 (R u100 Z2286 100) 108),Z7274,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3397⟩,⟨⟨(R u65 Z434 65),(R (R Z5475 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R (R Z6818 u4 4) u94 94),Z1366,Z1366⟩,⟨(R u114 (R u113 Z2570 113) 114),(R Z7523 u88 88),(R u114 (R u113 Z2570 113) 114),(R u114 (R u113 Z2570 113) 114)⟩,Z3661⟩,⟨⟨(R u108 Z611 108),(R (R Z5812 u38 38) u102 102),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1712,(R Z6982 u94 94),Z1712,Z1712⟩,⟨Z2888,Z7766,Z2888,Z2888⟩,Z3881⟩,⟨⟨(R u20 Z922 20),Z6223,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2064,Z7136,Z2064,Z2064⟩,Z3196,Z4898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4970 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z992 20),(R Z6523 u94 94),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2136,Z7178,Z2136,Z2136⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z5339,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1259,(R (R Z6753 u4 4) u94 94),Z1259,Z1259⟩,⟨Z2352,(R Z7346 u94 94),Z2352,Z2352⟩,Z3491⟩,⟨⟨Z485,Z5563,Z485,Z485⟩,⟨(R u20 Z1414 20),(R Z6878 u4 4),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u100 Z2690 100),(R Z7561 u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3758⟩,⟨⟨Z694,(R Z5963 u4 4),Z694,Z694⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7052,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R Z2989 u50 50),(R Z4762 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5037,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,Z6595,Z1079,Z1079⟩,⟨Z2171,(R Z7208 u88 88),Z2171,Z2171⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z340 79),(R (R Z5388 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1296,(R Z6777 u4 4),Z1296,Z1296⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z7437 u94 94),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,Z3559⟩,⟨⟨(R u79 Z539 79),Z5649,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1494 u94 94) u95 95),Z6901,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2794,Z7630,Z2794,Z2794⟩,Z3816⟩,⟨⟨(R u79 Z747 79),(R Z6059 u94 94),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R Z7084 u88 88) u94 94),(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,(R u127 Z3051 127),Z4799⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5106 u38 38) u78 78) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z6671,Z1095,Z1095⟩,⟨(R u108 Z2269 108),Z7237,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3320⟩,⟨⟨Z390,Z5414,Z390,Z390⟩,⟨Z1322,(R (R Z6800 u4 4) u88 88),Z1322,Z1322⟩,⟨(R u108 Z2491 108),(R Z7505 u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3613⟩,⟨⟨Z593,(R (R Z5799 u38 38) u102 102),Z593,Z593⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6947 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2860,(R Z7731 u94 94),Z2860,Z2860⟩,Z3860⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6147,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,(R Z7107 u94 94),Z2029,Z2029⟩,Z3124,Z4847⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5176 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1168,(R Z6731 u4 4),Z1168,Z1168⟩,⟨Z2302,Z7279,Z2302,Z2302⟩,Z3420⟩,⟨⟨(R u65 Z446 65),(R (R Z5480 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R (R Z6832 u4 4) u94 94),Z1375,Z1375⟩,⟨(R u114 (R u113 Z2574 113) 114),(R Z7528 u88 88),(R u114 (R u113 Z2574 113) 114),(R u114 (R u113 Z2574 113) 114)⟩,Z3686⟩,⟨⟨(R u15 Z622 15),(R (R Z5816 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1736 u36 36) u50 50),(R Z6990 u94 94),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R Z2908 u88 88),Z7841,(R Z2908 u88 88),(R Z2908 u88 88)⟩,(R (R (R Z4155 u38 38) u78 78) u102 102)⟩,⟨⟨Z960,Z6339,Z960,Z960⟩,⟨(R u100 Z2075 100),Z7151,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3201,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4993 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1048,Z6539,Z1048,Z1048⟩,⟨Z2144,Z7186,Z2144,Z2144⟩,(R u63 Z3244 63)⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z5349,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1267,(R Z6761 u4 4),Z1267,Z1267⟩,⟨Z2361,Z7360,Z2361,Z2361⟩,Z3498⟩,⟨⟨Z505,Z5574,Z505,Z505⟩,⟨(R u96 Z1427 96),(R Z6882 u4 4),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2719 49),(R Z7565 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3762⟩,⟨⟨(R u15 Z730 15),(R Z5995 u4 4),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1860 100),Z7066,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z3003,Z4784⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5053,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1083,Z6615,Z1083,Z1083⟩,⟨(R u108 Z2175 108),(R Z7214 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z346 79),Z5394,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1300,(R (R Z6782 u4 4) u94 94),Z1300,Z1300⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7486,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3575⟩,⟨⟨(R u79 Z551 79),(R (R Z5678 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1506,(R Z6906 u94 94),Z1506,Z1506⟩,⟨(R u63 Z2808 63),(R Z7642 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3826⟩,⟨⟨Z758,Z6075,Z758,Z758⟩,⟨Z1977,(R Z7089 u88 88),Z1977,Z1977⟩,Z3086,Z4810⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z5125 u78 78),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1112,Z6707,Z1112,Z1112⟩,⟨(R u108 Z2275 108),(R Z7241 u94 94),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3361⟩,⟨⟨(R Z403 u88 88),(R (R Z5422 u38 38) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1330,(R (R Z6805 u4 4) u88 88),Z1330,Z1330⟩,⟨(R u108 Z2498 108),(R Z7511 u88 88),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3635⟩,⟨⟨(R u108 Z601 108),(R (R Z5803 u38 38) u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R Z6952 u88 88),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨Z2875,Z7751,Z2875,Z2875⟩,Z3866⟩,⟨⟨Z864,Z6167,Z864,Z864⟩,⟨Z2040,(R Z7126 u94 94),Z2040,Z2040⟩,(R u127 Z3153 127),(R (R Z4871 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5313,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z6737 u4 4) u94 94),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2329,(R Z7293 u88 88),Z2329,Z2329⟩,Z3437⟩,⟨⟨(R u65 Z452 65),Z5514,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1390 u95 95),(R (R Z6838 u4 4) u94 94),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u114 Z2593 114),(R Z7536 u88 88),(R u114 Z2593 114),(R u114 Z2593 114)⟩,Z3692⟩,⟨⟨(R u79 Z657 79),Z5826,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1786 u36 36),Z7020,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u49 Z2920 49),(R (R Z4335 u38 38) u102 102)⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u115 115),(R Z6375 u88 88),(R (R (R Z967 u81 81) u84 84) u115 115),(R (R (R Z967 u81 81) u84 84) u115 115)⟩,⟨Z2102,Z7156,Z2102,Z2102⟩,Z3217,(R Z4918 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4945,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z975 20),Z6447,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2116,Z7167,Z2116,Z2116⟩,(R Z3227 u94 94)⟩,⟨⟨Z250,Z5327,Z250,Z250⟩,⟨Z1192,(R Z6745 u4 4),Z1192,Z1192⟩,⟨Z2343,(R Z7310 u88 88),Z2343,Z2343⟩,Z3458⟩,⟨⟨Z471,(R (R Z5553 u38 38) u102 102),Z471,Z471⟩,⟨Z1398,(R Z6846 u4 4),Z1398,Z1398⟩,⟨(R u20 Z2654 20),(R Z7546 u88 88),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3703⟩,⟨⟨Z680,Z5843,Z680,Z680⟩,⟨(R u100 Z1796 100),Z7040,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2968,(R (R Z4742 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5023 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1071 u81 81) u117 117),Z6563,(R (R Z1071 u81 81) u117 117),(R (R Z1071 u81 81) u117 117)⟩,⟨Z2155,Z7200,Z2155,Z2155⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z315 15),Z5361,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1286 u81 81) u121 121),(R Z6767 u4 4),(R (R Z1286 u81 81) u121 121),(R (R Z1286 u81 81) u121 121)⟩,⟨Z2377,(R (R Z7400 u88 88) u94 94),Z2377,Z2377⟩,Z3522⟩,⟨⟨(R Z510 u78 78),(R (R Z5618 u38 38) u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1447,(R Z6890 u94 94),Z1447,Z1447⟩,⟨(R (R Z2774 u38 38) u50 50),(R Z7585 u94 94),(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩,Z3773⟩,⟨⟨(R u15 Z737 15),(R Z6019 u4 4),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1867 100),Z7074,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z3010,Z4791⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5079 u38 38) u78 78) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1088,Z6639,Z1088,Z1088⟩,⟨(R Z2212 u44 44),Z7225,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z374 u4 4),Z5404,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1305,(R (R Z6793 u4 4) u88 88),Z1305,Z1305⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7498 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3591⟩,⟨⟨Z565,(R (R Z5792 u38 38) u102 102),Z565,Z565⟩,⟨Z1518,(R Z6921 u94 94),Z1518,Z1518⟩,⟨(R u63 Z2824 63),(R Z7703 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3842⟩,⟨⟨(R u15 Z765 15),Z6099,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2007,(R Z7096 u94 94),Z2007,Z2007⟩,(R Z3097 u44 44),Z4822⟩⟩,⟨⟨⟨Z194,(R (R (R Z5160 u38 38) u78 78) u102 102),Z194,Z194⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z6718 u4 4),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z7254,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3393⟩,⟨⟨(R u1 Z415 1),(R (R Z5445 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1340 u94 94),(R Z6815 u4 4),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R u49 Z2524 49) u50 50),(R (R Z7519 u88 88) u94 94),(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩,Z3644⟩,⟨⟨(R u108 Z606 108),(R (R Z5808 u38 38) u102 102),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6960 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2883,Z7758,Z2883,Z2883⟩,Z3876⟩,⟨⟨(R u114 Z910 114),Z6207,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u100 Z2061 100),Z7131,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3188,Z4881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4951,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z983 20),(R Z6507 u94 94),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z2133 u97 97) u121 121),Z7172,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,(R u63 Z3234 63)⟩,⟨⟨Z276,Z5333,Z276,Z276⟩,⟨(R u20 Z1201 20),(R (R Z6750 u4 4) u88 88),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2348,Z7330,Z2348,Z2348⟩,Z3465⟩,⟨⟨Z482,(R (R Z5557 u38 38) u102 102),Z482,Z482⟩,⟨(R u20 Z1408 20),(R Z6866 u4 4),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u114 Z2684 114),(R Z7553 u88 88),(R u114 Z2684 114),(R u114 Z2684 114)⟩,Z3745⟩,⟨⟨Z690,Z5872,Z690,Z690⟩,⟨(R u108 (R u100 Z1849 100) 108),Z7046,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,Z2984,(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5028 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,Z6579,Z1076,Z1076⟩,⟨(R u108 Z2166 108),(R Z7205 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z331 79),(R (R Z5385 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1293,(R Z6773 u4 4),Z1293,Z1293⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z7408 u88 88),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,Z3542⟩,⟨⟨(R u15 Z518 15),(R (R Z5624 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1471,Z6897,Z1471,Z1471⟩,⟨(R (R Z2779 u38 38) u50 50),Z7617,(R (R Z2779 u38 38) u50 50),(R (R Z2779 u38 38) u50 50)⟩,Z3811⟩,⟨⟨(R u79 Z743 79),Z6035,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),Z7081,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3025 63),Z4796⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5085 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1092,Z6659,Z1092,Z1092⟩,⟨(R u108 Z2219 108),Z7231,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R Z379 u4 4),Z5411,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1316,(R (R Z6797 u4 4) u88 88),Z1316,Z1316⟩,⟨(R Z2477 u44 44),(R Z7502 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3598⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z5796 u38 38) u102 102),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1522 u32 32),(R Z6935 u94 94),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u127 Z2841 127),(R Z7721 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3854⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z6135,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2025,Z7103,Z2025,Z2025⟩,(R u108 Z3113 108),Z4835⟩⟩,⟨⟨⟨Z218,(R (R (R Z5164 u38 38) u78 78) u102 102),Z218,Z218⟩,⟨Z1154,(R Z6728 u4 4),Z1154,Z1154⟩,⟨(R u108 (R u100 Z2288 100) 108),Z7275,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3399⟩,⟨⟨(R u65 Z437 65),(R (R Z5477 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,(R Z6822 u4 4),Z1369,Z1369⟩,⟨(R u114 (R u113 Z2571 113) 114),(R Z7524 u88 88),(R u114 (R u113 Z2571 113) 114),(R u114 (R u113 Z2571 113) 114)⟩,Z3663⟩,⟨⟨Z612,(R (R Z5813 u38 38) u102 102),Z612,Z612⟩,⟨(R (R (R Z1733 u36 36) u38 38) u50 50),(R Z6983 u94 94),(R (R (R Z1733 u36 36) u38 38) u50 50),(R (R (R Z1733 u36 36) u38 38) u50 50)⟩,⟨Z2899,Z7767,Z2899,Z2899⟩,Z3882⟩,⟨⟨(R u20 Z923 20),Z6227,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z2065,Z7139,Z2065,Z2065⟩,Z3197,Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4976,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 (R Z995 u4 4) 20),(R Z6525 u94 94),(R u20 (R Z995 u4 4) 20),(R u20 (R Z995 u4 4) 20)⟩,⟨Z2141,Z7180,Z2141,Z2141⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z296 u102 102),(R (R Z5343 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1260,(R Z6754 u4 4),Z1260,Z1260⟩,⟨Z2355,(R Z7350 u94 94),Z2355,Z2355⟩,Z3493⟩,⟨⟨Z488,Z5568,Z488,Z488⟩,⟨(R u96 Z1421 96),(R Z6879 u4 4),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2701 49),(R Z7562 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3759⟩,⟨⟨Z695,(R (R Z5975 u4 4) u88 88),Z695,Z695⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z7054 u88 88),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R Z2990 u50 50),(R Z4764 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5040,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1080,Z6599,Z1080,Z1080⟩,⟨Z2172,(R Z7211 u88 88),Z2172,Z2172⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z5389 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1297,(R Z6778 u4 4),Z1297,Z1297⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z7441 u94 94),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,Z3560⟩,⟨⟨(R u79 Z543 79),Z5652,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1495 u94 94) u95 95),Z6902,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u114 Z2797 114),Z7631,(R u114 Z2797 114),(R u114 Z2797 114)⟩,Z3817⟩,⟨⟨(R u79 Z748 79),Z6063,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7085 u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u127 Z3063 127),(R (R Z4804 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5108 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1096,Z6691,Z1096,Z1096⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z7238 u94 94),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3323⟩,⟨⟨Z392,Z5415,Z392,Z392⟩,⟨Z1324,(R (R Z6802 u4 4) u88 88),Z1324,Z1324⟩,⟨(R u108 Z2492 108),(R Z7506 u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3620⟩,⟨⟨Z594,(R (R Z5800 u38 38) u102 102),Z594,Z594⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6948 u88 88) u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2871,(R Z7732 u94 94),Z2871,Z2871⟩,Z3861⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6155,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2030,Z7117,Z2030,Z2030⟩,(R u63 Z3127 63),(R (R Z4868 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5187 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z6732 u4 4),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2326,Z7289,Z2326,Z2326⟩,Z3432⟩,⟨⟨(R u65 Z447 65),Z5502,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R (R Z6835 u4 4) u94 94),Z1376,Z1376⟩,⟨(R u114 (R u113 Z2575 113) 114),(R Z7529 u88 88),(R u114 (R u113 Z2575 113) 114),(R u114 (R u113 Z2575 113) 114)⟩,Z3689⟩,⟨⟨(R u15 Z634 15),Z5817,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1737 u38 38) u50 50),(R Z6991 u94 94),(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨(R Z2909 u88 88),Z7849,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z4305⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z6363 u88 88),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2080 u102 102),Z7152,(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3209,(R Z4905 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4999,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1051,Z6543,Z1051,Z1051⟩,⟨Z2145,Z7187,Z2145,Z2145⟩,(R u63 Z3247 63)⟩,⟨⟨Z300,Z5350,Z300,Z300⟩,⟨Z1273,(R Z6762 u4 4),Z1273,Z1273⟩,⟨Z2364,Z7374,Z2364,Z2364⟩,Z3510⟩,⟨⟨(R Z506 u78 78),Z5581,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u96 Z1432 96),(R Z6883 u4 4),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2753,(R Z7566 u88 88),Z2753,Z2753⟩,Z3763⟩,⟨⟨(R u15 Z731 15),(R Z5999 u4 4),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z7067,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,Z3004,Z4785⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5054,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1084,Z6619,Z1084,Z1084⟩,⟨(R u108 Z2178 108),(R Z7216 u94 94),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u63 Z3272 63)⟩,⟨⟨Z349,Z5395,Z349,Z349⟩,⟨Z1301,(R Z6783 u4 4),Z1301,Z1301⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7489 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3577⟩,⟨⟨(R u79 Z555 79),(R (R Z5679 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1507,Z6910,Z1507,Z1507⟩,⟨(R u63 Z2811 63),Z7670,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3829⟩,⟨⟨(R u15 Z759 15),Z6079,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1978,(R Z7091 u88 88),Z1978,Z1978⟩,(R Z3092 u44 44),Z4814⟩⟩,⟨⟨⟨Z178,(R (R (R Z5129 u38 38) u78 78) u102 102),Z178,Z178⟩,⟨Z1121,(R Z6713 u4 4),Z1121,Z1121⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z7244 u94 94),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3375⟩,⟨⟨(R Z404 u88 88),Z5424,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1334,(R (R Z6807 u4 4) u94 94),Z1334,Z1334⟩,⟨Z2504,(R (R Z7512 u88 88) u94 94),Z2504,Z2504⟩,Z3637⟩,⟨⟨Z602,(R (R Z5804 u38 38) u102 102),Z602,Z602⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z6955 u88 88),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨Z2878,Z7752,Z2878,Z2878⟩,Z3868⟩,⟨⟨(R u20 Z875 20),(R Z6179 u88 88),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2050,(R Z7127 u94 94),Z2050,Z2050⟩,(R u127 Z3154 127),(R (R Z4872 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5318 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u20 Z1183 20),(R Z6738 u4 4),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2330,(R Z7296 u94 94),Z2330,Z2330⟩,Z3449⟩,⟨⟨Z455,(R (R Z5523 u38 38) u102 102),Z455,Z455⟩,⟨(R Z1392 u95 95),(R Z6840 u4 4),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2595 49),(R Z7538 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3696⟩,⟨⟨(R u79 Z659 79),Z5832,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1787 u36 36),Z7026,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u49 Z2921 49),(R (R Z4613 u38 38) u102 102)⟩,⟨⟨(R (R Z969 u81 81) u115 115),(R Z6379 u88 88),(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,⟨Z2104,Z7157,Z2104,Z2104⟩,Z3220,(R Z4919 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4948,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z977 20),(R Z6495 u94 94),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2122,Z7169,Z2122,Z2122⟩,(R Z3228 u94 94)⟩,⟨⟨Z261,Z5328,Z261,Z261⟩,⟨(R u20 Z1194 20),(R Z6746 u4 4),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2344,(R Z7313 u88 88),Z2344,Z2344⟩,Z3460⟩,⟨⟨Z472,(R (R Z5554 u38 38) u102 102),Z472,Z472⟩,⟨(R u20 Z1402 20),(R Z6847 u4 4),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u20 Z2656 20),(R Z7549 u88 88),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3706⟩,⟨⟨Z687,Z5867,Z687,Z687⟩,⟨(R (R Z1817 u97 97) u115 115),Z7041,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,Z2977,Z4743⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5025 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1072 u81 81) u117 117),Z6567,(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,⟨Z2156,(R Z7202 u88 88),Z2156,Z2156⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z318 15),(R (R Z5382 u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1287 u81 81) u121 121),(R (R Z6768 u4 4) u94 94),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,⟨Z2380,(R Z7401 u88 88),Z2380,Z2380⟩,Z3524⟩,⟨⟨(R Z511 u78 78),(R (R Z5621 u38 38) u102 102),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1452,Z6891,Z1452,Z1452⟩,⟨(R Z2775 u50 50),(R Z7586 u94 94),(R Z2775 u50 50),(R Z2775 u50 50)⟩,Z3774⟩,⟨⟨(R u15 Z739 15),(R Z6023 u4 4),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,Z7075,Z1871,Z1871⟩,(R u114 Z3011 114),Z4792⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5081 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1089,Z6643,Z1089,Z1089⟩,⟨(R Z2214 u44 44),Z7226,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R Z375 u4 4),Z5405,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1306,(R (R Z6794 u4 4) u88 88),Z1306,Z1306⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7499 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3593⟩,⟨⟨(R Z586 u4 4),(R (R Z5793 u38 38) u102 102),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1519,Z6929,Z1519,Z1519⟩,⟨(R u63 Z2826 63),(R Z7715 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3845⟩,⟨⟨(R u15 Z767 15),Z6103,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2015,Z7097,Z2015,Z2015⟩,(R u108 Z3100 108),Z4823⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5161 u38 38) u78 78) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R (R Z6720 u4 4) u94 94),Z1129,Z1129⟩,⟨(R u108 (R u100 Z2283 100) 108),Z7269,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3394⟩,⟨⟨(R u1 Z424 1),(R (R Z5473 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1341,(R Z6816 u4 4),Z1341,Z1341⟩,⟨(R u114 (R u113 Z2568 113) 114),(R (R Z7520 u88 88) u94 94),(R u114 (R u113 Z2568 113) 114),(R u114 (R u113 Z2568 113) 114)⟩,Z3645⟩,⟨⟨(R u108 Z607 108),(R (R Z5810 u38 38) u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6971 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2884,Z7763,Z2884,Z2884⟩,Z3879⟩,⟨⟨(R (R Z911 u81 81) u84 84),Z6211,(R (R Z911 u81 81) u84 84),(R (R Z911 u81 81) u84 84)⟩,⟨(R u100 Z2062 100),Z7133,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3194,Z4893⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4957 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z985 20),(R Z6511 u94 94),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7174 u88 88),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,(R u63 Z3235 63)⟩,⟨⟨Z285,Z5336,Z285,Z285⟩,⟨Z1235,(R Z6751 u4 4),Z1235,Z1235⟩,⟨Z2349,Z7336,Z2349,Z2349⟩,Z3467⟩,⟨⟨Z483,(R (R Z5558 u38 38) u102 102),Z483,Z483⟩,⟨(R u20 Z1409 20),(R Z6871 u4 4),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u114 (R u100 Z2685 100) 114),(R Z7555 u88 88),(R u114 (R u100 Z2685 100) 114),(R u114 (R u100 Z2685 100) 114)⟩,Z3746⟩,⟨⟨Z691,(R Z5955 u4 4),Z691,Z691⟩,⟨(R u100 Z1851 100),Z7050,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z2986 u50 50),(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5030,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,Z6587,Z1077,Z1077⟩,⟨Z2167,(R Z7206 u88 88),Z2167,Z2167⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u79 Z334 79),(R (R Z5386 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1294,(R Z6775 u4 4),Z1294,Z1294⟩,⟨(R Z2397 u78 78),(R Z7409 u88 88),(R Z2397 u78 78),(R Z2397 u78 78)⟩,Z3553⟩,⟨⟨(R u15 Z519 15),Z5640,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,Z6898,Z1490,Z1490⟩,⟨(R u114 Z2790 114),Z7622,(R u114 Z2790 114),(R u114 Z2790 114)⟩,Z3813⟩,⟨⟨(R u79 Z744 79),(R Z6047 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),(R Z7082 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3036 63),Z4797⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5087 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1093,Z6663,Z1093,Z1093⟩,⟨(R u108 Z2223 108),Z7235,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3317⟩,⟨⟨Z380,Z5412,Z380,Z380⟩,⟨Z1317,(R (R Z6798 u4 4) u88 88),Z1317,Z1317⟩,⟨Z2478,(R Z7503 u88 88),Z2478,Z2478⟩,Z3602⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z5797 u38 38) u102 102),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1525,Z6939,Z1525,Z1525⟩,⟨(R u127 Z2852 127),(R Z7729 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3858⟩,⟨⟨(R u79 Z793 79),Z6139,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2027,Z7104,Z2027,Z2027⟩,(R u108 Z3117 108),(R (R Z4840 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5166 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,(R Z6729 u4 4),Z1155,Z1155⟩,⟨(R u108 Z2291 108),Z7276,(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3417⟩,⟨⟨(R u65 Z440 65),(R (R Z5478 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R Z6826 u4 4),Z1370,Z1370⟩,⟨(R u114 (R u113 Z2572 113) 114),(R Z7525 u88 88),(R u114 (R u113 Z2572 113) 114),(R u114 (R u113 Z2572 113) 114)⟩,Z3665⟩,⟨⟨Z618,(R (R Z5814 u38 38) u102 102),Z618,Z618⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6985 u94 94),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2906,Z7829,Z2906,Z2906⟩,Z3885⟩,⟨⟨(R u20 Z926 20),Z6231,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z2073 100),Z7145,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3199,Z4901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4982 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z6527 u94 94),Z1023,Z1023⟩,⟨Z2142,Z7181,Z2142,Z2142⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z5345,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1262,(R Z6757 u4 4),Z1262,Z1262⟩,⟨Z2358,(R Z7351 u94 94),Z2358,Z2358⟩,Z3495⟩,⟨⟨Z495,Z5569,Z495,Z495⟩,⟨Z1423,(R Z6880 u4 4),Z1423,Z1423⟩,⟨(R u49 Z2706 49),(R Z7563 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3760⟩,⟨⟨Z697,(R (R Z5987 u4 4) u94 94),Z697,Z697⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z7057 u94 94),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R Z2991 u50 50),(R Z4765 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5044,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1081,Z6603,Z1081,Z1081⟩,⟨(R u108 Z2173 108),(R Z7212 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z343 79),Z5390,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1298,(R (R Z6779 u4 4) u88 88),Z1298,Z1298⟩,⟨Z2401,(R Z7442 u94 94),Z2401,Z2401⟩,Z3561⟩,⟨⟨(R u79 Z544 79),(R (R Z5676 u38 38) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z6903 u88 88),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R Z2803 u102 102) u117 117),(R Z7636 u94 94),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3820⟩,⟨⟨(R u79 Z751 79),Z6067,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),(R Z7087 u88 88),(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,(R (R Z3068 u115 115) u121 121),Z4805⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5112 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,Z6695,Z1108,Z1108⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z7239 u94 94),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3324⟩,⟨⟨Z394,Z5416,Z394,Z394⟩,⟨Z1328,(R (R Z6803 u4 4) u88 88),Z1328,Z1328⟩,⟨(R u108 Z2493 108),(R Z7509 u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3632⟩,⟨⟨(R u108 Z595 108),(R (R Z5801 u38 38) u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6949 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2872,Z7748,Z2872,Z2872⟩,Z3863⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6159,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2038,(R Z7121 u94 94),Z2038,Z2038⟩,(R u63 Z3128 63),(R (R Z4869 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5190 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z6734 u4 4) u88 88),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2327,Z7290,Z2327,Z2327⟩,Z3434⟩,⟨⟨(R u65 Z449 65),Z5503,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,(R (R Z6836 u4 4) u94 94),Z1382,Z1382⟩,⟨(R u114 (R u113 Z2576 113) 114),(R Z7530 u88 88),(R u114 (R u113 Z2576 113) 114),(R u114 (R u113 Z2576 113) 114)⟩,Z3690⟩,⟨⟨Z643,Z5819,Z643,Z643⟩,⟨(R u114 (R u100 Z1752 100) 114),Z6995,(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩,⟨(R Z2910 u88 88),Z7850,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z4307⟩,⟨⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R Z6367 u88 88),(R (R (R Z965 u81 81) u84 84) u115 115),(R (R (R Z965 u81 81) u84 84) u115 115)⟩,⟨Z2083,Z7154,Z2083,Z2083⟩,Z3211,(R (R (R Z4912 u38 38) u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5000,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1052,Z6547,Z1052,Z1052⟩,⟨Z2146,(R Z7188 u88 88),Z2146,Z2146⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z305 15),Z5351,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1282 u81 81),(R Z6763 u4 4),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2367,Z7380,Z2367,Z2367⟩,Z3515⟩,⟨⟨(R Z507 u78 78),Z5585,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u96 Z1433 96),Z6886,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2755,Z7577,Z2755,Z2755⟩,Z3764⟩,⟨⟨(R u15 Z732 15),(R Z6003 u4 4),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z7068 u88 88),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u114 Z3005 114),Z4786⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5055,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1085,Z6623,Z1085,Z1085⟩,⟨Z2187,Z7220,Z2187,Z2187⟩,(R u127 Z3291 127)⟩,⟨⟨Z353,Z5399,Z353,Z353⟩,⟨Z1302,(R Z6790 u4 4),Z1302,Z1302⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7490 u88 88) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3578⟩,⟨⟨(R u79 Z556 79),Z5702,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1508,Z6914,Z1508,Z1508⟩,⟨(R u63 Z2814 63),Z7685,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3830⟩,⟨⟨(R u15 Z760 15),Z6087,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2001,(R Z7092 u88 88),Z2001,Z2001⟩,(R Z3094 u44 44),(R (R Z4817 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z6714 u4 4),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z7245 u94 94),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3378⟩,⟨⟨(R Z405 u88 88),Z5428,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1336 u94 94),(R Z6808 u4 4),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u49 Z2514 49),(R (R Z7513 u88 88) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3639⟩,⟨⟨Z603,(R (R Z5805 u38 38) u102 102),Z603,Z603⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R Z6956 u88 88),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨Z2880,Z7753,Z2880,Z2880⟩,Z3873⟩,⟨⟨(R Z889 u50 50),Z6195,(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R (R Z2051 u36 36) u38 38),Z7128,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u127 Z3166 127),(R (R Z4873 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5319,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1185,(R Z6740 u4 4),Z1185,Z1185⟩,⟨Z2338,Z7305,Z2338,Z2338⟩,Z3451⟩,⟨⟨Z459,Z5525,Z459,Z459⟩,⟨(R Z1393 u95 95),(R Z6842 u4 4),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2597 49),(R Z7539 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3697⟩,⟨⟨(R u79 Z660 79),Z5833,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1788 u36 36),Z7034,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u49 Z2932 49),(R (R Z4615 u38 38) u102 102)⟩,⟨⟨(R u20 Z971 20),(R Z6391 u88 88),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2108,Z7159,Z2108,Z2108⟩,Z3224,Z4938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4949,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z979 20),(R Z6499 u94 94),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R Z2130 u97 97) u121 121),Z7170,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R Z3229 u94 94)⟩,⟨⟨(R Z270 u38 38),(R (R Z5331 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u20 Z1195 20),(R Z6747 u4 4),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2345,(R Z7317 u88 88),Z2345,Z2345⟩,Z3462⟩,⟨⟨Z475,(R (R Z5555 u38 38) u102 102),Z475,Z475⟩,⟨(R u20 Z1403 20),(R Z6862 u4 4),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u20 Z2665 20),(R Z7550 u88 88),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3716⟩,⟨⟨Z688,Z5869,Z688,Z688⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z7042 u94 94),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,Z2978,Z4747⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5026 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1074 u81 81) u117 117),Z6571,(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨(R u108 Z2163 108),(R Z7203 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z5383 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1288,(R Z6769 u4 4),Z1288,Z1288⟩,⟨Z2386,(R Z7404 u88 88),Z2386,Z2386⟩,Z3536⟩,⟨⟨(R u15 Z513 15),(R (R Z5622 u38 38) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1464,Z6893,Z1464,Z1464⟩,⟨(R (R Z2776 u38 38) u50 50),(R Z7587 u94 94),(R (R Z2776 u38 38) u50 50),(R (R Z2776 u38 38) u50 50)⟩,Z3794⟩,⟨⟨(R u15 Z741 15),(R Z6027 u4 4),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1892 u38 38),Z7076,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R Z3014 u121 121),Z4794⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5083 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1090,Z6647,Z1090,Z1090⟩,⟨(R u108 Z2217 108),(R Z7227 u94 94),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3298 127)⟩,⟨⟨Z377,Z5406,Z377,Z377⟩,⟨Z1307,(R (R (R Z6795 u4 4) u88 88) u94 94),Z1307,Z1307⟩,⟨Z2454,(R Z7500 u88 88),Z2454,Z2454⟩,Z3595⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z5794 u38 38) u102 102),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1520,Z6930,Z1520,Z1520⟩,⟨Z2829,(R Z7716 u94 94),Z2829,Z2829⟩,Z3847⟩,⟨⟨(R u79 Z789 79),(R Z6115 u88 88),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2019,Z7100,Z2019,Z2019⟩,(R u108 Z3107 108),Z4825⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5162 u38 38) u78 78) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1148,(R Z6721 u4 4),Z1148,Z1148⟩,⟨(R u108 (R u100 Z2285 100) 108),Z7272,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3395⟩,⟨⟨(R u1 Z426 1),(R (R Z5474 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R Z6817 u4 4),Z1364,Z1364⟩,⟨(R u114 (R u113 Z2569 113) 114),(R (R Z7521 u88 88) u94 94),(R u114 (R u113 Z2569 113) 114),(R u114 (R u113 Z2569 113) 114)⟩,Z3649⟩,⟨⟨Z608,(R (R Z5811 u38 38) u102 102),Z608,Z608⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6980,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2885,Z7765,Z2885,Z2885⟩,Z3880⟩,⟨⟨Z917,Z6219,Z917,Z917⟩,⟨(R u100 Z2063 100),Z7134,(R u100 Z2063 100),(R u100 Z2063 100)⟩,Z3195,Z4897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4963,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z988 20),(R Z6521 u94 94),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R (R Z2135 u97 97) u121 121),Z7176,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z294 u78 78),Z5337,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1236,(R Z6752 u4 4),Z1236,Z1236⟩,⟨Z2351,Z7340,Z2351,Z2351⟩,Z3488⟩,⟨⟨Z484,Z5562,Z484,Z484⟩,⟨Z1410,(R Z6873 u4 4),Z1410,Z1410⟩,⟨(R u114 (R u100 Z2687 100) 114),(R Z7556 u88 88),(R u114 (R u100 Z2687 100) 114),(R u114 (R u100 Z2687 100) 114)⟩,Z3756⟩,⟨⟨Z693,(R Z5959 u4 4),Z693,Z693⟩,⟨(R u108 (R u100 Z1852 100) 108),Z7051,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R Z2987 u50 50),(R (R (R Z4759 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5033,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1078,Z6591,Z1078,Z1078⟩,⟨Z2169,(R Z7207 u88 88),Z2169,Z2169⟩,Z3264⟩,⟨⟨(R u79 Z335 79),(R (R Z5387 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1295,(R Z6776 u4 4),Z1295,Z1295⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z7410 u88 88),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,Z3557⟩,⟨⟨(R u15 Z531 15),Z5647,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,Z6900,Z1491,Z1491⟩,⟨(R u114 Z2792 114),Z7629,(R u114 Z2792 114),(R u114 Z2792 114)⟩,Z3814⟩,⟨⟨(R u79 Z746 79),Z6051,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,(R Z7083 u88 88),Z1897,Z1897⟩,(R u63 Z3037 63),Z4798⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5093 u38 38) u78 78) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1094,Z6667,Z1094,Z1094⟩,⟨Z2241,Z7236,Z2241,Z2241⟩,Z3318⟩,⟨⟨Z383,Z5413,Z383,Z383⟩,⟨Z1318,(R (R Z6799 u4 4) u88 88),Z1318,Z1318⟩,⟨(R Z2479 u44 44),(R Z7504 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3604⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z5798 u38 38) u102 102),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R Z1526 u32 32),Z6944,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2859,(R Z7730 u94 94),Z2859,Z2859⟩,Z3859⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z6143,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2028,Z7106,Z2028,Z2028⟩,Z3119,Z4843⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5175 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1167,(R Z6730 u4 4),Z1167,Z1167⟩,⟨Z2295,Z7277,Z2295,Z2295⟩,Z3418⟩,⟨⟨(R u65 Z441 65),(R (R Z5479 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,(R (R Z6829 u4 4) u94 94),Z1371,Z1371⟩,⟨(R u114 (R u113 Z2573 113) 114),(R Z7527 u88 88),(R u114 (R u113 Z2573 113) 114),(R u114 (R u113 Z2573 113) 114)⟩,Z3670⟩,⟨⟨(R u15 Z621 15),(R (R Z5815 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),(R Z6989 u94 94),(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,⟨(R Z2907 u88 88),Z7839,(R Z2907 u88 88),(R Z2907 u88 88)⟩,(R (R (R Z4153 u38 38) u78 78) u102 102)⟩,⟨⟨Z943,Z6323,Z943,Z943⟩,⟨(R u100 Z2074 100),Z7149,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3200,Z4902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4988,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,Z6535,Z1046,Z1046⟩,⟨Z2143,Z7185,Z2143,Z2143⟩,(R u63 Z3242 63)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z5348,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1264,(R Z6760 u4 4),Z1264,Z1264⟩,⟨Z2360,Z7359,Z2360,Z2360⟩,Z3496⟩,⟨⟨Z499,Z5571,Z499,Z499⟩,⟨(R u96 Z1426 96),(R Z6881 u4 4),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u49 Z2707 49),(R Z7564 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3761⟩,⟨⟨(R u15 Z727 15),(R Z5991 u4 4),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z7058,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u114 Z3002 114),(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5051,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z6607,Z1082,Z1082⟩,⟨(R u108 Z2174 108),(R Z7213 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z344 79),Z5393,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1299,(R Z6780 u4 4),Z1299,Z1299⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7472,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3572⟩,⟨⟨(R u79 Z550 79),(R (R Z5677 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1497 u94 94) u95 95),Z6905,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2806,(R Z7641 u94 94),Z2806,Z2806⟩,Z3823⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z6071,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),(R Z7088 u88 88),(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,Z3071,Z4809⟩⟩,⟨⟨⟨Z172,(R (R (R Z5118 u38 38) u78 78) u102 102),Z172,Z172⟩,⟨Z1109,Z6703,Z1109,Z1109⟩,⟨(R u108 Z2274 108),(R Z7240 u94 94),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3325⟩,⟨⟨(R Z400 u88 88),Z5417,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1329,(R (R Z6804 u4 4) u88 88),Z1329,Z1329⟩,⟨Z2495,(R Z7510 u88 88),Z2495,Z2495⟩,Z3633⟩,⟨⟨Z599,(R (R Z5802 u38 38) u102 102),Z599,Z599⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R Z6950 u88 88),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨Z2874,Z7750,Z2874,Z2874⟩,Z3864⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6163,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2039,(R Z7125 u94 94),Z2039,Z2039⟩,(R u63 Z3140 63),(R (R Z4870 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5191 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z6735 u4 4),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2328,Z7291,Z2328,Z2328⟩,Z3436⟩,⟨⟨(R u65 Z450 65),Z5506,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1387,(R (R Z6837 u4 4) u94 94),Z1387,Z1387⟩,⟨(R u114 (R u113 Z2577 113) 114),(R Z7532 u88 88),(R u114 (R u113 Z2577 113) 114),(R u114 (R u113 Z2577 113) 114)⟩,Z3691⟩,⟨⟨(R u79 Z656 79),Z5823,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1765,Z7000,Z1765,Z1765⟩,(R Z2911 u88 88),(R (R Z4333 u38 38) u102 102)⟩,⟨⟨(R (R (R Z966 u81 81) u84 84) u115 115),(R Z6371 u88 88),(R (R (R Z966 u81 81) u84 84) u115 115),(R (R (R Z966 u81 81) u84 84) u115 115)⟩,⟨Z2086,Z7155,Z2086,Z2086⟩,Z3215,(R Z4917 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5021 u38 38) u102 102),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1057,Z6555,Z1057,Z1057⟩,⟨Z2153,(R Z7191 u94 94),Z2153,Z2153⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z5354 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1283 u81 81) u121 121),(R Z6764 u4 4),(R (R Z1283 u81 81) u121 121),(R (R Z1283 u81 81) u121 121)⟩,⟨(R Z2369 u38 38),Z7397,(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3517⟩,⟨⟨(R Z508 u78 78),(R (R Z5589 u38 38) u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u96 Z1439 96),(R Z6887 u88 88),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2762,(R Z7581 u94 94),Z2762,Z2762⟩,Z3765⟩,⟨⟨(R u15 Z734 15),(R Z6007 u4 4),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1863 100),Z7069,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u114 Z3008 114),Z4787⟩⟩,⟨⟨⟨Z87,Z5056,Z87,Z87⟩,⟨Z1086,Z6627,Z1086,Z1086⟩,⟨Z2189,Z7223,Z2189,Z2189⟩,(R u127 Z3292 127)⟩,⟨⟨Z356,Z5400,Z356,Z356⟩,⟨Z1303,(R Z6791 u4 4),Z1303,Z1303⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7494 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3579⟩,⟨⟨(R u79 Z557 79),(R (R Z5789 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1510,Z6915,Z1510,Z1510⟩,⟨(R u63 Z2815 63),(R Z7694 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3831⟩,⟨⟨(R u15 Z762 15),Z6091,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2004,(R Z7093 u88 88),Z2004,Z2004⟩,(R Z3095 u44 44),Z4819⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R (R Z5158 u38 38) u78 78) u102 102),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z6715 u4 4),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z7246 u94 94),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3380⟩,⟨⟨Z406,(R (R Z5434 u38 38) u102 102),Z406,Z406⟩,⟨(R Z1337 u94 94),(R Z6811 u4 4),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2515 49),(R (R Z7515 u88 88) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3641⟩,⟨⟨(R u108 Z604 108),(R (R Z5806 u38 38) u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z6957 u88 88),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨Z2881,Z7755,Z2881,Z2881⟩,Z3874⟩,⟨⟨Z907,Z6199,Z907,Z907⟩,⟨(R (R Z2052 u36 36) u38 38),Z7129,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z3177,(R (R Z4874 u38 38) u102 102)⟩⟩,⟨⟨⟨Z247,Z5324,Z247,Z247⟩,⟨(R u20 Z1188 20),(R Z6742 u4 4),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2339,(R Z7308 u88 88),Z2339,Z2339⟩,Z3452⟩,⟨⟨Z460,(R (R Z5551 u38 38) u102 102),Z460,Z460⟩,⟨Z1394,(R Z6844 u4 4),Z1394,Z1394⟩,⟨(R u49 Z2610 49),(R Z7543 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3699⟩,⟨⟨(R Z669 u78 78),Z5835,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1789 u36 36),Z7037,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2965,(R Z4733 u78 78)⟩,⟨⟨(R u20 Z972 20),(R Z6399 u88 88),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2109,Z7160,Z2109,Z2109⟩,(R Z3225 u94 94),Z4939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22855 ok22855)
