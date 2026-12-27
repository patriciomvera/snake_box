import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s25707 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870334929666092) (lf 57349) (lf 57349)) (node (lf 417827) (lf 116561118134336) (lf 417827) (lf 417827)) (node (lf 64327672045651) (lf 9932767252) (lf 64327672045651) (lf 64327672045651)) (lf 70926889492573)) (node (node (lf 5033271307) (lf 102264245534736) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898317) (lf 14966489108) (lf 33538124898317) (lf 33538124898317)) (node (lf 1135028616763703452) (lf 1062939679261524004) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3350935)) (node (node (lf 14161191059) (lf 8855211860285916020764) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418967) (lf 14966734898) (lf 135801968418967) (lf 135801968418967)) (node (lf 16846266603) (lf 15838576700) (lf 16846266603) (lf 16846266603)) (lf 3506497)) (node (node (lf 8043618171440365453450) (lf 7822203208151649861676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459221260487139394) (lf 122609640030276) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16846315699) (lf 134148203872326) (lf 16846315699) (lf 16846315699)) (lf 3449251))) (node (node (node (lf 1204359) (lf 927848738104918074) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 138552290541646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16443482325) (lf 1098959680724140052) (lf 16443482325) (lf 16443482325)) (lf 139104664527069)) (node (node (lf 9887652990688889487364) (lf 7822176175558769311768) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129753983303820) (lf 12819136548) (lf 129753983303820) (lf 129753983303820)) (node (lf 1990885) (lf 91264028999718) (lf 1990885) (lf 1990885)) (lf 3375389)) (node (node (lf 117108525670547) (lf 7822284264148849655836) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 778320) (lf 1531963) (lf 1531963)) (node (lf 16980484331) (lf 13556842570) (lf 16980484331) (lf 16980484331)) (lf 3293515)) (node (node (lf 121506840682637) (lf 9298023798844391161900) (lf 121506840682637) (lf 121506840682637)) (node (lf 13893197963) (lf 1004418179181199434) (lf 13893197963) (lf 13893197963)) (lf 16712114389) (lf 3506559))) (node (node (node (lf 1220741) (lf 1080977167783411747) (lf 1220741) (lf 1220741)) (node (lf 8486322024707362447522) (lf 9298276037806919712880) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 136353804877976) (lf 111061680865316) (lf 136353804877976) (lf 136353804877976)) (lf 2105567)) (node (node (lf 6346382602072256233604) (lf 100065759117336) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 1004423674189283364) (lf 1466419) (lf 1466419)) (node (lf 7047258181) (lf 129753781469226) (lf 7047258181) (lf 7047258181)) (lf 3162407)) (node (node (lf 10268893319) (lf 6715389554328785485864) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860077) (lf 122607492366386) (lf 68723570860077) (lf 68723570860077)) (node (lf 16175194343) (lf 134156257230956) (lf 16175194343) (lf 16175194343)) (lf 3539291)) (node (node (lf 86441664369572614215221262) (lf 7822284278442500816950) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535523139655) (lf 90169349013516) (lf 44535523139655) (lf 44535523139655)) (lf 16577880247) (lf 756694358065217564))) (node (node (node (lf 1187975) (lf 16912769148) (lf 1187975) (lf 1187975)) (node (lf 90068884532266470469812234) (lf 76972189843468) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1810525) (lf 945846087204765732) (lf 1810525) (lf 1810525)) (lf 8658034801)) (node (node (lf 7600842263877932630150) (lf 131951596797976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443138197) (lf 122606687420454) (lf 16443138197) (lf 16443138197)) (node (lf 16040911015) (lf 557112) (lf 16040911015) (lf 16040911015)) (lf 3227955)) (node (node (lf 10805780629) (lf 9297996775047603634216) (lf 10805780629) (lf 10805780629)) (node (lf 11806208975238779568160) (lf 134155384815672) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175186156) (lf 134148203774012) (lf 16175186156) (lf 16175186156)) (lf 3195245)) (node (node (lf 2214830105) (lf 105565599039546) (lf 2214830105) (lf 2214830105)) (node (lf 1728595) (lf 801717703512834060) (lf 1728595) (lf 1728595)) (lf 8389615707) (lf 878304193193394216)))) (node (node (node (node (lf 548869) (lf 1080958479508570156) (lf 548869) (lf 548869)) (node (lf 1466531) (lf 131954281152576) (lf 1466531) (lf 1466531)) (node (lf 64327135158293) (lf 129752305074196) (lf 64327135158293) (lf 64327135158293)) (lf 68726792364093)) (node (node (lf 10403029131) (lf 117657408552976) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723173) (lf 122605479100436) (lf 59927477723173) (lf 59927477723173)) (node (lf 778319) (lf 8707628905994274553894) (lf 778319) (lf 778319)) (lf 3375377)) (node (node (lf 14161240211) (lf 95667980976156) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220062870) (lf 1564732) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16846250187) (lf 655428) (lf 16846250187) (lf 16846250187)) (lf 3195205)) (node (node (lf 33537050976269) (lf 100067101294636) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565910645915652) (lf 129757338239044) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727597867123) (lf 1098989367538090058) (lf 68727597867123) (lf 68727597867123)) (lf 3219847))) (node (node (node (lf 1597579) (lf 1080966176089964602) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 136353669906516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1761367) (lf 9003001981259928535060) (lf 1761367) (lf 1761367)) (lf 1153060609606910172)) (node (node (lf 86321394720907) (lf 9297915701458217795608) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841409253391) (lf 105014366765092) (lf 25841409253391) (lf 25841409253391)) (node (lf 1990887) (lf 91264834371622) (lf 1990887) (lf 1990887)) (lf 3522845)) (node (node (lf 10268876933) (lf 9298023790048298139676) (lf 10268876933) (lf 10268876933)) (node (lf 94905178124558541550665754) (lf 14765514844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139104396091565) (lf 852048) (lf 139104396091565) (lf 139104396091565)) (lf 3244369)) (node (node (lf 990879889489084564) (lf 8855392013067104190508) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129206509461643) (lf 1099000918181838922) (lf 129206509461643) (lf 129206509461643)) (lf 9298276040563618513108) (lf 878301992559493136))) (node (node (node (lf 11074183301) (lf 14228676692) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 1004384090159480844) (lf 1384489) (lf 1384489)) (node (lf 67626072694859) (lf 11006705700) (lf 67626072694859) (lf 67626072694859)) (lf 2056415)) (node (node (lf 5301723147) (lf 7084387477402337886232) (lf 5301723147) (lf 5301723147)) (node (lf 12282388627) (lf 1099000915631702052) (lf 12282388627) (lf 12282388627)) (node (lf 7315693605) (lf 1062942977796014122) (lf 7315693605) (lf 7315693605)) (lf 3162411)) (node (node (lf 12282159239) (lf 94569274638376) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 1062972119552196658) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943791) (lf 115454224334904) (lf 16040943791) (lf 16040943791)) (lf 3514795)) (node (node (lf 1564833) (lf 9298023804341949300790) (lf 1564833) (lf 1564833)) (node (lf 61028197556295) (lf 93467883945996) (lf 61028197556295) (lf 61028197556295)) (lf 9150697582724241866934) (lf 837759151358033948))) (node (node (node (lf 11342585989) (lf 7084234350616960499728) (lf 11342585989) (lf 11342585989)) (node (lf 102815948431499) (lf 122604942393356) (lf 102815948431499) (lf 102815948431499)) (node (lf 68725718556701) (lf 1098968476817063972) (lf 68725718556701) (lf 68725718556701)) (lf 17249050865)) (node (node (lf 1225023081257508878) (lf 6346436651858344083484) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 16376021140) (lf 11409285162) (lf 16376021140) (lf 16376021140)) (node (lf 66528037642341) (lf 14093533240) (lf 66528037642341) (lf 66528037642341)) (lf 3424567)) (node (node (lf 3959660571) (lf 105564391079976) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 14965932092) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990771) (lf 134148203790404) (lf 1990771) (lf 1990771)) (lf 3342701)) (node (node (lf 4362346521) (lf 113262180548666) (lf 4362346521) (lf 4362346521)) (node (lf 102158438020456222074355730) (lf 738671707312914452) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16980599019) (lf 954870334661230632)))) (node (node (node (node (lf 155659) (lf 13087653934) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 9298239982621621616704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 64327135043605) (lf 1098959680723943444) (lf 64327135043605) (lf 64327135043605)) (lf 114852675792889672121417788)) (node (node (lf 13624270987) (lf 6715317487938654404632) (lf 13624270987) (lf 13624270987)) (node (lf 11068532865973856010252) (lf 1004413777510744084) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 843877) (lf 11140628518) (lf 843877) (lf 843877)) (lf 3277077)) (node (node (lf 46731190542357) (lf 9150404801462079504412) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023607) (lf 778308) (lf 66524816023607) (lf 66524816023607)) (node (lf 1941613) (lf 15838576708) (lf 1941613) (lf 1941613)) (lf 3342661)) (node (node (lf 85837127537679366701088780) (lf 102266124582956) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663051) (lf 115455096930374) (lf 1663051) (lf 1663051)) (node (lf 13724918087124272316500) (lf 1098993765584797778) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3441021))) (node (node (node (lf 1089541) (lf 12886237248) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 136353804124246) (lf 127005338443943) (lf 127005338443943)) (node (lf 1108007568553951382) (lf 8707610890496253411364) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1056879)) (node (node (lf 11610988683) (lf 94568200896536) (lf 11610988683) (lf 11610988683)) (node (lf 96218744414351) (lf 90166329376804) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925283) (lf 8707854085975643488294) (lf 1925283) (lf 1925283)) (lf 3490079)) (node (node (lf 14295408773) (lf 9298113862040845713436) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998078634) (lf 1826920) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980484269) (lf 14093713490) (lf 16980484269) (lf 16980484269)) (lf 3424597)) (node (node (lf 270363) (lf 136350985551916) (lf 270363) (lf 270363)) (node (lf 15906463885) (lf 1062972121699680338) (lf 15906463885) (lf 15906463885)) (lf 8121147447) (lf 13087408144))) (node (node (node (lf 4764917767) (lf 1135024766928781398) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999397) (lf 860280996711710732) (lf 57728185999397) (lf 57728185999397)) (node (lf 138003542139091) (lf 90163980468260) (lf 138003542139091) (lf 138003542139091)) (lf 2023615)) (node (node (lf 9731956871) (lf 8855301930079440338968) (lf 9731956871) (lf 9731956871)) (node (lf 16308920467) (lf 122606687027238) (lf 16308920467) (lf 16308920467)) (node (lf 16443613413) (lf 11945836594) (lf 16443613413) (lf 16443613413)) (lf 3391789)) (node (node (lf 1253401) (lf 6863008542915004121128) (lf 1253401) (lf 1253401)) (node (lf 516155) (lf 14965833784) (lf 516155) (lf 516155)) (node (lf 1974385) (lf 134148203774008) (lf 1974385) (lf 1974385)) (lf 3309923)) (node (node (lf 1564827) (lf 9150539923744552026166) (lf 1564827) (lf 1564827)) (node (lf 122059683872910) (lf 9395732492) (lf 122059683872910) (lf 122059683872910)) (lf 13872528070710259515448) (lf 13087506460))) (node (node (node (lf 1384581) (lf 6715371526736136437776) (lf 1384581) (lf 1384581)) (node (lf 8633913991695816810658) (lf 1062926485121916940) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 121510733455517) (lf 909817291662245924) (lf 121510733455517) (lf 121510733455517)) (lf 17248952513)) (node (node (lf 1204243) (lf 7822176177757792567324) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 122606955495466) (lf 1499191) (lf 1499191)) (node (lf 13282196222757368004648) (lf 16375513144) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3522875)) (node (node (lf 10537361547) (lf 113260972589096) (lf 10537361547) (lf 10537361547)) (node (lf 140750441922720) (lf 129757338239036) (lf 140750441922720) (lf 140750441922720)) (node (lf 7718199347) (lf 134148203872324) (lf 7718199347) (lf 7718199347)) (lf 3539313)) (node (node (lf 12953329821) (lf 117660227125306) (lf 12953329821) (lf 12953329821)) (node (lf 120410953375891) (lf 91269397528596) (lf 120410953375891) (lf 120410953375891)) (lf 16846315707) (lf 1080956280485314600)))) (node (node (node (node (lf 1204357) (lf 12215148598) (lf 1204357) (lf 1204357)) (node (lf 11342749829) (lf 117661569302606) (lf 11342749829) (lf 11342749829)) (node (lf 14295916693) (lf 990873288056537108) (lf 14295916693) (lf 14295916693)) (lf 139105067180253)) (node (node (lf 7453250302387237781643) (lf 6346436649659320827928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 1099000914557960212) (lf 130303739076749) (lf 130303739076749)) (node (lf 942187) (lf 11140923430) (lf 942187) (lf 942187)) (lf 3424537)) (node (node (lf 10182981046450943836164) (lf 102265050841116) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953443865) (lf 13557555274) (lf 35737953443865) (lf 35737953443865)) (node (lf 13429788193594314407980) (lf 852038) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3293511)) (node (node (lf 121506572230805) (lf 7822284272944942678060) (lf 121506572230805) (lf 121506572230805)) (node (lf 12175328519691862294538) (lf 129749620613190) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16443662549) (lf 3383707))) (node (node (node (lf 2483200005) (lf 1135012670153392192) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 138553095848026) (lf 100617059360903) (lf 100617059360903)) (node (lf 16711868569) (lf 11006312484) (lf 16711868569) (lf 16711868569)) (lf 115457138689183988937637950)) (node (node (lf 11611021453) (lf 6863008534118911098904) (lf 11611021453) (lf 11611021453)) (node (lf 1071961176664260774) (lf 1004413778584485924) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929278100447367282850) (lf 11409080362) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227941)) (node (node (lf 3691192343) (lf 136349911810076) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026797) (lf 16376127604) (lf 35738222026797) (lf 35738222026797)) (node (lf 7584210991) (lf 129757136912476) (lf 7584210991) (lf 7584210991)) (lf 3359067)) (node (node (lf 221199) (lf 9298113871936450363438) (lf 221199) (lf 221199)) (node (lf 15839346828) (lf 1062972122370768988) (lf 15839346828) (lf 15839346828)) (lf 16712130791) (lf 878307490654584856))) (node (node (node (lf 1368199) (lf 1135026965952036954) (lf 1368199) (lf 1368199)) (node (lf 32438747504683) (lf 1004400582834143244) (lf 32438747504683) (lf 32438747504683)) (node (lf 8191345281055680184474) (lf 909817289648865316) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445859000902036996286)) (node (node (lf 13892706443) (lf 9150512885654113337368) (lf 13892706443) (lf 13892706443)) (node (lf 133603213598867) (lf 1004413778718703654) (lf 133603213598867) (lf 133603213598867)) (node (lf 1892455) (lf 120958225186866) (lf 1892455) (lf 1892455)) (lf 3440943)) (node (node (lf 10268893333) (lf 8855256902879259574312) (lf 10268893333) (lf 10268893333)) (node (lf 1564859) (lf 122609640030264) (lf 1564859) (lf 1564859)) (node (lf 13577380161132323242064) (lf 5369266236) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3260777)) (node (node (lf 1564815) (lf 136351656640566) (lf 1564815) (lf 1564815)) (node (lf 62127843434513) (lf 120955675049996) (lf 62127843434513) (lf 62127843434513)) (lf 16712130805) (lf 878296496611885096))) (node (node (node (lf 1384601) (lf 94567664025616) (lf 1384601) (lf 1384601)) (node (lf 1417261) (lf 1004392886789505044) (lf 1417261) (lf 1417261)) (node (lf 16980353237) (lf 945846088681275428) (lf 16980353237) (lf 16980353237)) (lf 3219847)) (node (node (lf 5570453523) (lf 6862963500321660567580) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 1004423674591936554) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315742795) (lf 655420) (lf 7315742795) (lf 7315742795)) (lf 3375425)) (node (node (lf 14698111123) (lf 131952670539816) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 111057050353732) (lf 614467) (lf 614467)) (node (lf 16443662515) (lf 1098999263142838340) (lf 16443662515) (lf 16443662515)) (lf 3309941)) (node (node (lf 1335331) (lf 9298239979323086733370) (lf 1335331) (lf 1335331)) (node (lf 8929206032956583854226) (lf 9932570644) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 9298289549712696230074) (lf 819749701120606252))))) (node (node (node (node (node (lf 90117) (lf 981879287706239020) (lf 90117) (lf 90117)) (node (lf 1351843) (lf 9150539929242110165056) (lf 1351843) (lf 1351843)) (node (lf 51132995624981) (lf 115458653700116) (lf 51132995624981) (lf 51132995624981)) (lf 68727329366109)) (node (node (lf 2885804043) (lf 105562780467216) (lf 2885804043) (lf 2885804043)) (node (lf 59927477723179) (lf 1004400583371014164) (lf 59927477723179) (lf 59927477723179)) (node (lf 1826911) (lf 1098968476817358884) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 12013723795) (lf 9150359765465805717532) (lf 12013723795) (lf 12013723795)) (node (lf 855784546461073558) (lf 516152) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15906726091) (lf 16375513148) (lf 15906726091) (lf 15906726091)) (lf 3522881)) (node (node (lf 1286173) (lf 6863008545114027376684) (lf 1286173) (lf 1286173)) (node (lf 1459212463387459588) (lf 122610311200836) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16309182643) (lf 990907372917112902) (lf 16309182643) (lf 16309182643)) (lf 3506553))) (node (node (node (lf 1597575) (lf 981891933633462330) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 117661971955796) (lf 1368103) (lf 1368103)) (node (lf 14832803989) (lf 8117513229723985657876) (lf 14832803989) (lf 14832803989)) (lf 9445872513900345131228)) (node (node (lf 9887652997286160605194) (lf 92369177608216) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1062944631225090188) (lf 11006631972) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1876163) (lf 909818389160493094) (lf 1876163) (lf 1876163)) (lf 3391773)) (node (node (lf 14295408787) (lf 105563585773596) (lf 14295408787) (lf 14295408787)) (node (lf 33539064487979) (lf 1826896) (lf 33539064487979) (lf 33539064487979)) (node (lf 15906726061) (lf 134153975529546) (lf 15906726061) (lf 15906726061)) (lf 3490127)) (node (node (lf 121506572181645) (lf 7822347323339725979692) (lf 121506572181645) (lf 121506572181645)) (node (lf 15772377291) (lf 990902975072010314) (lf 15772377291) (lf 15772377291)) (lf 16980549861) (lf 878287698908119056))) (node (node (node (lf 1351813) (lf 1135020368882270286) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 122606687084582) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794139) (lf 11006509092) (lf 1794139) (lf 1794139)) (lf 2105535)) (node (node (lf 1171471) (lf 8855256894083166552088) (lf 1171471) (lf 1171471)) (node (lf 11289920813158002606098) (lf 105014367158308) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7047258149) (lf 134151828045866) (lf 7047258149) (lf 7047258149)) (lf 3211559)) (node (node (lf 12282175639) (lf 7084324435803647606824) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860061) (lf 122607492431922) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175194319) (lf 97860561862706) (lf 16175194319) (lf 16175194319)) (lf 3244381)) (node (node (lf 1319067) (lf 105565330604086) (lf 1319067) (lf 1319067)) (node (lf 61028331806795) (lf 738667308461096972) (lf 61028331806795) (lf 61028331806795)) (lf 16577781975) (lf 878294296783290396))) (node (node (node (lf 11342651527) (lf 16913031292) (lf 11342651527) (lf 11342651527)) (node (lf 102816082665643) (lf 122604942295052) (lf 102816082665643) (lf 102816082665643)) (node (lf 68725718605909) (lf 990882084149559332) (lf 68725718605909) (lf 68725718605909)) (lf 8658034753)) (node (node (lf 1187857) (lf 136349643374616) (lf 1187857) (lf 1187857)) (node (lf 16443023509) (lf 1062972118746890278) (lf 16443023509) (lf 16443023509)) (node (lf 16577781927) (lf 573496) (lf 16577781927) (lf 16577781927)) (lf 3309875)) (node (node (lf 1253525) (lf 7822284270745919422504) (lf 1253525) (lf 1253525)) (node (lf 11806492703664705601592) (lf 6375899196) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 140753663541484) (lf 990907372917112892) (lf 140753663541484) (lf 140753663541484)) (lf 3244397)) (node (node (lf 2214830097) (lf 8855301948771138011194) (lf 2214830097) (lf 2214830097)) (node (lf 50033618231379) (lf 76969840934924) (lf 50033618231379) (lf 50033618231379)) (lf 8389615675) (lf 864783498371137576)))) (node (node (node (node (lf 90119) (lf 878301994572759086) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 136352327729216) (lf 1351717) (lf 1351717)) (node (lf 64327672045637) (lf 134150351650836) (lf 64327672045637) (lf 64327672045637)) (lf 114852675792889672658419804)) (node (node (lf 11476770955) (lf 119856431841296) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 122605479165972) (lf 59926403915789) (lf 59926403915789)) (node (lf 1827035) (lf 97867675353126) (lf 1827035) (lf 1827035)) (lf 3457297)) (node (node (lf 14161436819) (lf 6863008536317934354460) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 778300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16846250155) (lf 14093533252) (lf 16846250155) (lf 16846250155)) (lf 3227973)) (node (node (lf 51129237020685) (lf 9150404810258172526636) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736550504854511682) (lf 134153237332036) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727597867109) (lf 9002956974950468698186) (lf 68727597867109) (lf 68727597867109)) (lf 3375485))) (node (node (node (lf 1335443) (lf 1135009371618508858) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 138552693194836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12618104422856248672278) (lf 1098959680724336660) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1139548161054703836)) (node (node (lf 9731940491) (lf 6715389545532692463640) (lf 9731940491) (lf 9731940491)) (node (lf 11142112669538808283150) (lf 90166329311268) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1892547) (lf 1062940778772856870) (lf 1892547) (lf 1892547)) (lf 3359007)) (node (node (lf 14295441557) (lf 113260167282716) (lf 14295441557) (lf 14295441557)) (node (lf 94905178124558541550600218) (lf 14967079004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16175177901) (lf 15838576720) (lf 16175177901) (lf 16175177901)) (lf 3162451)) (node (node (lf 990879889489084556) (lf 117659287601196) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8634058124478159274122) (lf 122609640030288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023543) (lf 837759150552727568))) (node (node (node (lf 1105927) (lf 981902379597906006) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 738667311078342668) (lf 31338833174565) (lf 31338833174565)) (node (lf 104576584825608357357961242) (lf 129753378816036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056383)) (node (node (lf 5301723143) (lf 9297996766251510611992) (lf 5301723143) (lf 5301723143)) (node (lf 16308953267) (lf 1004396186532397094) (lf 16308953267) (lf 16308953267)) (node (lf 7852564549) (lf 909820588183748650) (lf 7852564549) (lf 7852564549)) (lf 3244331)) (node (node (lf 14429642887) (lf 8855211866882985787432) (lf 14429642887) (lf 14429642887)) (node (lf 68723570745373) (lf 1099000916571226162) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911055) (lf 129749620326456) (lf 16040911055) (lf 16040911055)) (lf 3162467)) (node (node (lf 1826977) (lf 113261912113206) (lf 1826977) (lf 1826977)) (node (lf 100949364644900102929465358) (lf 765688906225369100) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2039929) (lf 864780749122306076))) (node (node (node (lf 1187973) (lf 83572547584016) (lf 1187973) (lf 1187973)) (node (lf 102816082649227) (lf 1004418175020449804) (lf 102816082649227) (lf 102816082649227)) (node (lf 1567320846287716436) (lf 90166933372964) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 17249050817)) (node (node (lf 9731956877) (lf 6715371533333206204444) (lf 9731956877) (lf 9731956877)) (node (lf 134152365310100) (lf 14966669354) (lf 134152365310100) (lf 134152365310100)) (node (lf 66528037642281) (lf 14764703800) (lf 66528037642281) (lf 66528037642281)) (lf 3359035)) (node (node (lf 6107144219) (lf 8855301938875533361192) (lf 6107144219) (lf 6107144219)) (node (lf 12953567392) (lf 122609640030268) (lf 12953567392) (lf 12953567392)) (node (lf 7852679251) (lf 111056043720772) (lf 7852679251) (lf 7852679251)) (lf 3285391)) (node (node (lf 4362346513) (lf 8043735281518988918842) (lf 4362346513) (lf 4362346513)) (node (lf 120410953392339) (lf 7748371182666264117268) (lf 120410953392339) (lf 120410953392339)) (lf 16980599003) (lf 981877088682983464)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864791194952532022) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 9298276011418640646208) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12544308438262509879316) (lf 1098959680723976212) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 114852675792886373586534460)) (node (node (lf 11476885643) (lf 7084252369413516525592) (lf 11476885643) (lf 11476885643)) (node (lf 95119232770189) (lf 122605479264276) (lf 95119232770189) (lf 95119232770189)) (node (lf 876645) (lf 11140726822) (lf 876645) (lf 876645)) (lf 3293461)) (node (node (lf 46731190509573) (lf 9297978754052024352796) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772715033) (lf 1826884) (lf 31339772715033) (lf 31339772715033)) (node (lf 68727060930605) (lf 16375513156) (lf 68727060930605) (lf 68727060930605)) (lf 3162439)) (node (node (lf 85837127663781805736280084) (lf 8855274919476792344620) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328519692063694914) (lf 122609640030278) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13724936101522781798484) (lf 1099008059235991656) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 13087801408) (lf 1409392645) (lf 1409392645)) (node (lf 100616656707719) (lf 138552827412566) (lf 100616656707719) (lf 100616656707719)) (node (lf 1761493) (lf 93469494558756) (lf 1761493) (lf 1761493)) (lf 1056863)) (node (node (lf 9731940485) (lf 8855211858086892765208) (lf 9731940485) (lf 9731940485)) (node (lf 131403384971431) (lf 122606552907812) (lf 131403384971431) (lf 131403384971431)) (node (lf 1990851) (lf 11408965674) (lf 1990851) (lf 1990851)) (lf 3522847)) (node (node (lf 7822122132367603810436) (lf 117658213859356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1126004372998078618) (lf 15839256684) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298240007368016167084) (lf 129756465823826) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408215)) (node (node (lf 270351) (lf 138550008840236) (lf 270351) (lf 270351)) (node (lf 15906611341) (lf 1098993765584617535) (lf 15906611341) (lf 15906611341)) (lf 7986798679) (lf 1134996725959720976))) (node (node (node (lf 4765048839) (lf 14631067738) (lf 4765048839) (lf 4765048839)) (node (lf 11342766245) (lf 12818939916) (lf 11342766245) (lf 11342766245)) (node (lf 138003542139083) (lf 990882084149461028) (lf 138003542139083) (lf 138003542139083)) (lf 1958111)) (node (node (lf 11745239183) (lf 9150449835259330035736) (lf 11745239183) (lf 11745239183)) (node (lf 102816619585683) (lf 122606687060006) (lf 102816619585683) (lf 102816619585683)) (node (lf 15906676901) (lf 11945869362) (lf 15906676901) (lf 15906676901)) (lf 3457325)) (node (node (lf 1261025489527685140) (lf 7084369471799921393704) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 516151) (lf 14965850168) (lf 516151) (lf 516151)) (node (lf 62129856946281) (lf 1098993765584617528) (lf 62129856946281) (lf 62129856946281)) (lf 3342691)) (node (node (lf 1826971) (lf 9298113876334496874550) (lf 1826971) (lf 1826971)) (node (lf 1071978770998050958) (lf 9395798028) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 13872496543863466164280) (lf 1134996726765027356))) (node (node (node (lf 11342651537) (lf 92368640737296) (lf 11342651537) (lf 11342651537)) (node (lf 8633859947400709554314) (lf 1062972117002059788) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16980353243) (lf 9002920925262728740900) (lf 16980353243) (lf 16980353243)) (lf 1157563659344281792)) (node (node (lf 1812111379) (lf 92369446043676) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796967) (lf 122606955561002) (lf 31339772796967) (lf 31339772796967)) (node (lf 13282196226605860044840) (lf 557116) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3178813)) (node (node (lf 12550643867) (lf 116559507521576) (lf 12550643867) (lf 12550643867)) (node (lf 140750441922720) (lf 134155384815676) (lf 140750441922720) (lf 140750441922720)) (node (lf 16577896691) (lf 990907372917112900) (lf 16577896691) (lf 16577896691)) (lf 3178869)) (node (node (lf 12953329817) (lf 131953878499386) (lf 12953329817) (lf 12953329817)) (node (lf 8929206034056162730178) (lf 747678907372978196) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16846250203) (lf 1116985077504344104)))) (node (node (node (node (lf 1335429) (lf 13087719478) (lf 1335429) (lf 1335429)) (node (lf 15369314469) (lf 119860592590926) (lf 15369314469) (lf 15369314469)) (node (lf 134705007206611) (lf 81370840334356) (lf 134705007206611) (lf 134705007206611)) (lf 141304224719085)) (node (node (lf 1155085) (lf 6715371531134182948888) (lf 1155085) (lf 1155085)) (node (lf 95119165653132) (lf 1004393987374891044) (lf 95119165653132) (lf 95119165653132)) (node (lf 106994141370981130044981282) (lf 129753513033766) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473689)) (node (node (lf 10182981046451145187332) (lf 8855274910680699322396) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524816023593) (lf 13556768842) (lf 66524816023593) (lf 66524816023593)) (node (lf 13429788191944845590572) (lf 15838576710) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162443)) (node (node (lf 121506572230797) (lf 105564659515436) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291233317385788735498) (lf 134148203790399) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 139104933028053) (lf 3408255))) (node (node (node (lf 4630683653) (lf 981897981551394894) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 136355548954736) (lf 127005875364007) (lf 127005875364007)) (node (lf 2040021) (lf 11006345252) (lf 2040021) (lf 2040021)) (lf 2105595)) (node (node (lf 10537246853) (lf 7084369463003828371480) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664260750) (lf 122606553006116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1876069) (lf 11409162282) (lf 1876069) (lf 1876069)) (lf 3260709)) (node (node (lf 5838675991) (lf 138548935098396) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 16375513183) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449927759) (lf 134155183489116) (lf 7449927759) (lf 7449927759)) (lf 3391835)) (node (node (lf 778267) (lf 7084387493895012302902) (lf 778267) (lf 778267)) (node (lf 129757137682572) (lf 1099000919389798492) (lf 129757137682572) (lf 129757137682572)) (lf 16712130775) (lf 13087473688))) (node (node (node (lf 11208351879) (lf 16107462768) (lf 11208351879) (lf 11208351879)) (node (lf 25841543503883) (lf 122604942196748) (lf 25841543503883) (lf 25841543503883)) (node (lf 9224371956933029675162) (lf 90165322678308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658067577)) (node (node (lf 11745222791) (lf 116558433779736) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 122606687223846) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7047274567) (lf 11946229810) (lf 7047274567) (lf 7047274567)) (lf 3457327)) (node (node (lf 10268893333) (lf 9150404808059149271080) (lf 10268893333) (lf 10268893333)) (node (lf 1564855) (lf 122610311200824) (lf 1564855) (lf 1564855)) (node (lf 13577380161132323209296) (lf 115454224400444) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3309929)) (node (node (lf 1826959) (lf 9150666024534118629430) (lf 1826959) (lf 1826959)) (node (lf 184725470322766) (lf 9396092940) (lf 184725470322766) (lf 184725470322766)) (lf 17249018101) (lf 878297596123529256))) (node (node (node (lf 756688309946728580) (lf 7084369458605781860368) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 33538124898341) (lf 1004393986301149204) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832803997) (lf 9002956954059747770404) (lf 14832803997) (lf 14832803997)) (lf 3285391)) (node (node (lf 10134659219) (lf 7084324429206577840156) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 1062972119015325738) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315742763) (lf 14093533244) (lf 7315742763) (lf 7315742763)) (lf 3408193)) (node (node (lf 12550627467) (lf 136350717116456) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 122609103093828) (lf 680003) (lf 680003)) (node (lf 16577880275) (lf 129749620686916) (lf 16577880275) (lf 16577880275)) (lf 3252619)) (node (node (lf 303139) (lf 9298276008120105762874) (lf 303139) (lf 303139)) (node (lf 8929206034056095482002) (lf 9932603412) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2072701) (lf 878301994438541356))))) (node (node (node (node (node (lf 155653) (lf 11544059948) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 9298113881832055013440) (lf 1368227) (lf 1368227)) (node (lf 64327135158341) (lf 120956211920916) (lf 64327135158341) (lf 64327135158341)) (lf 68727329366077)) (node (node (lf 5033517067) (lf 9150449830861283524624) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964941) (lf 122605479067668) (lf 59926403964941) (lf 59926403964941)) (node (lf 778331) (lf 93469628776486) (lf 778331) (lf 778331)) (lf 3293453)) (node (node (lf 14161207443) (lf 9297933718055750565916) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161190) (lf 1564728) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15906726059) (lf 573508) (lf 15906726059) (lf 15906726059)) (lf 3547567)) (node (node (lf 51129237069845) (lf 7084369473998944649260) (lf 51129237069845) (lf 51129237069845)) (node (lf 1459221259480481796) (lf 12818645060) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9224480056519836713138) (lf 1098993765584617542) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539321))) (node (node (node (lf 1204363) (lf 12483584058) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 119860995244116) (lf 30239724216359) (lf 30239724216359)) (node (lf 16443416725) (lf 945837292588253204) (lf 16443416725) (lf 16443416725)) (lf 1153060609606975724)) (node (node (lf 9887652997285959254020) (lf 8855193843688383250456) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 129753983254668) (lf 14966620196) (lf 129753983254668) (lf 129753983254668)) (node (lf 1876131) (lf 990883183661121574) (lf 1876131) (lf 1876131)) (lf 3473693)) (node (node (lf 10537345173) (lf 8855301932278463594524) (lf 10537345173) (lf 10537345173)) (node (lf 32439015923739) (lf 14094426194) (lf 32439015923739) (lf 32439015923739)) (node (lf 16175177957) (lf 14093533264) (lf 16175177957) (lf 16175177957)) (lf 3178833)) (node (node (lf 720662262378037388) (lf 113261241024556) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14698504331) (lf 1004423676739420234) (lf 14698504331) (lf 14698504331)) (lf 16980549845) (lf 774708755769425936))) (node (node (node (lf 10000375941) (lf 14227767331) (lf 10000375941) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 1826879) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51133398278219) (lf 115459727441956) (lf 51133398278219) (lf 51133398278219)) (lf 2056439)) (node (node (lf 3154255887) (lf 9150404799263056248856) (lf 3154255887) (lf 3154255887)) (node (lf 11289920815357025861650) (lf 1062939679261450276) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7852630117) (lf 801734196187250730) (lf 7852630117) (lf 7852630117)) (lf 3309863)) (node (node (lf 12282159251) (lf 7600833269868454576168) (lf 12282159251) (lf 12282159251)) (node (lf 35738221912093) (lf 1004418177570586674) (lf 35738221912093) (lf 35738221912093)) (node (lf 16175194287) (lf 97861904138290) (lf 16175194287) (lf 16175194287)) (lf 3277149)) (node (node (lf 1319063) (lf 8855301946572114755638) (lf 1319063) (lf 1319063)) (node (lf 61028331806791) (lf 91268860657676) (lf 61028331806791) (lf 61028331806791)) (lf 16577781943) (lf 774708756574732316))) (node (node (node (lf 1253511) (lf 1135043456478969976) (lf 1253511) (lf 1253511)) (node (lf 96218878664843) (lf 76972189859852) (lf 96218878664843) (lf 96218878664843)) (node (lf 51133398294557) (lf 90166933356580) (lf 51133398294557) (lf 51133398294557)) (lf 8657969217)) (node (node (lf 1224996691971784716) (lf 138548666662936) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11946721428) (lf 1099000915765919782) (lf 11946721428) (lf 11946721428)) (node (lf 135255904018598) (lf 13556596792) (lf 135255904018598) (lf 135255904018598)) (lf 3326259)) (node (node (lf 1319065) (lf 7896071247040891846696) (lf 1319065) (lf 1319065)) (node (lf 96718788228421268288241696) (lf 14965833788) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 17181843694) (lf 1098993765584617532) (lf 17181843694) (lf 17181843694)) (lf 3260781)) (node (node (lf 4362346525) (lf 9150449853951027707962) (lf 4362346525) (lf 4362346525)) (node (lf 102158438002440724053245970) (lf 1062926485121597452) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8255135803) (lf 878307491728326696)))) (node (node (node (node (lf 155655) (lf 927848737299611694) (lf 155655) (lf 155655)) (node (lf 10773096719422698307588) (lf 138551351017536) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 51132995510293) (lf 81368424316948) (lf 51132995510293) (lf 51132995510293)) (lf 114852675792889672658419772)) (node (node (lf 13624254603) (lf 136349106503696) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723149) (lf 81370236370964) (lf 59927477723149) (lf 59927477723149)) (node (lf 1827031) (lf 11140530214) (lf 1827031) (lf 1827031)) (lf 3490065)) (node (node (lf 7748434236364146507923) (lf 7084369465202851627036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 1826876) (lf 35737953558569) (lf 35737953558569)) (node (lf 15772246187) (lf 14764703812) (lf 15772246187) (lf 15772246187)) (lf 3260741)) (node (node (lf 51131384569877) (lf 7084387488397454164012) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736546106338197510) (lf 134155384815684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727597867093) (lf 1098993765584617552) (lf 68727597867093) (lf 68727597867093)) (lf 3391869))) (node (node (node (lf 1597587) (lf 1135014320964337722) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 119861129461846) (lf 100617059377319) (lf 100617059377319)) (node (lf 16577650899) (lf 91270471270436) (lf 16577650899) (lf 16577650899)) (lf 1153060609204256988)) (node (node (lf 95118293049483) (lf 6862963498122637312024) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594852366) (lf 122606552842276) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1990891) (lf 8707773021182350671910) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 10537312389) (lf 116558702215196) (lf 10537312389) (lf 10537312389)) (node (lf 138001260109995) (lf 1564776) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980484325) (lf 16375513168) (lf 16980484325) (lf 16980484325)) (lf 3227987)) (node (node (lf 990878240020267148) (lf 119858310889516) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15906611403) (lf 134155384815696) (lf 15906611403) (lf 15906611403)) (lf 8121147507) (lf 981891930814890000))) (node (node (node (lf 2617368583) (lf 14362632278) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241189) (lf 1004392886252634124) (lf 57727112241189) (lf 57727112241189)) (node (lf 104576584825608357357895706) (lf 134151425392676) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023663)) (node (node (lf 5301985295) (lf 7600923333064909127704) (lf 5301985295) (lf 5301985295)) (node (lf 12550824083) (lf 12819152934) (lf 12550824083) (lf 12550824083)) (node (lf 7852564517) (lf 990885382684377130) (lf 7852564517) (lf 7852564517)) (lf 3309867)) (node (node (lf 14429905047) (lf 9150359772062875484200) (lf 14429905047) (lf 14429905047)) (node (lf 11658900734477227884572) (lf 6375833656) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16040911023) (lf 115454224400440) (lf 16040911023) (lf 16040911023)) (lf 3195235)) (node (node (lf 1269911) (lf 9150512902146787754038) (lf 1269911) (lf 1269911)) (node (lf 131405532717199) (lf 97865930522636) (lf 131405532717199) (lf 131405532717199)) (lf 66528306077753) (lf 981891931620196380))) (node (node (node (lf 11342651525) (lf 9150269686876188377104) (lf 11342651525) (lf 11342651525)) (node (lf 129205167022219) (lf 990868890211549196) (lf 129205167022219) (lf 129205167022219)) (node (lf 12839492372788973043740) (lf 909817290051633188) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17249018097)) (node (node (lf 10805715085) (lf 6862945485923151052828) (lf 10805715085) (lf 10805715085)) (node (lf 134152365310100) (lf 122606955462698) (lf 134152365310100) (lf 134152365310100)) (node (lf 13282196226605860044900) (lf 852024) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3391803)) (node (node (lf 6107389979) (lf 9150449844055423057960) (lf 6107389979) (lf 6107389979)) (node (lf 17181450430) (lf 120952655151164) (lf 17181450430) (lf 17181450430)) (node (lf 7852679219) (lf 1098989367538040900) (lf 7852679219) (lf 7852679219)) (lf 3375473)) (node (node (lf 10805813401) (lf 116560715481146) (lf 10805813401) (lf 10805813401)) (node (lf 133605361361107) (lf 738671709728833556) (lf 133605361361107) (lf 133605361361107)) (lf 16980598971) (lf 981891932425502760)))) (node (node (node (node (lf 1106053) (lf 927848737836482614) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 8043735292514105196622) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832804051) (lf 81369229721620) (lf 14832804051) (lf 14832804051)) (lf 139105067245805)) (node (node (lf 13624369291) (lf 85772107743256) (lf 13624369291) (lf 13624369291)) (node (lf 130303739125925) (lf 1004418175557320724) (lf 130303739125925) (lf 130303739125925)) (node (lf 876647) (lf 115459861659686) (lf 876647) (lf 876647)) (lf 3326229)) (node (node (lf 10182981046451145187346) (lf 7084387479601361141788) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524279136297) (lf 778310) (lf 66524279136297) (lf 66524279136297)) (node (lf 13429788193594314408036) (lf 655430) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211591)) (node (node (lf 85837127663781805736280076) (lf 9150422824656682041388) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175256455500754599946) (lf 120952655151174) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712114419) (lf 3539325))) (node (node (node (lf 2483134469) (lf 1116998271643877440) (lf 2483134469) (lf 2483134469)) (node (lf 127005875314855) (lf 131956025983066) (lf 127005875314855) (lf 127005875314855)) (node (lf 2040023) (lf 765702100633337892) (lf 2040023) (lf 2040023)) (lf 1007711)) (node (node (lf 95118293082253) (lf 9150359763266782461976) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384971407) (lf 90166329393188) (lf 131403384971407) (lf 131403384971407)) (node (lf 1990819) (lf 11408998442) (lf 1990819) (lf 1990819)) (lf 3178789)) (node (node (lf 1237015) (lf 119857237147676) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 15838576735) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1957999) (lf 134154512400466) (lf 1957999) (lf 1957999)) (lf 3424599)) (node (node (lf 778273) (lf 113261375242286) (lf 778273) (lf 778273)) (node (lf 15839494346) (lf 1099000918718709842) (lf 15839494346) (lf 15839494346)) (lf 7986667575) (lf 878294296514854936))) (node (node (node (lf 1171591) (lf 14631329882) (lf 1171591) (lf 1171591)) (node (lf 11342758052) (lf 9396019212) (lf 11342758052) (lf 11342758052)) (node (lf 121510733373595) (lf 90164517371940) (lf 121510733373595) (lf 121510733373595)) (lf 1958079)) (node (node (lf 13892722831) (lf 9298023787849274884120) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 122606687125542) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443547813) (lf 11945934898) (lf 16443547813) (lf 16443547813)) (lf 3359023)) (node (node (lf 10330428900450345598996) (lf 7822239234749645635624) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516143) (lf 122609103093816) (lf 516143) (lf 516143)) (node (lf 62129722695761) (lf 129749620686904) (lf 62129722695761) (lf 62129722695761)) (lf 3178857)) (node (node (lf 1237135) (lf 119858981978166) (lf 1237135) (lf 1237135)) (node (lf 130856783569038) (lf 9395814412) (lf 130856783569038) (lf 130856783569038)) (lf 13872528070710259417144) (lf 1135014318951071772))) (node (node (node (lf 1253521) (lf 6862963493724590800912) (lf 1253521) (lf 1253521)) (node (lf 8633913990596238000266) (lf 1099000914021089292) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832853149) (lf 945846087204864036) (lf 14832853149) (lf 14832853149)) (lf 3162371)) (node (node (lf 3422724115) (lf 9150341751067296202780) (lf 3422724115) (lf 3422724115)) (node (lf 30239992635415) (lf 1004418177033715754) (lf 30239992635415) (lf 30239992635415)) (node (lf 13282196226605860028456) (lf 573500) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3277117)) (node (node (lf 14698127515) (lf 9150539916047970631720) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 6375915588) (lf 565315) (lf 565315)) (node (lf 16846332147) (lf 115455700910148) (lf 16846332147) (lf 16846332147)) (lf 3195253)) (node (node (lf 12953329809) (lf 136351925076026) (lf 12953329809) (lf 12953329809)) (node (lf 8043744303020015894674) (lf 93468420816916) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16846250171) (lf 1116999921246863400)))) (node (node (node (node (lf 1597573) (lf 1135007172595253302) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 131955220676686) (lf 11611185285) (lf 11611185285)) (node (lf 121510330785941) (lf 1098959680724041748) (lf 121510330785941) (lf 121510330785941)) (lf 141304224719069)) (node (node (lf 24740957921293) (lf 6862945483724127797272) (lf 24740957921293) (lf 24740957921293)) (node (lf 129753983303844) (lf 765702102982148132) (lf 129753983303844) (lf 129753983303844)) (node (lf 1892581) (lf 134151559610406) (lf 1892581) (lf 1892581)) (lf 3490073)) (node (node (lf 10268876947) (lf 9150422815860589019164) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023577) (lf 14966931530) (lf 66524816023577) (lf 66524816023577)) (node (lf 13429788193594314358828) (lf 16375513158) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3195211)) (node (node (lf 88521223348365) (lf 8855301941074556616748) (lf 88521223348365) (lf 88521223348365)) (node (lf 14698537163) (lf 134155384815686) (lf 14698537163) (lf 14698537163)) (lf 16980582645) (lf 3441023))) (node (node (node (lf 4630814725) (lf 13825761358) (lf 4630814725) (lf 4630814725)) (node (lf 127005338427527) (lf 138554572243056) (lf 127005338427527) (lf 127005338427527)) (node (lf 1745049) (lf 11006410788) (lf 1745049) (lf 1745049)) (lf 2105591)) (node (node (lf 11610988677) (lf 7600878297068635340824) (lf 11610988677) (lf 11610988677)) (node (lf 1071961176664227982) (lf 1004418176631062564) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7315726437) (lf 120957688315946) (lf 7315726437) (lf 7315726437)) (lf 3309861)) (node (node (lf 5838921751) (lf 9298239962830412316700) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 16376389748) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449731119) (lf 15838576744) (lf 7449731119) (lf 7449731119)) (lf 3440987)) (node (node (lf 778263) (lf 9297996782744185028662) (lf 778263) (lf 778263)) (node (lf 15839494284) (lf 1099008066416705644) (lf 15839494284) (lf 15839494284)) (lf 16712130743) (lf 1116999920173121560))) (node (node (node (lf 11208417415) (lf 16107724912) (lf 11208417415) (lf 11208417415)) (node (lf 58827026571307) (lf 122604942229516) (lf 58827026571307) (lf 58827026571307)) (node (lf 9224371956933029609626) (lf 90166933291044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658067569)) (node (node (lf 13892706439) (lf 9150539907251877609496) (lf 13892706439) (lf 13892706439)) (node (lf 12013838485) (lf 1004418176765280294) (lf 12013838485) (lf 12013838485)) (node (lf 7047274535) (lf 129754318340146) (lf 7047274535) (lf 7047274535)) (lf 3162419)) (node (node (lf 1253527) (lf 9297978760649094119464) (lf 1253527) (lf 1253527)) (node (lf 1564847) (lf 129749620613176) (lf 1564847) (lf 1564847)) (node (lf 140753663541484) (lf 120952453627964) (lf 140753663541484) (lf 140753663541484)) (lf 3342697)) (node (node (lf 8191210140627507527822) (lf 9298276005921082507318) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1513271052884099088) (lf 129751768203276) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 140754200477940) (lf 878301994170105896))) (node (node (node (lf 1138699) (lf 100065222246416) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 1004396185324437524) (lf 24741897609229) (lf 24741897609229)) (node (lf 139103053717661) (lf 990882084955062308) (lf 139103053717661) (lf 139103053717661)) (lf 3318163)) (node (node (lf 10403094675) (lf 7822194192156302082076) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 1099000916034355242) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181262891) (lf 14764703804) (lf 7181262891) (lf 7181262891)) (lf 3440961)) (node (node (lf 14698111115) (lf 9150666016837537234984) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 14965932100) (lf 1663171) (lf 1663171)) (node (lf 16577880243) (lf 134148204068932) (lf 16577880243) (lf 16577880243)) (lf 3375481)) (node (node (lf 319523) (lf 113262583201856) (lf 319523) (lf 319523)) (node (lf 1744981) (lf 9932668948) (lf 1744981) (lf 1744981)) (lf 68727732019293) (lf 837764099630121004))))) (node (node (node (node (node (lf 286725) (lf 13087637548) (lf 286725) (lf 286725)) (node (lf 1400995) (lf 119859653066816) (lf 1400995) (lf 1400995)) (node (lf 46734814781461) (lf 9932963860) (lf 46734814781461) (lf 46734814781461)) (lf 68727329235005)) (node (node (lf 9597722763) (lf 116557896908816) (lf 9597722763) (lf 9597722763)) (node (lf 33538124849165) (lf 81370236289044) (lf 33538124849165) (lf 33538124849165)) (node (lf 778327) (lf 765703200144965670) (lf 778327) (lf 778327)) (lf 3326221)) (node (node (lf 12013756563) (lf 7822203199355556839452) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161174) (lf 1826872) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16040943787) (lf 13556596804) (lf 16040943787) (lf 16040943787)) (lf 3178821)) (node (node (lf 51129505521685) (lf 7822239236948668891180) (lf 51129505521685) (lf 51129505521685)) (node (lf 11953940565910645915652) (lf 129749620613188) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2007157) (lf 1098999263142838342) (lf 2007157) (lf 2007157)) (lf 3187075))) (node (node (node (lf 1335435) (lf 13087752250) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 131955623329876) (lf 56628540203047) (lf 56628540203047)) (node (lf 1098999269653364884) (lf 9002956945263654748180) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1153060609606975708)) (node (node (lf 9887652997286160605188) (lf 9150341748868272947224) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1433647) (lf 1004400584444756004) (lf 1433647) (lf 1433647)) (node (lf 1925351) (lf 1062940778772791334) (lf 1925351) (lf 1925351)) (lf 3490077)) (node (node (lf 117108525703317) (lf 9150449837458353291292) (lf 117108525703317) (lf 117108525703317)) (node (lf 67623924949035) (lf 14966997074) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980517101) (lf 14764703824) (lf 16980517101) (lf 16980517101)) (lf 3211601)) (node (node (lf 8117288054694580748428) (lf 116559775957036) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15772246155) (lf 1062960569982378058) (lf 15772246155) (lf 15772246155)) (lf 16443547861) (lf 878297594512916496))) (node (node (node (lf 11074117765) (lf 14228414548) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 120959097626716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51133398278171) (lf 120957285662756) (lf 51133398278171) (lf 51133398278171)) (lf 2056431)) (node (node (lf 5301739535) (lf 9297978751853001097240) (lf 5301739535) (lf 5301739535)) (node (lf 12550856883) (lf 1062972118612672548) (lf 12550856883) (lf 12550856883)) (node (lf 7315693637) (lf 93462515351594) (lf 7315693637) (lf 7315693637)) (lf 3326247)) (node (node (lf 14429642899) (lf 7822194198753371848744) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311917) (lf 1004423675128807474) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040943823) (lf 4563894328) (lf 16040943823) (lf 16040943823)) (lf 3318163)) (node (node (lf 1319055) (lf 9150449851752004452406) (lf 1319055) (lf 1319055)) (node (lf 44535523106831) (lf 747674507984289804) (lf 44535523106831) (lf 44535523106831)) (lf 16577650871) (lf 819744752848519196))) (node (node (node (lf 1384583) (lf 6715299469142098378768) (lf 1384583) (lf 1384583)) (node (lf 129204361732267) (lf 909804096918732812) (lf 129204361732267) (lf 129204361732267)) (node (lf 68725718605853) (lf 1062939679261229092) (lf 68725718605853) (lf 68725718605853)) (lf 17249050873)) (node (node (lf 10035389081661512728588) (lf 9150666008041444212760) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16376021156) (lf 12819185706) (lf 16376021156) (lf 16376021156)) (node (lf 66528037642343) (lf 655416) (lf 66528037642343) (lf 66528037642343)) (lf 3359031)) (node (node (lf 1269787) (lf 8043645199630836695080) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601568) (lf 122609103093820) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 17181843692) (lf 120952453644356) (lf 17181843692) (lf 17181843692)) (lf 3309933)) (node (node (lf 2214797329) (lf 9298023806540972556346) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020455122562727954) (lf 90169885884436) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16980599027) (lf 927848736896958504)))) (node (node (node (node (lf 286727) (lf 11678277678) (lf 286727) (lf 286727)) (node (lf 10773348923201055662114) (lf 9150666030031676768320) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 64327672045589) (lf 945837291111645204) (lf 64327672045589) (lf 64327672045589)) (lf 114852675792889672658288700)) (node (node (lf 11476787339) (lf 138548129792016) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856059404) (lf 122605479182356) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1827023) (lf 11140562982) (lf 1827023) (lf 1827023)) (lf 3522833)) (node (node (lf 1220629) (lf 7822239228152575868956) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 1564740) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224444023324234301610) (lf 852036) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293509)) (node (node (lf 51131384569869) (lf 7822257251347178405932) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504384708614) (lf 111057050353734) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 112434676557187077582389332) (lf 9003002015344788996178) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 981890282822516800) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 131955757547606) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430134423) (lf 747687702123823140) (lf 14430134423) (lf 14430134423)) (lf 1056887)) (node (node (lf 10537246859) (lf 7084324427007554584600) (lf 10537246859) (lf 10537246859)) (node (lf 11142328850567594819598) (lf 105014366863396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1925315) (lf 1098969576328790054) (lf 1925315) (lf 1925315)) (lf 3440927)) (node (node (lf 14295474325) (lf 9150539909450900865052) (lf 14295474325) (lf 14295474325)) (node (lf 855786745484361882) (lf 852063) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906676909) (lf 120960372670546) (lf 15906676909) (lf 15906676909)) (lf 3277139)) (node (node (lf 990879889489035404) (lf 131952938975276) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14832722061) (lf 1004423677276291154) (lf 14832722061) (lf 14832722061)) (lf 8121147479) (lf 10939924496))) (node (node (node (lf 4764852231) (lf 14362894422) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999399) (lf 1004393985764278284) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510733439179) (lf 801730898994544676) (lf 121510733439179) (lf 121510733439179)) (lf 2023647)) (node (node (lf 9731956875) (lf 105563317338136) (lf 9731956875) (lf 9731956875)) (node (lf 16308986035) (lf 1004400584578973734) (lf 16308986035) (lf 16308986035)) (node (lf 6778560549) (lf 93463857627178) (lf 6778560549) (lf 6778560549)) (lf 3375405)) (node (node (lf 7896026202252887867526) (lf 6715398561528040243240) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 532543) (lf 14965768248) (lf 532543) (lf 532543)) (node (lf 16040714415) (lf 120952453627960) (lf 16040714415) (lf 16040714415)) (lf 3228003)) (node (node (lf 1269903) (lf 116560447045686) (lf 1269903) (lf 1269903)) (node (lf 130856783569098) (lf 9395699724) (lf 130856783569098) (lf 130856783569098)) (lf 13872528070710259515496) (lf 10940022812))) (node (node (node (lf 1253509) (lf 85771570872336) (lf 1253509) (lf 1253509)) (node (lf 6862972516324592599178) (lf 1062954524816015372) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832853205) (lf 7748542328248197529636) (lf 14832853205) (lf 14832853205)) (lf 17249018049)) (node (node (lf 87970662170764) (lf 7084306414808068325404) (lf 87970662170764) (lf 87970662170764)) (node (lf 16375906452) (lf 93464864194602) (lf 16375906452) (lf 16375906452)) (node (lf 13282160193960349040680) (lf 15838576696) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506491)) (node (node (lf 10537361555) (lf 9298023796645367906344) (lf 10537361555) (lf 10537361555)) (node (lf 140750441922720) (lf 122610311200828) (lf 140750441922720) (lf 140750441922720)) (node (lf 8255332403) (lf 115454224498756) (lf 8255332403) (lf 8255332403)) (lf 3482023)) (node (node (lf 10805813393) (lf 9298113878533520130106) (lf 10805813393) (lf 10805813393)) (node (lf 133605361377491) (lf 9002749779680795328532) (lf 133605361377491) (lf 133605361377491)) (lf 16846315739) (lf 13087604776)))) (node (node (node (node (lf 1138821) (lf 981884785264377910) (lf 1138821) (lf 1138821)) (node (lf 11611218085) (lf 116562057658446) (lf 11611218085) (lf 11611218085)) (node (lf 16443416787) (lf 945837291111743508) (lf 16443416787) (lf 16443416787)) (lf 139105067245789)) (node (node (lf 13624500363) (lf 9150287705672744402968) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125901) (lf 1062972117538930708) (lf 130303739125901) (lf 130303739125901)) (node (lf 942183) (lf 120957419880486) (lf 942183) (lf 942183)) (lf 3375385)) (node (node (lf 10182981044251920580612) (lf 7822257242551085383708) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279136281) (lf 1826886) (lf 66524279136281) (lf 66524279136281)) (node (lf 13429734148749317144620) (lf 14764703814) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3227975)) (node (node (lf 86322065875085) (lf 9297996777246626889772) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328513094792527882) (lf 122610311200838) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16980549875) (lf 3359103))) (node (node (node (lf 4630618117) (lf 1116999922857476160) (lf 4630618117) (lf 4630618117)) (node (lf 127004935774343) (lf 136354072559706) (lf 127004935774343) (lf 127004935774343)) (node (lf 1761433) (lf 765702101975515172) (lf 1761433) (lf 1761433)) (lf 974943)) (node (node (lf 10537279629) (lf 9297933715856727310360) (lf 10537279629) (lf 10537279629)) (node (lf 855780147877691534) (lf 122606552924196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1597603) (lf 11409063978) (lf 1597603) (lf 1597603)) (lf 3195173)) (node (node (lf 1677910035) (lf 131951865233436) (lf 1677910035) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 15839518828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7584211023) (lf 14764802140) (lf 7584211023) (lf 7584211023)) (lf 3490135)) (node (node (lf 221207) (lf 116559910174766) (lf 221207) (lf 221207)) (node (lf 14765605004) (lf 1062970465587028060) (lf 14765605004) (lf 14765605004)) (lf 16712130803) (lf 864780748853870616))) (node (node (node (lf 1237127) (lf 1135026963804553306) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 14966423564) (lf 1400875) (lf 1400875)) (node (lf 9224371956933029675210) (lf 90164651589668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1827007)) (node (node (lf 11745222795) (lf 113259898847256) (lf 11745222795) (lf 11745222795)) (node (lf 133602945163411) (lf 122606687141926) (lf 133602945163411) (lf 133602945163411)) (node (lf 134156258156708) (lf 11946033202) (lf 134156258156708) (lf 134156258156708)) (lf 3408175)) (node (node (lf 1261038684137005078) (lf 100066832859176) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1581247) (lf 14965932088) (lf 1581247) (lf 1581247)) (node (lf 70926084186193) (lf 134148204068920) (lf 70926084186193) (lf 70926084186193)) (lf 3211625)) (node (node (lf 1826967) (lf 131953610063926) (lf 1826967) (lf 1826967)) (node (lf 1071978770998050958) (lf 9395896332) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 13872528070710125199416) (lf 774711505823563816))) (node (node (node (lf 1384593) (lf 7822194185559232315408) (lf 1384593) (lf 1384593)) (node (lf 8633913991695749628042) (lf 738671709124853780) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 139103053766813) (lf 8117513238520078680100) (lf 139103053766813) (lf 139103053766813)) (lf 3187075)) (node (node (lf 5570207763) (lf 9297915703657241051164) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258023) (lf 990885382885965866) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925227) (lf 13556596796) (lf 1925227) (lf 1925227)) (lf 3350935)) (node (node (lf 12550627475) (lf 119858042454056) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 14965850180) (lf 581699) (lf 581699)) (node (lf 16443662547) (lf 1098993765584617540) (lf 16443662547) (lf 16443662547)) (lf 3277173)) (node (node (lf 864779649611399312) (lf 138550948364346) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8929188018558074372242) (lf 97866467393556) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16846119099) (lf 1134999476013858856)))) (node (node (node (node (lf 1138823) (lf 864793393975787578) (lf 1138823) (lf 1138823)) (node (lf 15369347237) (lf 136353267253326) (lf 15369347237) (lf 15369347237)) (node (lf 134704470319253) (lf 1098959680724058132) (lf 134704470319253) (lf 134704470319253)) (lf 141304224653533)) (node (node (lf 9887580933094851559428) (lf 7084306412609045069848) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1062944631225090188) (lf 1004396186398179364) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1925349) (lf 91263492096038) (lf 1925349) (lf 1925349)) (lf 3522841)) (node (node (lf 10537312403) (lf 9297996768450533867548) (lf 10537312403) (lf 10537312403)) (node (lf 66524279021593) (lf 1564752) (lf 66524279021593) (lf 66524279021593)) (node (lf 16175177963) (lf 13556645962) (lf 16175177963) (lf 16175177963)) (lf 3244363)) (node (node (lf 121506840682645) (lf 9150449846254446313516) (lf 121506840682645) (lf 121506840682645)) (node (lf 15772278987) (lf 945866978798223434) (lf 15772278987) (lf 15772278987)) (lf 16712114405) (lf 3473791))) (node (node (node (lf 1155205) (lf 13826023502) (lf 1155205) (lf 1155205)) (node (lf 6715398561535624495238) (lf 138555109113976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 2039961) (lf 11006427172) (lf 2039961) (lf 2039961)) (lf 2105583)) (node (node (lf 11611119757) (lf 7822239225953552613400) (lf 11611119757) (lf 11611119757)) (node (lf 8781505959233624260750) (lf 990882084351082532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852597349) (lf 11409358890) (lf 7852597349) (lf 7852597349)) (lf 3326245)) (node (node (lf 10268893331) (lf 9298275991627431346204) (lf 10268893331) (lf 10268893331)) (node (lf 33539064438813) (lf 122607492333618) (lf 33539064438813) (lf 33539064438813)) (node (lf 16175194347) (lf 16375513192) (lf 16175194347) (lf 16175194347)) (lf 3490139)) (node (node (lf 778255) (lf 7600923349557583544374) (lf 778255) (lf 778255)) (node (lf 1695823) (lf 81373255860236) (lf 1695823) (lf 1695823)) (lf 16577880279) (lf 1134996726496591896))) (node (node (node (lf 11342585991) (lf 16644595832) (lf 11342585991) (lf 11342585991)) (node (lf 90068884478223274941366282) (lf 105012756250636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9224371956382669815962) (lf 1098968476816998436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067521)) (node (node (lf 13892968591) (lf 119856968712216) (lf 13892968591) (lf 13892968591)) (node (lf 16443138213) (lf 1004423674323501094) (lf 16443138213) (lf 16443138213)) (node (lf 6912794663) (lf 491576) (lf 6912794663) (lf 6912794663)) (lf 3195187)) (node (node (lf 10805780629) (lf 7084387486198430908456) (lf 10805780629) (lf 10805780629)) (node (lf 1581121) (lf 129757338239032) (lf 1581121) (lf 1581121)) (node (lf 140753663541484) (lf 6979878972) (lf 140753663541484) (lf 140753663541484)) (lf 3178861)) (node (node (lf 1318945) (lf 7822284280641524072506) (lf 1318945) (lf 1318945)) (node (lf 184725470322704) (lf 134149814779916) (lf 184725470322704) (lf 184725470322704)) (lf 2056315) (lf 837761900606865448))) (node (node (node (lf 2885787659) (lf 9150404794865009737744) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 12819005460) (lf 59926403964965) (lf 59926403964965)) (node (lf 16980353181) (lf 9003001990056021557284) (lf 16980353181) (lf 16980353181)) (lf 3326211)) (node (node (lf 12013707411) (lf 94568469331996) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 12819251250) (lf 135801968418983) (lf 135801968418983)) (node (lf 16040960235) (lf 852028) (lf 16040960235) (lf 16040960235)) (lf 3473729)) (node (node (lf 14698373275) (lf 9298275998224501112872) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 115455096930372) (lf 1728707) (lf 1728707)) (node (lf 16846315731) (lf 1099008059235991620) (lf 16846315731) (lf 16846315731)) (lf 3424633)) (node (node (lf 352291) (lf 9150512907644345892928) (lf 352291) (lf 352291)) (node (lf 51132995625029) (lf 111060607123476) (lf 51132995625029) (lf 51132995625029)) (lf 68727732019261) (lf 864785697394393132))))))
set_option maxRecDepth 524288 in
private def p25707 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe521ccc37907310e4e1bc839287cf0dec1f34e3b84a6391a45dc3591175159e245856691a7094c4694e2f840a38ba714c2071c51389e1ac8e269c4302dc7104e2d86fe38ea705c4fd1c1508f606d823c9beb160c6fa4dcd86ea37326e9c4c91ba50e3e1bb838e87db122c1f64dc186ba37026dac3591b690ae61ae82b8857f0d7415f426f840e09ba139c20704e509c6103827088af122c22b43ab86fa0eaa1e8c48f07a10f3e24783ce87ab123c1ea430586b60c12184c35b06110c2e1ad830a87e70dfc1f9433786b20cda198c35906610cbe1ac832e848b08141224241840a0902123c205048d09d6103827487f70dfc1fd43f586fe0fd211fc205047d10c6246843086070d6c181430786b60c1a16dc20905b509de103827687f30dfc1fc436d86ae0db21b5c35706d50d9e2a1836688bf122c22f445b8916116a22cc48b08b11176245845c938f134c4e34e1f86fe38b24adc2071c3d12de25b895a9cdb07c47014dd186b63742735c5450ac939a601f807a8d331e0434c42bb847e091427082ba9ccf0adc06d80d300f51ab635681c09ccb00ec1c34e638232398670383868e6f1d2439b46e98f021ba272fc5450abd39760b981a49cb716441c38e598e1e1de272bc0f5118939560f883709ca71a4c3bc45e7841217b42f382da9ca3036c06b802e870f0dd41c34e4f803a128c1104e4d8956008c1214e4b980a33f40c48bd887ef0dfc1fb4e4986ba034c6e04e478406010c717849d044139160f2833b02d2064a721c4091ae535d620884091ae91aa638286a89c8305b42f283e3089522ee2f68330913f150429f84b891370d6c0a183028eff1e043bf47e58fca22ec44f8311113522ee18e831712a51f9618f8315063622ea3dcc7b90f6a0c743f247b9863e0c6c3dc4e3f92c625941f189669c7b0164020807a9acb30a46bc84071b1d23161ba803b022e381c1c343f78b060fda453c8c5114d240e4ca8927123a0ce448140ad82e202b40d24c1395322ed42038b8c906f304c6b284071ac11fd66898c0b080e34d21fbc10b07ed1ef63fa883706321ef2714c37d0a1a12e24cace29133e0cec4ca49c7808e0a64110495b8956008c122433386b20cca469c04300b201ea462c8c506320c3c4ad48c592da0c4c4e348a7918a229c18688d29c7704041fc4e39803a008c03d4e3789c638ba71ac041026638ce010807a9c6312342204e2f80b20912716c48b091a0fca271c4e309c21962715c26306610b0e10082c29c530cfc1a289e49ac70a345e04d5d86fe04041fb4d5b9ab610342038d629ab7356c6ae4e278bda0cca6adc403031a356a6b6c37f07ed35a66b48d6d078235c21b7c35703e60dba712c0c5055d38860f7847f1c410cd61ac83349c470d642f683349c4305cc0d54e1f8a1a025c13a4e1d83de02d407742bd86ba0af270dc35703e20daa70ccbc917a20a0c5ee4e17898213c270ac2b91c2715342a484b887070dd41c14e1183fe01fc13046c9850a1b22707c65d0c1d1b361bc84fd0d9a382a706c0370711382e0ff808504c10e2626383888d93131c27d837503fe01fc01b82610d920e22387c7470e1d1a4e3a386929c130c7c2c84e078e221a5637b8694847b192c323823d057d381629c8355018a0ab2701c66b06e1380629c85130ab137fe32f83649bfb07d41b84dfb86ea131c1c2472f898a1cba6fccdb30d6937de6f786670cb11b763c386dc9beb042c1fd42f986a60be216bc02f02820b5c1834df3852637c602382208dab1e6436a46a38f1e1a8a6f7c5e90bce12e2110c2030441090e102824286e70d5c337837287af123c06f83d687db17bc1f6845a835f01146d5802e835b06b40e181ae9bc3126c6f0851a9bdb104407a81189bd7130c109438f89be014c1c74de98ec61ae26f3c6030a35379633b87069bc7126c6f0c75f0f0e1d2a6e9c1fb006a374a6efc5551bbb13e428b4ddb89f60a1428b4dd98182065c0ce81dc9baf0e1428d8dd58e161d8e3bd87629b9f18142c946c99b9e1b226e9c28b042937462e3814d060d1c6e38d8dcf8f0e1c1a6e6c4cb007610441c44dcb881203dc08c4dc98d761a463b586909b8f1a743a487829b8b071c0e282bd0c9a0c226e1c505097200a413a4dc18a8a0af26dfc6e70f321df22b3c5eb08b5147604580c08a33147424985188ac3158431f85669b7b13e428d4dbb8b22125c2784db58bea0cc26d5c0fd01f60772363c6dd0f0e1dca360cdb50d8118b61ae82ba87af153c1eb462b8c5618ec31640098012000c6d543d3891e0f4a340c6810d8d36e636287198e8e1c62390c7210d911c4e3c3871a8cef19dc3894db78e2636d63c387549b671e1c3644db18e2a1c72397c6050a3519ee33d872e9b5f00240008dad89b60e323abc4f10cf319e43ab47158cf21c526d5c4f9072d1cb638f877b0e591b361cb867d0d991c863c3875e8d871e2436142b786ba0ada33ec67d0e411b863c386c08d971b843bd86ca9b531374278468b8ede1a2a0a5c147029600ba0a0c149028a00ba09fc141027e00ba1b8c35706e1369e06280e886cf122c1ce83d280d30d3c1b3405f80be01a40174da597920a2c6604da39782312c1428c329b4307140e681aa9b3f190c3208199033e07726cec1c7039e06aa108c1fb0421366e680855519fd366602d805d03b9365e14682831791365614182891865) (q (ReplayFast.packedGroup 6 0x3d8e2f186109df700bc7288efa84cf18b415e8267046212e27b0c1c707a53d7e31e864d0abd3d76048808707713d6e05b81ef03553d660f9836a9eaf05fc2fb845a81a3033c068802e9eab05a42f1832885f716d409e82fa83eb07d41b94f53827616bc2154e8586863a127a8cc4b04a234f27a7c1f506d53d360a0802f05920c1a7a5c2cd066506be0458207035d3d26233846514553d1e18b81390b620bea7a2cbdb051631227a1c14d08613d060b781a4820b042408281dc9e7f04bc0d24f3d86b205cc0ee4f3b82e60cd251dc17507461172446ca3b111a0f6450f4f398a9e037c1ea4f3784fa2a8279ac0bb025a06b2799cc3b17a209f465a4f318c7e189a797c3391da13cae1958f2b00d13cb61958f2b8dda1bea775c08b0da51bfe77583848da7141413946cf8a720ce412c828f0d9e1b4c36a86ff055a06cc737463184b20ce414786cf0da61b5437f82ad0c6201a2794c47f0c513c9e0b98e269e4b1be41b44f23807e030278ac54f1e293c8615b81d506153c7e2f086109e0b3c140c9412182de04840d34f1d87f6109a78dc2570d1d3c6672882bc9e2f0dfc1be84589e2b037c15e4f1382e606a2788c3d712b61a3a787c3a502fa1172786cf0302ad3c2e0e783d29e130dc431e863f1de93c1e35481949e0b1a9c3774e8582d2178c74281949e071a643554f0189820e1277fc0450a393bf602280c09df709943164ef982d6112a77bc1cf08b93bce11682b9056e19347794ef5845a0af4779c1d506111a3e06f868e9de31a1c3884eef8e220e12776c4dd1dd713c4774c6790e113b9e0208dff005d3b966ff807a9dc70e741db4e2b8bd638aa770c49f04e53b7e4ad83b4832304440c84edd80d20654353870081cf031c0734eb99d2e0e1a356c6ad04c60dc40e181c71d7108e611c82d3005d3b6e3388dfc9d6705a47594ed982de05c40174ed782ee0772759c3431d65380e0fa8e029dab05cc7114ed38c7a19143144ed184b232d22dfc5bf0cb10f2e29e83ca8afb15f432c4ecf83e23b3633883709d9714f41564ec989e23b1e33c86b69d8b18fc15e4ec38bea0cd2760c2570a220a8275fc1690676065275ec3490cbe01a275dc66b06dd1ab6131863b0c7e0cd40e786ac9d731ab475bc64706693ad60b48eb38bc60caa758c50504e13abe32f8eaa9d5b19c42b24eab80d21844754c7770df53a9e116830903aa3702391c7230ea53a960ba8e2a8ec319e43b04ea3856e0af42a482749d43149c2b04e9f98863a762678e9b807a3a661c082131d2f1afc3884e958daa1a22749c3650d3b1a740ab4e9182820c22747c5f708bd3a3608881549d17050c1834e4780d2391c07342d98be205dc16c83369d13034c356c2630c591a8e35186ac9d0f14ac2b04e858c221aa635487949d07050c1844e8180b2090a6f2c05309be0e146f2838c8a6b14d42b14e7f9c8e01a273ec17508b939ee0b58467089b17842264e2b873a11723cfc5e30f3e14e412c876d0daa1bac71582ac9cf302dc0774e77873a39d60bf85f708b939ce05c80ee8d3f1a7c3a04e7183ca39be33280689c8f1a343804e4181a618b2148c06905221b4c37f4e3781a638923b8c7030ee11a7634e87009c5706e41954e258a8a18b2347c54f0c590abe29e82ae8ab703a4347855a8cf719ec3864e158bc2112a3cbc7770f2d380638786b08d9333bc6598ce10d922f3a6ffc05500ae07726f6c1c10ea537ae07385590d1f1a3c3b84de78a860f526ecc03f0182375e00f807a9b8b132c72d4dc38a8615726d6c0c701d1369e2028bfc9ac700ec72d48a78a8a0ae2309c7770c251f960228dd885af0d6c16b47bd86ea375a15dc20505751ee61ae8e148f43081471b479f8cba38023cec2071b851e6e2628de68f33121472046cd810a1b323c7c7b90f791e361448d628f130d54712478786ba38aa3c0c7e5114d1dee1a78dfe87130dd41c4476f839237123a4c3771b591d1e0fd8dea8e7f00ec6f6420d83f608321b4c34f06d10ab61aa82ac84c307fc130425f83fe097a1cdc37907351c160f58da687170ddc1c542fb86a60bea115c1fd045508a60fe8228855f0d5415742ab86aa0aaa1cbc379072d084e0fd8212841f07ec107421583f60852162c20105890d961a7836486c70d3c1b14361869e0d821c2c37507090e061ba838087cb0dec1f2438d86ee0e321f4c37b07d11136242844c879712241e546af8e0a1aba381c7050e051bc638286f08d3f1c1434f468f8e0a1a3a0e0c74903811a9e3a486a68e471d2439146f78e921cfa346c7490d191a763a4869c80271bdc00946bf8dee1afa343c6f70d0d1b9637b86e48d0b1d1c34246db8ede1b6a369c76f0da51cc63c087308e6b1e0439a47778f1e1e3239dc78f0e751bb63c786ec8da31e3c368474f8f321d3a33fc7990cfd1ce63cc87388dd71e6437546e78f321b9a3b5c76b0eed1d163b587448deb1dac37a47438ef61d0a394c77b0e511c7e3bd871e8d071dec34147278f121c9a3a5c7870e9519d63c386748e571e1c39546398f3e18e23cbc79b0c711d4e3d086388ea31e7431c474f8f2e18e224dc74f09351d363a6849a8e971d2c24d46b38ea6126a358c7510935070635881c08d5f1acc0e046ab8d5e070233fc6ab0381004e33f80128ceb19d4009432986a20ca2195c3510655112e242844a8857121c215439586f2) (ReplayFast.packedGroup 6 0x2847cf851706a2119c062855314361c8c1e5504f850a00dc811879b175e15ac825479b86ea102c3cd8dd51c1941361718bbaa09713ec0ff84bd06ea0e14383870b0e961d8c2738516a07b2bac5988a97158e412c25f903ca097412c01b8b88a0972cc45758a97158e2e248118bb105c62ef42b584051cb617345af504987c6285a822c7110d0e0282820c5710ad62d0c1708b8c95d71cbc80b904104fa2baa820c0351662130c8208711070a2c4a820cb310d7e4002397c72f006a2cc42618b13070a1c4435f8b0d050e4002397c72f207300dc589472f8e5e2cdc81c858720362a048179041154a09e432481d30c9e0124269822105ba0ccc2c29045208f2c341408aeaa08b194c0ed850504e21e7411882bca083406c5409039162640bc59884bf2081410e1e086f0a0832c745938aa5010210141c387070e221c3436e86870ed60294586856b05ba2c042c980f906860b1281cd039150140f61718bbc8e5f2a043979039954a0b8c59e476989b60b8c5ce472fa03640e481e8b1d0b0e13e482086870ed21cbc5865041810219042888649091602940c1903f8c4a120281bc48b0e221c2c3439036a07b0a34586503b9e8e1c2281cd01b08462a0281bc763014a146c0c190358bf61202108c4c3042140ce5da85cd16b140c62828274a05f1074804502d89b62ada815c4db151d40a626d8b76972f136c5cb5027806e0294777c6871ddd40962828532a003130c01a82149e8f19e42764eb5888a1c1c3958a5f0e830b84553473d8706400438846f180a6137c1c646ab88fe06a22b7c71f1fd5004e2b6869509960dd439f80f50b2616440f0816b0ade0b14161846708960d0c09c873d0e821ba437886af1e8e004c75a40c9891a120c245848f145a286c09e8f5301921cd4355502388324022810c56d0b25407e2118e30a03b131c1c046758cea045a80dc09b076d1e6e142879aa033131c3de50178916123c348c0970a1a0eaa33ac6910e1a0e0a065c01f0181032606480cb0ce94056246848b1ffd404e18383090596404611a84b891cb225446f846711c93b2e0668ecaa01f149c2af500d9d52183a805cf7d0eb54026246848b2005401e2028a6aa00b15dc70f500382020fd2800c69502313ffe1bf8df49ffb14cc28183b69ff717dc0bf83349d57197c2f08eaa8adf15bc2f182c49ff3081410182549fef0e04774cee909dd3fd66f18f9e9fe70a1c10a4ff18312372a763c4bd1b623b1c1084fef82a211027f6c17508bd3fae04084f9072d384627d82851c213fa6322863d1fcf168c3124f438b8e3d0a7f2c26902f60cba7f1c2c30dba1ad27f0c02504ed3f7e75e8fa38cfe1be276ec1e51db9297e07c8a5e9f37133c01e82149f23133c537c03d1f45297e2b883e694a32c245508f9114be00f42678f9b04f209ec1448a511f1a29ba7c8caa11f222c3a008c01105893e4601e84cf1f221af43878fdd899e00f41c24f91842a09e413d8f9115cd3f6e27d851a9fb31c0c3c24f858ae23e127ebc2c50dca1aca4cbc1e906d107f62e887850e060da2041c349132d0136288829c802707f4041804d00253f4624f8f81895a16a2557c44507cd1a063408710932b2e145508f81132a0b745578f97161e29fc5928b091b9e3f443bc4f8185be2ce24cac2df16722c3c4ca8b329ca70a4c7c84995955e26545294b8b8bba173448149959f2e0b745828b090532161c1ac86430ca20d5c53f8b25007610442b580f70bba2cb42e689950b22394c08c4aaf955e132c5874aaf970a2abc59c84c105be2b0a557caaf05be2e2a5c2c20b170a3e045964fd589f6145a7e9c03d1f053f463878dcc9b9f10242b58dce9f9f092c5824fbf8b9a16427c0cf81161d1a7e34f81569f0300f4566824d1f011e6e27d879a8ebb1d7435f820e9b63136c2aa84ee959b3efc5668b0f1ede09246d88b2d09863e027dfcdb1007a2c3a6d8cfbf159936be1e080091b6236ba7e6cdb1072d3f2e3c08b049f7f3efc5504fc98aee35b27e3c35906ba3f16152829b0a0a09da7bfcf7f04213f0e38c86b09f830c5c18e89849f4f0d641ad835d04e23e9c1374fbf84a63dba5c2cb85098613045574b85970a133c5614fbd85de0b9c1ac835b1f7703fc16d4fb99b8e05527dbc30d13a13ed626886210b513ece22783f29caf104472b4faf807a3ebc1094fb19de23e1a7d7c6b71f5b19e47ba40a180fe02827d5c50d012e09da7d4c4fb0e951d1e26182510e8d3b2627e839690d3130c3a3cec90e8d219e433831110d1372607a8dc89f4f129c00f82469f4b133c01e8f9a9f473ae410a4fa189b60e2a7cfc5550a2d3e7604284fd07313e6e7bf82148d0b1af434280a49f3315dc2d44f9786b20d6c7cac10b0b060b6a7c9c20d0d731ae405049c5941e0c5c4e24f9186b20d747bd4f8f933e0c3c4c54f8d86b20d747584e098ada03d47c682c30dc61b7434987731c12045a7c6c313062a3e2e08b8e530b213e2619189bd12c20c344f34f8780fe02927c2c32305891ae634186b89f073dfc1094f818e8e3dfe35e8f7d8e1e0e127bdc08b04dd3de60c581189b93045c6e487469eef00e408b8dc904253dd626d8e169ee708542c8876b0d753dc62bb8e2c9edf0d6c1ae8f6d80b208fa7b5c3510bc61d3a723c66503d6391a7b4c03d07023a5c1084f67840e081415c4f658ce20dba2bec5810af9))) (q (q (ReplayFast.packedGroup 6 0x2b8c27b85550a2a182456943e18dc63de4527401395aa12343718187162e0ddc26086b70026401470f8ae50ad2396c46285cb1fdd004e1c3870d0ed61c4434a87070dba1234245837f1bea2b3c10083e10dc6290c2418415082e2b7c572856d00251b8e246848b01ee03d456e8fff159d1ade01d803d000e2a6a25bc3c115b5061e1fe84b7200a061c01c84c30d6e101c5ac82511f051ade1fe84b7200a061c01c84c30dca075c3278ad51702100c5c18b5104a2084c35b8679150a172c50a830709de2df42bc85550dc52a1635b867909861b942784a1580b21b94246844100f213bc5be82450aaa12a4371cfb5171112de58981870072130c1fe810f162e1234245841118262b941bf8df507ea387c5a580f1004212a42b484b705860bc412282491f5e172c03c8440896f3df43714187830e12dc50a8ab308222b2250ac3fd03ae1234327848b150a2b5450a8b80950b0ff408781d7091a193c245841118262b9450ac37f1bea387c18384a9142912de0c383fd021e194c0eb81d30c9e401455e8add040613540c24187821e101c2048ab315aa2e3426a820307c2194c0eb81d30c9e0616021805904a60b7c1108307021a12dc77d823e819300941d540138e7e396c46282c3030a061c00980c89507172c7184a7d89ee13e424d8ad894bf0c1c15d4a3f8072045a4f5c59d09011b96372901509b62d4c2488497172627ac8158a3f14be29f45ce85cd1cb640a253ec6e5202a136c5c989eb2056297c51f8b53092240a475c8a3f09220b7c8168a7b84a2084a52fc407205128fe01d90288dcb137426d84d903ae193c18389eb20562b5c3728039147d1b9626e84db15ae075c327830709b21b9451fd02d142b094c71746e589b62d4c12886e493d7136c5a9810f0f3640b412886e5007a40a2372c49104261af4387902909220e12359ca81000e028459886b30dca2af452683b107662ae45598ac109820ffc75a83808f7b022c13946e5950202843728a570d660ec41d98b7b17022e0c222874d07622dec5be876987822dda3a6c48b091e286a372ca810d660284598848b091e295c1d886e504a20ecc5958b5316b22d545ab842507820ffc2228a148dcb130c7e946b3883e402224dc48b091e02341d540079662001c3b4879b2056126c12f8a95151613041d98a97075e2a4427c837b09aa0b7c5448a83150a08042b880f91fae1acc19186e514fa0b0c6f982f304a629ea24dc79b15321e6c3de8b31097e40ac3b480070ca619041d783b315222a2c54b855d15260de427c855513d61d3424d8f4693d7123c42083c1151d126e24d86b10ec61c3c28a858d07011ef6246848b0ad615b454a8fff15051e6e3b4800707660b8c3b4800703461924320848b084640fa3b4c0a114ad1a0e0b1901e8b1f07fc25e8fa8800f192432080070c522a04003858f05c61a0c397cbbd177618245b946838d061c8e301860716e11a0e5dc860516dd163e54086411662193c17185dd167a2c1c2e68a3e800f02840038a490532163c3418a991662192432081cb03a6193c0d48a89066a2a141b88b8a8d07028452483b11522163c53e84fd03fe0de4598902b05be2a0c54483230c022a542fe84c11515180620b90048bfb03e42b88fd68b5b11144f5458f8532134c32481d30a0a022c13a833305be022c36985050c9219043138e6b0a65001e26986530c9219040038505052a0b8c31385650a65001e2fe8b3106ea130452b858f0762271c003800505c60b742d68ba515f22e5c5b78bbb168e13f42b683231fad16b62608601204640cc1ff83810e0e1cac2d685cd0ad62abc5aa460184922cf4260840b07021c34384876b0cf236ea2fec1d30c920cd459886410c9e2bcc5c18b6505c60b745c685dd0c4e2d0c5a88607064617344fd458f96623c0452b87070e1a1c241d889c70e561dac33c82e305ba09242c78b9716b62eec2e68e168b1f13042c790230b5a40cc20585cd0ad6164c3038b4e8b5b2ea45da8b4b088a0ffc52f458f8982385c7ba8497173a102c72d40a18e5e028481c848b091e140c1d5807d075a405c5988b131e021c443439047014a2c340c78b2a8aa70a040c780a481430284540425f88364012050d03d15d61cbc0508b31202e2a7c27d8285097a2acc01b83850e161d8c7cf8aba81432cc4397903d014240bc80b825f0b1e16b42a98af48b5b405c2b582e30aa62bf22c7d02f20822e0212fd02f097a405c12f8af320522e040ff828509f60dec7fa8b7c84bf405c2a9825f15da17342d64553806e12f4211838509f60a1403f8037206d097e25e85ad205e2bd41ba84051c1a1c343b5858f0c0a2bc2050cb31097a405c050825f15f22bcc1ba902315ea0ffc706870d0ed617f42b585528bfb405c2d6c2e315f9154e301858e87971d54278425f96262cc4811825f0aa612f482683cb05c62ed42b882dd1695154e3b48b30879700dc1ba84fb050a07fc24d874b1bc21a0c3838f8708d2383212fc4fb03fe12f412f83750f362e5c5d784050ad63804706425f89f60a140ff84bd170240a412f8b8281432cc425e901720460b8c0508af3170240a45c18b8d03fe0a1427d825f86f6180c2b58de08143405c1c880a115fa173457640a1a09e413427d828500fe00dc25e84830916123c3de904b070a18042fe85ad0e0e1c443858db30d0e1d8c708825f1f0e) (ReplayFast.packedGroup 6 0x1a9c5c54a4388fe290a7c3c0430441290e2938a429f0b0c1c182814904852bae1988aeb06653e0e0bd8272824302dc23d80ef152604840d3804101a13dfe0ea80ee9e53191c31f8f289efb044472d4f7989fe14ca7b8c173058e0cca7b4c47b03593d56102820906093d1e28387bc97172e2c0aa4f458c8e18fc31244138b0e104a52ec54b14b93c7e16783329e13196c2c685d09df708b477d4f03808a04ca77dc2cb06093bae31f864d0b2a1772774cfc11f1d3b1e104837f0b0612e275fcf09045a1dba403c805100e12e275ec2cb060d18be1658e8a8baf081c1028b448ba7175c31785d29d730cf42f1858d0c1d3ad607081dc9d4b11cc22e4ea3811e09ca74cc45f039a10c2354c6a90325184e32d834703d2184c1a3831d0ef53a4e1a488fe9cf30f8c6c64e6588ee39f272dcfb90ba138fe2928560827b04f42154e2b8c7e19342ee4e1f83de39e24edc31d061e276a706c22d04a938061638e269beb07341854df382720be26f0c45d08ae05e46b64ddf89b621a26e4cdab029d02ce05981409b8f16c418b85d49b7b3c0c0aa4dbb820e0772309c6130df536c60bf817707f1304e0ab8dc70ba12eee0a68308977300f47bf4baf824a3bf25d2c73b0df52e5e0b58f071e3d2e2e0db8192971310447c84b8388be12025bec96b062225625b7c66316dd2dce18f88d096e322944b5830f12b12dbe0f48e9296b7015c2184b578b6204e46f640cb802a032a340c68115a91c663628719071d2d5618888aa96a718fc326859f0bb92d4627d90188dff137437f40a7804a0302051c0a70006028a5a7ce011b992d1e0b98332968b034c15b4b4183de069257ec03b082215b46e24afb806e2be677483848e9716243a54af392de0d2c4774af189f2406232bc0f50cad2bae04982728bfb191c31f8fe686f70dec2fe46ff89821bfa572cf671df5099e70982668473082411c42d789660b5a571c4bf1f7d080601a82008aa701fc2a94ae189823a6a56fc03707092b762678f6895b700e46e44ad989823eba56bcf451a791e7e1a0879e8f433dbc3d042138072084a300c4030c012b562608e6495a700dc1c34ad1897a36c2567c4c71b792b2e25e8dde94d305245344ac186863d5251dc47514752aee0f28ebc955f11cc7154aad88ea3a9254fc2971dd51e6e087879a9537107c7b84a9981aa379a54bc00f15c12a4e0e181cf01dd2a465488a9310560cec3e94a93867a0d243e44a91903e20e41a187ca94df133c2068a6e951f132c1c34a899d4609ba1d0c3a101b20f4253dc4c1007a29ea541c47115050be62d882f8950b022c043862c95070fac53ec17508b529ce23d847507f129a6119830894c73f3c5664a5f83d20552518c487146129762a384b894b315e42d44a4f811609d2521c63f0c8e188a50ac66f06dd27ae0f28ebe8e830c4418788e28dc7401c53146b79752405c57e46578ada0b0a300c0f7155d12de07b80f51689126e246848b0aee0fea1f0c4210901046608c8b1284030a2c7634185831a24b208cc4c104020f84583818504a204645568a4d014200cc0c4818701ee398a08cc4c1000e061c01d80f7070e1c1c38886dd0d2a12dc16f8b41023229620c2c601001e081432981d703a6193c24d800709aa043c0c2449b87c2080458b86570982061c01d80f7070e1c4434a86bf0426126a32bc0a10d66293452e8a73007a0a247638a68896f03dc2b888c506260b0a24dca4d155a04660c48118840308041f0c601164d080624d8201162e130425b82490cae061c01d80f7070e1c4434a86bf0232084c56383b307c1195e260848d15021acc2128ac71f5e172c2c7c163088112de24d8201162e1304320848d0396122c25b8a810d6610941708ac716be0dc45a4803d04a238fc2b880f904263ebc1888fe2896f08042608187007603dc1c387110d2a046459b83b316560634586449b8402130400384d5030e00ec07b83870e0e1b7416f849b138e37cc5a48b711f0a2bea24dc253001d0f86560818d15590806007820104922c1c128865703b6075c3278aa509aa016416f8df314bd080658b84c10402001c0c3803b070e1c2433c8db11645080658b820109823a6c26083810e1219e46d88aba84032c5c1fe818707fe2a04100848b007a2b0434181a313d508061ff84c106ee1b9424d84b707c21d2c0fd82010e810f861ff84c10ae20b8455383e1168d12de38383848937130427b84f909362ae45d283e19f5e004e2e58682801f2c5c1bb86e5001e02840038a81149e2a6c81181fb09862b7400983e115a209441708acf0ae22b5435b86b304262b8c35a8a7d0e950f86572840515a9004e00780071536130c568825115aa1adc74c400f80262b94007818715aa1adc26083870e221a54371848b118a04640a8818307c238c44f58ade8027003c0c38ad50d6e13041c3870d0ed6004c56e86e30ad623142c881511505003e0078ae3030e2b5435b84c1070e0f8456f801315ba108457287110d2a0ecc5278ff115a5003e0098add030e2c5c56a86b709820e1c38383e115be1084572856b0b1e2b6433b83770dca13e43a5800f096e1d222c7cb1706ee1b9480b83ad1596163c57143e1830e2c5c56a86b709820e1c383872b0e26004c56e86e307c22b6422283e7093212dc1c943e1830e2b5435b84c1070e1c4434a83e10e161d8c1d8849b15b6)) (q (ReplayFast.packedGroup 6 0x342a795c49d094e14ca723c3d91c8d2fbe6768bef187134c66988d0f080e301a376cd0d1a5e101c60246d78a6218aa195c1e3069602745cb42ad838e073c05a8b41205a04b406841b98a0214ca0d9c0bf035906c66cd8cf882370ce412c86650a72046c15681b303723caa08dc6d70daa1bb437c832b036239ba08cc119166104563368564800b046c0028114a11b02fc05b87e4a0f30cf447650758316063c5fd5073812e3eac7a5802ea09723bc4b7834312bd24f619e893c93b7412c4ed50618566369a82cca35147a119c49b505384fa32fa7ecc4c115bd373e2628dce9903133c6404efb834641d275ec66b06d93a5e2e08ebc9ccb170477d4df3862e37ca317c5c10c5d2d1e2f88b469ba717ac7324bbb8b8e2eea51dc5f31475092e64c824b18912fbe1268c8c97873dfc18446a999de33845e78c39098e1aa474b8dd28d530e147ee8037178517f66ea838088ef416403a8e0300ee19345f7907320c2168c5f7847700d601dc8298fd9211a41e41508a931c4e1aa41be85fd1f5541e603b806b17de41842d180b920a53f6623b8fd8a0a7088482950738f021e3c7aa907306112fbe030807500ee2fbc830c6470c7e189423bc53108ed411601b9045070911de03b8da520b211dc03b90590b4a018403a8e030c9a2fbc2208bbb0f02414e6768c39191a41e467044779f3e01dc6d2806b00ea3dfc23b86470c7e418223bc6470c7e1934220843105ce189c177858308ed3696021909c9b47368c8298da504fa2f7283cc24d1b212fbe2ce86470ca618fc5f787a0a0e702cc7bf4fd398863e446844ae1849a2b827c7c95b076d11de716847711a1369e02c907c8e871d0c3854907921e08944834d91899e3f4a615cd91080e30aa5f7cf8f20f92fae5f5907917dd2fae202841117d51fd68398da70fe92f165ed824d1789426e84d8cfea13b134c1104f318c8e3cc2605d09d1816102c5fe509d881e1034689509b98760934647509988ca25da7c7c5a30b2e16947c78440a12f0c6c471508b862225524ecd08b061a0c6c4ec509589c20902849c951067623aa848cf430881230618c830d118125364a1894d06222502847c94311320c744a6508d8c8e18fc16f8624a0a7368c13f8da493c3414c4f047718ee239ba845ca0b062a270a844c96912ae0c444bd506388160e1a3b8c77120c53b260428ec8a10f24044ce48fd933223f419d898e9907102c6e24c11840e080c14e4c0f8996320a606cc0d18221014607508586360c544c2508381ee101c462508185de417417345fd8bae17f2640c4c70982320283fc4c30992133c6bd507d89c2090a83dc24d007a21a26a9c24d10d1354620c88d09a9b353420884071aa535366a884091a9941e62038c7aa0ef10c42205075808a107446850738fea10242088d0aa0e31dac837c56b0b2541b638d839697d331845f4840918d1174e27585d2a0d7168c2cb889e96ab0cec5aa4b7d96fa25f245ec311117941a61598fe2a08300ec2088dc4910b160c4424f9380fe09f47c949e193c2248a81fcc4305162f5a2fec6470c7e18942fe90409983330481f4d95996e09fc61e4cc19b2a330413d8c4aa09b32d41428d009b2f0a046cb8cc09fdf41347f7503f996a340413f8c3a9dd33ba44574c238c8e18fc31449e193c20cfc4cd4b5582d23b724dfc203043200ba4c9c317137d225e7748b551169224644888968ba7198c2e983689203264c48083391235224618e88908e831d0481f831d1181306661184051831419e3328368a0cb2f6c2e68bdea0c719942ac50618c4e417e21182ee9b4f369c601505d81fe04ca82dc03510d1414e8298919067223fa82cc63f0c9a415e2ce85dca0ab0e741e84993868a0cec4c95053868a0cec4c8505191a216120fec6630b9616c43a081fc816702ac05950139eaa404a808cf55029a2eec75e90109f0722ec7c18e26a09f11741fd504d83d2079444a504ba0960cf41a48918a09727dc19d893a8d5302e41dc46118bc605a4308444b8bc205ac233844a8c231aa4308489792220c3c44b504782021612820c5971c2540fe3a089d89fb302e4152493f927e0cf41a4891c927f24fc19d89fa8ba73f642e9503d8a560a7a81cc20704060a6a81bc05304553efe09781ac9ed304bc7b44bb9890e16bc6f6488582160fe243fc6470c9a21ee1638fbf066521b62678bb890cf21b4433831d062e21ea436c88510da0c3c43f503386e20714184502d823e069274cc6470c9a3a62448c89306222242815c21704a93f961638fe4a053165c16582e6a047094c18449db924627841a18a0c91a3040409940d581aa0f42461c8c3062223424e2c9db1389407e5348f4ca00f141c13b4ff588ca281a7f8ca11124a0d0c4f142d794d20b5a7f7c8cf03c2248a14fc20704060a7a7ebc6550c8e194c31f8fd69fcf022404381dc9fc7141c1394fd789c6091a7e7c1ed024a06a4036806302de05c4017820304120b927e0c2c71c4e3efe0e683069f7300940994f7f838a3dfa1b2c31d06c92e2e5c5869690b30dfc7ab88589f5f141c1384365868a044423283649d1b078474647978bc21e5a7d4c0470a393e7e323863f0c4a0ecc3134b47859e2d1a790c207040a08247904f8f829a3d0c2a4854d0c9a0dfc7638e13040a0c2a3bdc1e506921dec7ec8f08971705ac33f436583c20d9437e87010d32) (ReplayFast.packedGroup 6 0x6ee1b381ba83fb07f422041bb879a06ec31f820b0c6e12140da81bd0c66121c51683d501b203744bb43cd8376082c24285db146d0d9e0dd863f0e0501a6754806883fb292c1ea41bb84160d9c0dd857714aa082c0dd81fd090a0e742cc8a24837712ec1b381fd0416173c2f98421108e0f340fe820b097610842e784d11b86289c1ce820b09a211842c38635037606d423a8473077224b4515809b14c20d241b68a008be70dfc1be85f28b9f12ec0fe820b090a108451244bb86ce0fa424281fd09750fa61ce874486cf0d9c2428487145a0e7424284870e8a28b21b3c48703fa288c242846f145907f642685cb03fa0ff41058485090e28b4394836707d224cc27485a909a20e741da44e98aea15dc53e43e9890e28cc1fe848308d2291c1f4854321721e142d443e9890e12145168635037606d45178a330b0e0e7473b89f10686406c530436783fa121c3948a33090a28b442685cb07fa082c2c386370c6a06d43198461140e14447da860b0ad215d42bb87910f161dfc37589d512660e741d9845f0e4a073c4f8836706863a143088ac1145e0fa420385cf173e13a45ba49d58aea121424389d4940f07f424387291466121451683fd0416161c31a81bb036a370c5178461073a11d41dc8933013629841a189f102fe1c941fb8a0694c33c1c7074729890a121c0fe8a2d041611cc2428487145a17ac1fe839d1bc215dc3944a3182fe281e2fb833293ab2ab4516484d83fa28c4426820a91bf1554597484d890e21344278485145a167c2ca83cd94ba1c0a0fec3cd03fa121421a8a3683fb0f3421b83fd0416161c31b8485036a06f431988df140e275418b8e5b022207f43968934940f3d0c4428dd092ef214c42a8587086e237c6098317063e27544bb85c700e23d323c2c4d10ab90f361e68703873a0f3a1e6c4350c9a1c0c0ea843107e2082c2bb837f079a1d1406e80d9039e0ff47da8aaf0e2a00bc01f83b88e0741543814715894a12d42d4470387fa082c2c38637090a06d40de8633086e10d43818a3711be221438a8c128e0710dc21a88df146e379c7a18a3513aa0c5c72d85d102221e1449a870320ce1cb672a8a0687d312142438b7916fe298407c83e90e5a4332533c37d09a22ba20bcc179005d29961d184730a420ed252ac3cf07a21934525c1d50861082e1058b2e8e8b0f3c1e886471ded1ca622b84590c8e3c2a392c17f1d1d1c7e23984568e3b371c6df8df28be73a641e745ef8bde17cc25c4715862e37444ea44bb88662892235c01b005604ca1cdc0171f71082e59d820b162212fc53887250e4e19dc3848fa11bf600dc5328381080a2a345c8420b967612fc1058b870736102c5cc8fa10cee1c543838ba7070a00dc551439b897e2e1c1c087070cee3e845cc420b8976082c5884393808e0302105c3b107662c6c2448b3b097e1c741c087090e4e0f6c2a8870d0e8a1c1c389820b090a29541c9839b09ee432c2998af70bf611aa38ec4bf08162e8c58a87158912121452544bb967612fc24484850e5212ec5368fa10e2e19dc38f8707070a000c01b839514cd12ee5308b79219a1c7438a84ba94db29945ba8b8e8e532cec25f8a6d16221ca41c04a6d875a2c4425f840b14da00dc1c28b950e0d432e2448485149e1ef473a83d714352ede280850308ad2ba628184b895470e448694a55897e295414c829715460e14383871307362ba2551c03d1545295625f8a5516eb00dc866871b07090e6e2448485010a13f41cd4ab58e4e1c7226bc0210265082e1058b1089773e845ba420b967612ec597820b09ae2edc2058ab507012ede5db8a710e4a2e5633b8b159f422e5255ac7070e1219dc3938fa1173229c624490ca89af134c25d84d70e531c1c33b8fa11629135e7ee838108162afa105cb2f0976122410584d7006e0e1438387090cee1c9c7d083db0aaa2e642698ab489af2cbc10584d707661ca2525c7170cee1c7c383839500060e12394cb2f0416135c23087291f42292a394c4bb0912121438b86770e521c7c38383db070a1554001839521a5292e2448a4b07b615545cc4a4b8976122424287250e4e1c4c384838500060e541d78b8e89af122452584d314e215541ed87250cee3e84532420b8416135c86a83b314a9435625d803d070a1c1c38990cd075a2c6a866c489090a4332869cbb714e20ebc5d34efb811a00ba546c40b08222e5454681631df54346043808d07a53e8624484871f41433e1288212a19b02041ca50cb8aaa0f6a080c101005d43262b882c2a18f11fc36b50c5852a1b4a7d7cfaf1f560f4a861c545022936666cc8246a18337e410a50bda17a0ae27b9c4cd1ee53c160b48f051d6542fe2bf857b0cb131862008c6098ef101463b50bd81ae09d285dd0bb07b50f7e1ef90bb8e521c2a85cc5750ae6196285bc5e108c6182a85ac1eb068e01a2859c11f025a3942858c333021a17dc2f883f2855f033415750af8b7216dc25c50ad842e0bba855c66f1ca9156629b83d90ab12fbe1168ef3052a09523a1c6670c4511b62078dcd0e8611b2125cbef049609441278c2ca153140c1d550a79ece00bc728805905790afe10282bea14b118c1f18d8e9cff07ac73f80e49f0313447c08532a1470df425784a30a660ed2850c57707e5427e6848d27081a3002615cc2b1af9302e6058d0d1a761044602502d881a)))) (q (q (ReplayFast.packedGroup 6 0x1bbe356882685e339f474c86ad0f62218c41384611c1e20fc1a1816902720d4c17881e3004612ac24480c7148e19fc0e087950d421bbc5518eb30136095c14d82a1042e14441228f63114e197442e41f383e6050c5cf83069d333a64754c4b3094612bc25588069d33060c014801d01821ec404e886306962f42351cebd106506460f1883f104e1eec4248489018e0d440b48e8f0d460642747c37f027204ec742c81b1cef3d0c4274e7183860dc2073c7b11066386c0734d9790be198442e46a5817e0a92073c8331c1e00a400e8d970136030435687d11cee39c40738ebd10c5039e73181e301ce2a8c41340e783c61a9434580e7107d39f67ac87ba9cef0df41da852b10ba0f6441f4e7186fa0dfc78b8457038618ec1b84e638fa2119c42a4e618fa211a44244e5f825e109a72dc2c705cd3966336855c9c8f098c14d471f86fa0dfc2f5871e9c1f153c1be80df07a5345e69b8c471a1a2b6468b4df3839a07140d443bb817e0eea6f0c543079d37260ba8f169b8f02fc8514dc39c4e17b417086269b7f14441da4dbb858e18d21e6c4cb0799365e1be83b69b2705bc08f81a883e307c40d44d5783da3cf26a6c479084d320630f86190cb1319e2688b9898270cf47b14c0f89fe140432c4c0d9fce3ad25d3c52f0a4612e25d1c2b11dae40c25cfc63d06e12e6670984b90a0a18b21b3c4d10aee0d9a054ced903de077407780a902812e5e227848093f313fc2828e40927b3fc449e891b069227e249ec33b12792e562bb83f8875303641d44b91a0fe320463384bd18c92e3e31e836c971719b40de4b358a0a2cd25c3c4cb1cad2dfe021821700f52de6129822096eb132c2608d5696e700dc5b6c4c109ba2be25b1c9690622255a5aec4d114b12d3614987bc967718f4326856480230c8c0088260966b40c4138808f05790ea61d483d2965f141414b853296373d446c84b15807610347314b1181a60af257bc505052e293a577c5270cd2397a574c56d05852b4e7308004958b365c70c478d8f1a312c1438bdc957f113c4424ab19a822f7c1428cc2955b13541104aab867639c2390c2830a361c847054aa382d20d0c0ca4a9d88ce2e5a546c26f01b23eba543c27d1f492a0e2058ad294ef394c52845bf891a16fa538c0d31c3d1dc61ec877094db15ac07b8f8a94c313347f94a4b996633441918cde91cf2714473410180820402523c35302721aba51bca27142e0f644434a2f839a0cca516c65f02d6119c76e4a23818e391a50fc5c105960c2a50ec33b1ce205a4796466f8cde0db2507c67106d9281e2f88f1e93e342542b249d588fe18aa228c45107e5272e6a68c0c936b22147a1497781f24322499c64d1b4e0c2246fc6450665225e6e481dc813f3bc404f484d876e42a41de4847910a2a6c17346118c223ba23c2c4c70982132c6c9473b8982303a051c0371dde028a399c31b16e51ca64738319141d1c0e1e083e6857f081c15f463786b605146dd86358b7a0c1a319c2c9060518c676c81a4814b00cc0c480a48c230d7c44b45f383d207ac43545cf861a089464644e9a0ea2efc0c68bd089b30e0472c8ae285871374179824f09e21d5437086dd0456003416144bb852a42721f3d06d1fb90f362028ad31cb241ba1c5c56b07cd0ab62318798847b119477c420b838a0dc20dfc73b0e6505565c58154837b227c2b241bb855a38720dac1bb0912121c50c8435090e12240dd8a19037e24ac1e6820b0c6e06d40de8633143e12ec50b838b0b0e15e421b88d7047a3df20bec4731e1d05e60be81788977121c24481bb086628621f5c03f1df50e2e24384891432161c31b81b5037a18cc2198435086e285c2d48a1f11ae044472d831d1d7a27f211ec3171ba2272a0dfc1bb0912121450d8475037e082c0dd8489090a286c1de823d13d206b42fb817505c20cca11ec487091206ec50c883d0416121450d84e9079a20fc51d84b90b8614440ba8635090606ac0e481f113fa08f4510861b0bd6149c2988659143a2694709811b136908f610585870c6a06d4319833d00d301a430641bf841606ec24483cd017e26940df8511076a08f413f82890716256c577438b890e122450c883f107a02bc05d814b090a286c51d84830bee3d5c54183f1142e0e2c5b68b63081a2a1a11ec4870912286441e8485143613a441f8a3b0972170c05780bb029602fc0ba8483047a17dc7ab8a8307e2285c1c583eb08b30b7c19943eb957e2ac42068a7687170d6405d80bf015e42347288ea31e7508f624489a513d2256c11e8a9d05062aaa11ec489134a121450d8175107e0b8c16f8df103520c1c7e781f11396235c4fe830f06722d320dfc487091206ec50c883d0416121450d84e9079a20fc0ba8a3b0972170c05780bb029602fc4d281bf047a0b8c16f8df103520c1c7e781f11396235c4fe830f16ba2d341d883391cea27a211ec489017e269405d80af090a286c51d8175107e20f42438a19158a0ec473e84591cea0fc44f48275005e2a7411e8259136906fe04d820b037612242428a1b09d205d41e6883f107a121c50c81b5037e28ec05780bf017612e44d2838b0762374c73e84591cea0fac1f889e904ea16a401790ab047a27f431889b487172e1c26c848709123f743838b990cee0e2a1e6c20b09a22cd446f81bb04161344244856114390d9e33686690b51) (q (ReplayFast.packedGroup 6 0xf161bf8d8507fe361a1e1c3c510c614d46e485590966128c0e085a910be0df41bf8eef10aa0ed423190a50a22363c42783c314aa20fa1e2c85f08fa12cc25181c10b520f14087837f0fe90f1625984a3038216a41bf84491b0a2ecc23a837d184e068c1dc851102c60f12224c4750ba6156425984a3038216a442f84070c160df41e08b9b183e068c1dc851110aa0f0e1e1844910c606d432d90b70f1616bc3a745d38ba6179423a885f08fa12cc25181c10b520dfc6bb837d1ad2182e42a83e3107e0df41bf8a55109d17962e985590966128c0e085a906fa0dfc6e485351af235a46bb844510760edc5518dc68ba7156425984a3038216a442f837d06fe158c2e985e50c1616343ea885908ca35cc6b383e30782214452a88428c170dfc6bc8d77088a1f3423488588bcb12cc25181c10b52007442f882d104616342318d788ba712cc25181c10b52007442f837d06fe1c943a2882d104216346b44563838200741be837f1dae12022acc4b3094607042d4837d0a6a348a1e2c1b510be07041be837f08822954431865b0b5e215441f83c50f2e42da29ac85f08fb1634431444d84e63b521ddccf119d21014670435186fe34ec69784051a190ab6322862682db0c6c2e9413988ee158a00ec139003a1f4209cc3bb038205b46e4884910aa118c09c416d83822124230847502730eec42f858d055a11f42f184b30946070409c85a906a216bc42a881b090a05b429a844d0ab22174551883f0bca0f241e18d808bcb196c2f183510e9e1e2c75c860a8ab316bc32d8ebf0ea21dfc21b8f09062e1eea29ac5af0cb6178c1a887390dee1e2c3a98eb91d7e20cc507885c855b11f41dd885f005a213c2d78855103604f40df82ac88fb0704424837f1e86121c42f83bb0cb6178c25984a3038204e42d4835106fa163442785af10aa0ab41f186f71b1636143a983c91d7e20fc551885c877704e4431401d8272218c0c181c11cc20074016c1c1109100760c184b30946070409c85a9005a00741bf83bb02661fd21ddc1c10966128c09c85a910be0eec1a1858d06fe20da1ddc5e310be196c1a1858d0c1e1e4c353810f1c8a3d6441941398e3e04e211ec37d0a620eea0c8c1e920cd04e642a813910be16bc29385e5090a19a4190835106fa0ed41dc846108fe026c0c8866313d61a8429a874e83230df429383b508fe0ee40e08029003a20cc0c88edb018106461be85270772026c1da8e9908c22a8c05c8f6503221ec209cc85d10aa365c1a8885f03820dfc24285e50b5e212475f874f0ea618e43b686f70db611f409c881b1e86213c1f1823d0ab104e62428d971d7e217c2d787530e6e1d3c3b686970382212409e884f0ab210dc3dd831702723a322acce990fa220fc1be8b9f076a1ec42888558827b0f8c09e447d8966128c25784ab06fa0dfc70780d510221ec47028259100e14c452a83b5109e11843cc44719842101460a41c18382217a223c477162107060e08433109d0be63d88eb5090a3bbc373867f088e0be40b682c11e4e209a0e0c43d03821eea223c7d11dde1ec40b58eb50cfd070623881c10d5e1a6437e844708fa184c3318996888f111c3518663063a0da2357c1c102761a8c2d2837f063a297c0878d4c8c271bbc0e0447d863a1bba238c1c108fa0dfc2d28e5e888f07840f387a285e30df41bf874f1ed6178477441f1996630e413e8bce838310f45ab87d1038221542388dc883831eec42f8b570fa20bc442e8613090a16bc09788630cb63a3c777837d06fe11ec2138587076e07c405b87b11d6a079c219884f0ba21e0c39b81c1088e3d4a309c31d0c173b3c41941f18bc2121432d8e8f1dde12cc25184af09560df41db83b5016e02fc28887b1100e182c75a81e70c261e54357883302ce07c2178cb570fa2154423d82f08b5f0dfc2d785b11d090bc65ab87d1025e217475f886310be196c77787bb06fe3724213843310aa161c42784870bc216bc3a8877f05e21742243c487090a212a5abc8630f76217c5dc87b116de204406a883f019a14f45ab4b6f9d1e2dba5dcce8f1d6a2d5c75f885d154620fc29e881116df039c1a4831d16dd2d5e32d81e11d1e3bbc1be837f16ae21542378f1708ae059c0e686450bbe10c45dc884e96af196c0f08e8f1dde0dfc24285e102d607045ab8753103616bc73b4eb5818e031475a4efb8e4a20b2178c31d05e11dc629b87709df3197c4314ef7869228b24f5c7d113d6209a778cc3910da338207cc57101f13bbe1a7835501ce2042774c8551daf1c944134ebf8a6e14e475ac83f1c1e204274cc47f0fa139763e8882703da049472e419383ca05ac0c94e7d8bc2197c307478f813a3b7236fc89b0f1e1b2e2de8304858b0bcc16289768d871b8426f42c58dbe1b0c26f40f981f20c8c16286cb1c151c6e1e08adf0e363faa3b2d0710ec91d9e0b9832e8013131c27c85170ebe1d9c389870f00120e12731c4771c8128be16383050606191451744df89be40da5cfc71f005211fc05b884c81ab0df406a4aa386fa3782073c0e71e9e20ca523ce6310c51bbe70188328d130b1c172466188ee3a22073c83301ce386c3e8455b8cc2031c1ec853709d6156a178ce1b1065039e41980e70f621a8c74c8e7d05e205447078689102a3afc71c46898dde05a41a881e30912031c7478a0f0cfe217434483d901d1) (ReplayFast.packedGroup 6 0xa7414d851101362a7221cc0bf207910ae05f90388827119c73e43c98a620a8a05ac0b520710f1610182070a620a721bfc20919a50df61028c8e86cb049417243638b4a39b475d846a86a30824101858705cd008e0bf802285f7191431e8e7106650be61698336837700740dd42f18076132c70442af86660cbc28587bc855717642ed865883831374261824d09e1055626784c11891054e2dc84e481cb197c8068362819b11942348a38805b13a4725402983ca078c44140238412081c2fb8336803b00b4419801d087e1eec0f48e8f004600a434e906680470074011824908762124014801d0b960dfc6768ce119c633a456c8407080a30e45fc82e319e1008e0a987ef019a217401188330f6200743368dfc8047008c255824501ca2a64724881b10220894014801d06fe20fc15786d90d321ba417d884f087216ec21887bb026a07a40ab415381c603960a98e38819b217407281531c72007433680e503820d3c0a9802906fa0dfc54c82ab218610ec72685610aca08f43238135039a07547bf845f138e092c3da87d90fce1f6c3f487ed03d2387406681550f850aae072801d2186393413c8e4f04961fba072c1c102a60aac42e80770f6200742de8ea703d600a455187bb1d6a204441f8e8f02ae1a5c34d86990daa1a2c37e8ecb01ca0a041b042ab90ba3a1c75442778a560a7209ec5b5027900a601487bb02a710fc00e4029805200740fa8833063201dc3f740e7878231c206ac66720ad00a600e82f10052035425780e704ee054471c8249055600742e5837d06fe0be42de902b0446094c0a983d1079e073c31f86470bba117c2ce8fc5053a0ecc05f8a471a2d054e3d88811107e14f40a983d91d0e217217cce39004612ac1238b7f04a9039e0a88e390556039c187881b045a40aa155c0d502a200a425782751c720aac0738ef3061e206a155c01d05560bc6337883285570aac06a8029095e09d425984a309560c3c17882f9100e209c12c881085f300742e58cb9196e30cc56c8cbe85e300740a888d308760bc400e837f0ff6200436582df05ba1fd2178c029095e09d441383391da22042155c151049238e20a9c7051d2a1e2206ac1c1061e206c0e0831901aa054c3f7837f06fa1c9415580770f590aae3d8801d0b7a3f0416386cb045a36ec0ea81cd026a0dfc1be87251e86121c0f4886305560f143e842ab805212bc1978e1d04e5054e00e81c106320bc40a9837f1e8603540e0831906be0c84215884f03d200742de8fc11df20b1c36582231b7604d41bf837d0e4a3d0c24384b3094612bc25588551022218c15783c50daa1f4437c90b5100e085c344812f10920f8c231836482a703540e0831906be0c8417c842b003a0df46dd81d506a2007416386cb044636ec0e6813503d200a4257880d065e095c13982ab042e1b643448699021e054a1e2c34f02d63f7a1b2c01d058e1b2c1118dbb039a00a4257832f04ae09cc15582170db21a241738731021e104a17cc01d1c1e0d9206ac1c106320c3c00e80d51c1e0be4063881506cb1f9c11682c70d950be60e0830f06320be43ee80770f510be60e0830f0632035400e82f1858e1b2c11687ee81ab0bc406a80c306fa031406383511019035617880c306fa03543d382f906a321fc1e940d581aa204417cc0cd107d0bc640580c5019a1ea406a8814847b16f418441c1906600b6337801d805a0bc400e885f038221244138eef1d1e1c7c42a83510f62079c75a82f9106619ac11e8155062e0dc440d81c31c0108f617c80e7003a209c1788029095e1f4474c823d08990be61a887b11d6a00b40f382f10e3e215400e88270bda3a3c42f8eef03822124331831d02aa1f447b8881b05f23c920aac48502a90d46178871f10aa12140168e8f1dde007441381c11092217c25984a3095e12ac06a8e21107e1f440f0811102d60d4418e8dbd019a204433183650cc2201a1a8c6ef05e100b6178871f005a1eec42a835107c60bc475d883310be0dfc03c87ef063633a21a8c4710f750556088815485e3218c224802d10be163432d83c509120d4425984a3038216a400e837d06fe209c77785af0e4a215485b8d810f160bc41e48d8888930df422484611b7d1126224802d10be163432d83c5091200741be837f104e3bbc2d7872510aa178430787910f161dfc1788f090a7a20440738311063a0c6c40d87bb0fde0b1c116889a889300b442f858d0cb60f1424483510966128c0e085a906fa17fc2248eef0b5e206c23e87bb062e3c243be8d891b020f24178447d803a12cc25184af095611f44198349068e1f4440380bf1cb911f61bf837d003a209c392885510be16bc777865b078a1224016835f01ce204429e87530e6e04f4238c437109d11261bf8f43005a217c2c683510966128c0e085a9003a0df4413884f0e4a39e442a442b9c9a1f8416386de836f0f8c21581b71c290f1601683510966128c0e085a906fe0f146b88d8d080e11c441f81c106fa0dfc52a858e878b14d401643c38b1616245a74351838221241a883c30ac50d462e985590966128c0e085a9003a217c1be83c507820d442c6882d10860edc1da8aa307a20f3c59781cf1d6d0d461e184b3094607042d4844906fe0d446c74449803a07041be837f148e398477d43518ba612cc25181c10b520ffc1a843c586fe0f1420584051b05))) (q (q (ReplayFast.packedGroup 6 0x741334383803a3d320d7c01d035d0dfe00e8e128473007411c437d803a3b9a1bdc01d113d0dbe00e87b886cb00746fb4363803a37ba0a0c01d028104fe00e813e829700740a5405f803a017a017c01d005d0d8600e84b886ab2a4c04c43538c0614621a8ccbf049a3212013c02707710cde22d884c864f2b34561824f15510c96323856485f30d2420942f78cbe304a17ac4c70e350b5e01b8382809b12d4026427782ee0be212ec57f08a1096e2f58ea4844f00d4530422589962a0a0fcc4cf0e75079626190ce836b051431941678a8e0ea209ac1b51641039600e82a701863942062c0351f2502d61af8890809b170416b402b8c8a0c2a013c3bd08ea0eaa011c4711975006e0618207009a009c76882250036008c05a8805009a008c257801a8047006c0118e6d0406081c015804d06fe039401380c306aa082410282070f4a20243ff80c50a7207ac3328e6f196a323c58586f9064a0c9c33f82f70e9e04d425587f881cb009c02680c3040e3b42013c04d0412081c01188bb0186080c0fc87ab02ce1ff40728829004e207c0f28cc1089a32d40f585110762097412d877119e60f9c67b40e58412081c01188bb01c907e600d8209040e008c45d8203016e07e41e487fc83f3006c05b844d009b01340fc822705ea0ce413b8ff90fad0bd60138830844f009c11382f503f208241038a4a85eb006c104820305ea0d943db42f584120814189831f10261b2c41a4227809a07e419c8225803610e440241f98412081c01188bb009a039610180e50ffa149c6604127979209ec5e040e58036060c1048207004622ec101852901ca0a8a026c01b004639b40264073824e06ca026c8311ff2013400d8209040e008c45d80730fbe1fcc19c859d218e1f5a026c209040e008c45d8ff900e61fc402687de80e7080c102824a809b006c19c804d09d610ac3eb404d8412081c66d8323197d00ae14e85310045006e00d80230a62304400dc01b1009009e011820904060b9c1b182e48037006c1048207004622ec06182591049006e011802700360134039866b1c060dbc0b380c10f8a008c0158207003632d45e4818f031232f45fa8479026501ce0268209040e008c45d816700e61ffa0b3c3c5004501361048207004622ec02681f902ce207a0fcc2790412081c01188bb004e006c0fc80c106a62f22026c207009a0cfc65a41f99c06008a026c1f90046013419c8e030f9507e613c8027003603043e7833f0899059e13c8209040e008c45d8073890e32d2026c2071969008e061804d0046096410381f91969008e4128209040e0cbc0b9802300e6059c28587ce82cf0824103832f02e6089404d822700e6197c0b381f91dba1f3a113c337106108960fc844d009907e6039804d04f20cdc1048207068e0d2c23e87670f9501ce02683370412081c41c807306720d1441587670fa501ce02680c3040e01cc3fb837d044a20742598ed1105501ce1048207018601341a8825910560cbc0b9825d05ea1ecc015820300360b9417381f90b4201cc09941f98406082417382e51056008c54d84b3103a0cdc41c80c303f2081443283111a86314464f8d491a8e089c267837a86a30cdc41c8209040a081c6438cc5198e0bcc40e84e91136219418e87be85eb013406183371072081c17a8f2f10550bd619b883903d6030c06280e3009a09e41aa8209004e0814103801b00460cbc259817310ae059c40e80c10fa612141a2809d178e2f8417982f51f460d820f2c203187501367fc8805009a40e405f87ce81cb02fc3e4404d866e03940c18a9110c220c4402882515761bec3bb85e30cbe0d44026860c81cb03943fb84b3103a030c19b8839040a173a072c209040e0cbc0b984b3066e030c10280e503ca112425185cf0f95128e06183370412081c197817301ca07942598449044a008c10183490ffe20bc23384a30536081429a83b3192d14d61908203040a081c6188c8919620ebc6568e0b1b661ad47cd8caa89470cdc1a487ff009b081c101804c8893204c1a487c683cb1f8c1a487c081cb0cdc06181e501ca089422487d683cb0824103832f02e60cc42ef84b30046080c40987f9102e1f1c0f28467094511261048207065e05cc01187e30fd61f0432f81e50891128e51684a31d5d03961048207065e05cc3e78205040630bc1038c87064203946538535194a0eb46518ca11c1637e47cd45358046142e233885281cb081410183370642008c10482070662177c1978173190e30bc02687ff0fae200c3e2830d08ce079451680e51d5600d426690c11c2113a610482050d9512ce1048205040e0cc419786451be912be05b844c866f080c10482e705ca0cdc21287148947144404d82a289130824102889a88d7070c76643538f9202743d542778406081c13b4337a15608241018a1505ca0b9c2d0846a81bf335c1918cba8187203c06f883d095e216c29b84890412081410385d71ece0adc3d784a30c9a18fc32380c3039e071c7908337103220941a9837110610d4e1a98209040a081c33281eb19ae32ec649832505ef0c9c17a82f71bd912be1028207114d12ae2d5830a89471ebc40780df07b220f2243c4870f8a0cec3fe448786720d143e4447d8ffe20e41a0881e857f07ac3b840df81be153c15f41bf837e1e62238cbd704fa310a226c203040e3cca224c203040e) (ReplayFast.packedGroup 6 0x1440278117072a188c0f0816b0906291478641cb962600ec0e58f011661072e32787090cf21c1c36e863916262cc437284c109de2a9459880051656072c1298b3d160e2a5c12f82df164e18cc58041cb80862c8c2aa81cb1b4a088426a8bbc8397123c59181db039625c4739850a8c9f1c2433c8b1316621b9470b85cd160d18e66c88b128c6300dc6e2460d95c22c4a2ddc6b9200116d627c83c10ca619042478b310aba1b942aa88410d6213d433e800b072d15be82183c10ade1c5a246c005075e2caa232c00516562af48178a78825712342458b3d025615b42b58464896f1d5c3ba449b8ada0bcc32b86c715c5075e503836083a703d4311412b9626371459e400f8d02137a002c00f000a10940e9400f800a1e6c59881d307fa16ec20c8b07001e2acc55e8ac90ad61362007cb07000a074c20c879b166216ec37283fd04a23a6c5c68b810b9a15ac27880050f362cc42dd81d307fa1d6c3ac870f0ed60e045718b8c800b126c002812b0c1a40545408b071662074c1fe84c115aa075c007449b800a18340959015160e2cc45c68b43097e1734574800e82570014306901505d500160028a81160e2cc43728119049e126c18b812b096e2acc01c8868896f2cc40e983fd09822b5474d87091f5a2ada24dcb07166204641278a810256126c55984c304261ad43618b76893704ac5838b310232093c54081d307fa130456a8e9b0e0e1b8426f8ab68257074c20b8a8105be12dc0e983fd162618e45864005800a2a042da81d309161694095812f11c900162da8119166218c412684c303a60ff41098f770d7a03c4349849b000916d659886310986074c1fe8461160e0944327810f15b6109c74d85b48c9f2a045988631160e094432786410bba130c0e983fd1d362e342e6812b11c5198680a8b3e8c632c4c318803b000e2a92318cb310982074c1fe8387154a1e6c003800f0c622b4c0c181d3091610f42d288e48c632cc426081d308c2109c80a81d716c2395c59f41d78e1219e438386e10dca093c27885cd16962e7417984de801f075c32781d30f36118408c8427202a0c1c21e8b31001e38ec469805904a602e431845d784fe3f6a002c1d307fa28fc00280f70bad18e60c686228c670bcc4bb463188c2076c0e5848b091e213400b80ef00f518a601d8ad28c4700ec39e4613806a3dca307c4cd1d3517be2b5856d0bde2af2306c1d308c2109a305c48d09162d247ff8bb08bdf405455344658bde2c020e9c4650232182c5988b07049e01e40e9460b88ca182c246859d088116261268aa487c70c6c7db41d392e61924305864108c218a423290050c1a2e043058465200a18345b5853107c6118432081cb03a610342c48a948c1b100c1ff860b0a620f8c23086410396074c5b28a8b0b130dc46e189e088cb182c23086490c821234245848f0c461194854802507ea18342c48bb507fe2e322c4c4010b11182e1f1860f0c1628aa307c48b019a183c231893a8c1f122c066893488cb0f8c306860f0c2618cc31884650e99184e5d484010c2518ce1e0863308022e72309cba12012184a319cb9d0c2640245c94631891e24aa307c60f175640245d68613881e2a02307c4011759183623086490c82182c3138a2a8c170f8c496848b08ce289229bc0c70a6e144c6f545ff8072354a2f2c065005d16262058b8087c716240e98461039606ac05f860b07c617945b443e3891a122c4d589ad07c6269a2f2c5e50c1617fc32483470682183422284630c2627b480b8f3a8c1b1904245872c8c17162423081cb03a606a48048baa8b13179423081cb03a606a480481ab017e19042c48b6b0c1a182c4d3860f14551836320848b135a28e41a3872c8c17123c2318a211366182c5d083c11725182e80b83b115ea0a0c5d84589891a122c24785891436412450c45898bca074c2308f5b0bfe072c0d580af091618345128887088a162430983b10e46182a309c1d308c2072c0d580bf134e19045b3860f868e3954500460d8bfe122c231840107fe222c1ec8a350c161da45bd460b88c2194c245848f07620eac72c8fd10e5d17fe246848b146628e41f18a2a8bcb11840e581d30352192432085e50c5117be7ff8b268bcb1924320810f0d66189a2ebc18d16d5174e2c283608b7712fc2618ac88b6b40545a1432794c60c9a17dce0d045a399410c821b036a0dfc25741b78f261bdc3c88735036d082e17d887b060e18ec10545af8a3e14941b0458f8a4214b423e458987b2289a2b1c03f1dc915662cf859506c1045608a8eeb06f500462b684c50c0a13ec2c987731b661b74008454781ee101c1f2453d88ea02bc1d283b68657119c1954539812e1434139402b9ee20b1c0a0802a8a6b03740174529816e2d02285c3d910e5045e000800d022d13d67e1838c89e73d5c1d7872489d3132c6b144918e32137a0dfc4f5092213ca09ec1bf0279007600e8b8a899f007483944b9803a2e62054c01d015112d600e8c66896700745d344af803a3c62080c01d02010fae00e83ea895700742f74179803a05e2251c01d0c6106f600e81bc890f00748534485803a3b6223ec01d215d11c600e90b288a30074748444d803a41aa059c01d0165112600e901288730074808442b803a26fa209c01d203d0f2600e8fce878b007452e4121803a04821d4c01d15c9034600e80d084cf)) (q (ReplayFast.packedGroup 6 0x130425e8d108f1300ec5f3478383ce21ba3bec719060d1dd638c8e8a8ee7024c13a47718b8e104a3b2c6450ec91db61c885328ed30c5c4eb47658a1e1c623acc3b9077a0e8c24047538cd2157a258c52d0a421c62252c4b1094a14ca13bca9f015609da192c63b06491d4609081ca84ef09dc017474d8e3202023a2c5590bb91cfe02d82448d33007c34c473d8b7a035239dc545054e030c1ae866d08fa020239cc30f12b91cde09082448e6b3a5c12247318202048c83b472f881a0f9a396c3e708223592280c5010be20d8234cc0150d3116fe2df85c306c11b964e186e514151c9e217804e8e4b17d41b04723889e1a42390c1051ad91c7e79c86908e372e5c1dc47198b8a17041b04717895605e422e4705966a0ae2377c50506c11ba621183b68dcf2d3424f8df08dcb0c5c46745498a920dfc5a382748dc711dc7bc46df811e038236ec925067e278a36dc1ed03491b662e68d608d8f19b42ac86c388fa177235cc15b02c2013a35bc36b06da071c76244998b9a12620ebc3350bea075a35ac6250c8a0352359c08901811ac64e4831711a91abe4f2834114251a8e26990248d433e547cc82e88d3f045c299469d881a188a0e0c223159a070417f839106c11a6e7a5802e8c4b1674333862483af006c10d81d68d3300842434695839e071c0d446938c8a18ec2ee468b8342066c027468588663c7202ec08b00ba3bf21cbc545150a00fc243835d15ee0e5c0bb8103066618ec2b24683811614344ad84f307551a060e38d92830f2bcc1a2834711ed0176045812b033a01740c3467d829e013a335c59905dd045e23e81168cc3136c32cc4c115f1195e2608afa84df00fc02c826e855f05740b2804e84df1ef404584a7055e09ba169c5591c550abe00d802f048e05dc16982ae8ca71214027464f81fe00ba324ce3f1f0d190630186091a05142625585088c730d6416681dd005d18de81f8d2a88b705e422d41d983920764077463381a2183604c802e88af12ac22b460b8d0a08322f7c9c51186239a2dac9ff061e2732109c4cd04251646055802e874f0e9c01743ed87da0eaa284c5090755146630485188b1313ec390457d895611721a9c4c50c061d941a9437989f20de4262856b1bc637722bdc17b0ac705dc0174145828a04322aecffb1109082e163820a8a8f09ac0bd8eb70c59145602e805b009d13a620e900289c7103456a44b7897e36a224cc4bf15d1123e02b806100aa04aa246cbbb07ed122e0218aac8907104439f8e07151d11960cb804e87cf0f9c2328c270816305a232c3ff080230721f3cc1918510f6e049804e800b001477243c3800a158a155c00505550e5e0028ba2872b00146064391800a303a1c5c0051aad0df60028c80815300140544365800a225a12fc0050c6d07760028fe683b7001485f41cb800a36620e0c0050af906be0028f3c830f00140d74105800a04120b5c00506f904ee0028dfe825700143f24121800a138a08cc0050f41045e0028364814300146d54081800a1962027c00503b9004e0f78120801b001410286150c3614842718360801712fc25b8590800f15ec1834005801a02840068b13000a2cac0058013149240bc3718a750d06172c598800702321b9483d8a4c802712341fe800d16462c4c1ba800516562cc454080070982068c1d980131e0603fc0278ab908ca2b1c55385710b6a2ada027c0051656122c0068a8103460ecc2408b13166219243208d91049a04643124013801a058c540400b94ae2cc40058b130c1a046401e804f000a2cac009812a809f0034540400b9626002c2608b30801712340068b23162600145958a81000e2ae41c087070e1a19dc389876b009e2c5c08c83c11592002c0098590809f2c4c591800d000e0e043838677091a2ae48218ab68017126424b839700160e32006c1cb162600ec0028b2b16623c043858763001a405c1d6848d009e093c58984c116462bb452d805116bd013e006848d000a2cac1d6839116462c4c01d8b311e021c2c3b184c10232013c5de8a750d6e01462aa8dda809f2cc40c3804f162600ec5988f010e1a1dac2e68ae30ad60202027c00d091a001459583ad202e2c4c01d8b311e021c2c3b181cb009e02040288151170e19845ac4081800a2cac00683ad16462c4c01d8b311e021c2433c84c10dca13b427485550ada182a028cb130982001459585cb09d638c420a8a6b15ea376c5d8404f801a0e44589803b16623c04386876b0e221a54383872b098203dc2b58dcb071641bc841854703c239ec09d869e801b2c7458b800d009e01445918b1300762cc478087090e4e1c4434a87070cee1b940e5824920860f0454b8187071a0f7402c81170772038c0a88e6880a32c8c589803b16623c0438486790e0e19dc37281cb0aaa13ac56381c1162e04640c383c1177a0e34274800b09320f9a027c00d0086194c3208b230aba2c4c01d8b311e021c2c3b187090cf2130437281cb04920dd42478b370aaa2b2c27c851509da09e411084d5167a2c5c1e183c110810036589803b16623c0438886870396092458e800d138e369452b827901020294586400d801a2cc40e5858916462c4c01d8b311e021c2439381cb162e04641e08ac90bde410427583da801b2c8c589803b16623c0438886950e0e1c4c33b86e5039609441268b17030e0f041c6800b001a) (ReplayFast.packedGroup 6 0x203e00d802e8243088c09044d989961362204c40914d91e3e0bb90b087070d143c740a38982028a1a8c3431e0909de7aa8382834f02cc71e85611d0e36941a883ad04ee379c0e781c7034e1f2e093802d11fd09de2b08351075a02cc02c87cd0aca19b47568e3d0a4e3a1c6d28803215238fc19281270a1209dc71281cf066e1c0e20b8f9884ef090c25485a907fa105c7ab8a7d04ed14263f18bf919c230e45c48cf087df0fbc22043518f9a159475685611d0e369433681270fc61c0a13ec7c51b222f1413e835087871e043e541a1875a142419b419b8342066c1e1480d86f61392405c57710132d6c2204807995232bc8208bf2900b0b2c172470398722f3c6708ce319ce32cc672807f0e05200e00b8dd68fc71f8c847480189020ee40bc84ce8ceb00ec33a42f5979e339c6708ce319de0bd467247ff987e31046168c430f4230ca1f1cd0d1a2634441a98d0a862b0f8c4e0831514051ff67d583b888ab11541dc446f88de0ef23dac3071eaa05023a0c7b50e811df63be82050605034601780d106a91cbe201872f1aed1ed63da8319063e282a3a0c96912f60c7445144519eaa1142372c7410dc91fee18789ce8ff325d484589628fef041c02747f3859e0cc23e7c7cf11411fb614d87ed1f891fbe18c830d117d1fb619682e48fbb249c18a890c8fb7323c1278cfe8f3b1f6c3ce47d98fb2235239cc73911511f6e8258349067625823cec8f720f223ba396c2cd065d18ce7d58a071c5116fe6b2872d1c860f9a059ce87016509be45889b1063a266a059c07704de02cc4a445bb8b7e0202294c7ef115d0c2e6278c7518da30dc07c8c5a84731fb44cd40b380ea02ca09cc9871332173c4c040b382721fcc13782391efe20140594239847215141248da70c9a1fcc50f830b041238fc1bd441d8842417a1f8c44109020fc47a1427793b609da1f6c3ed06c109de2948c3a8473158411c826f1d5a006c1248da50aca2cec19287f70fe60d6c2a880e300c201ac272823b083a03b407583b1153e02dc05980ab04ee013c01781091e8611041fe89db0fba14a67c88cf2883b1fcc11d806b00c212a4137801b0fee038c7bf8a930356006c12485611b4a2cec1928529076e14e419a841c8a530eb41b382ef0dd20e6c3988132883b276c67f8bd1187632d403f85ba813f2f44679802d013d06ae549806103de06ac294801308ea38b484842398036159419285610fe6092403586331d0238dc4fc87a304722bdc1248e811c6e15843f9832500d627e43d18239206200944ad801b00c20d6c06980a90fee2cec71f84b91b4a0edc20e836788420d9c848441d85960bbc2c2841d026518ce2b0806b00c22cec3f98e3f0c6603b407580ab0fb518ce7bf8a93143e1e9418583610f3a0b2428186328fef430c33685650492369c3fb47f39db61fcc137899a8fe71fcc334824915de27c43fb41398a4e04e23f9c7f304de1fb43f88cde8fe709243f987f7849215846d2824a8fe70184538823e8fe30c6418688aa87f30d0c4c640838676020a003c885000e0fe23f7c8b7067a22b23f6ce9313651fae08f812d005d1fa602c8152825304a408e802e8fcf42144cf830d13151f9626385fd0a2d16ee01a85ba8fc71f8c4cf831911691f8e18d831f115d1f864a18899061e2502324cf6d09c90b4e29f854105a50486566812084df09e403b864904dd1f7e4ef833f124109be2b0852704dd0f7665a8cf9191e33d43d08cf684df0f743ef80ed0ac209e454f826f1c910f761ee80610fbe0c94076803f1db602dc00d879b066a0cc40e6863887bb1f7c2b0855101c632d467c83b119ea0f7467b47df9d422a4c03a87e10ac2049c2828edb00ee09e419287df030e1e6c199824b20c2159433682c70f021e5a11cc33304d608e23f0c55119fe33d426d8c3b17a200d4679865904a21e5a3efca711d46387a3eecc3518b6315c1ee8c588357006c0d581ad008212122fbc1cd0132050204fc037013e0b5a22ec5f708b91f6e1ad8141005e013c083830a8e8b16f41c887448fb325bc18989c88faf130480584ec8fab2fc4648904119391f4e3368b3b003a13442ee47d1914625a418789568f9f258c18789548cfb0284099413b827619f22e1c5c309c9117622e845f082a35b23e6c5451b4d1f2e5e78ced19c2092c5b98c8c8f930b240a247c79966339c6468ce50f42338a3e2cbd3187a09f465b47c391ea23ac18888ee8f83005400f8ee104410f7e1ef8ade8f7f2b7c26d903a8f772f2c1418be28f73127425485a888ab0eac22a83bc8f6f02540bc83aa87bb0f041ee8ab51d911e8627e808507823f34821479b8f361e8448a834112511ed684b88ce8f67337c61c828919dd0a2e5298b3305162a823d8c7b1051a0a0466447b19a960a1466347af92ba25bc188897e8f5b32cc677828319bd1eae5e78cef051a337a3d4cac5209a38623d3cd951a211e96163830a8f47024c13a827302ee151424347a186720d1c48f479b868a0d2c19f89e68d832b9c1418b328bff2f6c1468d3c872f1b0426f428789ba17fa137c39704dd09ee61c827b1965049e7998127050e0a04619479998763a6c67945818b020b9a3c9c2791f1a1e4a3cbccdf179e0a1c61c478d8f1a30ec5e8828b1a011c0e27e87028f2b30e46c88ce0827319a409c479395ce3cdc5294791996e2f4c1428d108f17))))) (q (q (q (ReplayFast.packedGroup 6 0x6f461f8c2d187a1bc46db8f748063200c00e8f2b094a36940098e3d1ede016471782430e8a01ec2de863b006201fc43d903080ff1a3c01181f10ffe142c1288bc1186630f45f3807f02aa0e143888687024e029461d41a1849a343a009c1a11e9e004a1b3c3ad188d0b5616a8cf88343004c1b581c503860db431d863d1c363af4401801d06ce010c26988d30d46114419a81a11c6a1a8483b437787b227a20fdcbcf19e233840fd8cea83430ddc1b3801306da18fc469863d09ca0ff4401801d1d7a1a8c269836b038e070c00d83d50a4612cc2b486ad0dd20684335c7c707de19ac2858d0909b234b2335c7c707de19ac127888d100d1ab61d683ec8cd70fbc3e3824f0b9a32721b3c0131c363af41b38e3505de2d74172436786ee004c14d836d0c7e18f41e188030036206417782e50cd612cc1b38fc50d1219221b3c6ad0d6e0d9c16d481986ee004c1b581c306da18fc31e83c31006006c0208e3d095e3f142728a0709650dde009881b1d7a00741bb8f811b4a206240dcda510060d5c36990310d6e082c27a481983e21ffc40a85cd024e26c240acc4d19862f7c5438d1286ef00740098ebd1e563694401881506ee1adc36943778496006c0f887ff10320ddc2e6897a903310842cc881794ce0eda1bbcc4d06ee344a40ac01d00263af47958da510060164717824304163c448188023111a1ffc09384828fff2f6c62490530dc5008e011866c83e307c427e450b92f2142c4b847f3878a0f523e6c37f05791e965e9803317f90cde7d28542834312cc298852f0b3215d42bb8573088210c40e681c5034a0cdc0d08b828cdb310c7d28d088a8700dc5e04483935e13ac285894485ab2f5c60081890905004e00e80131b4a14c4339852304f2134c02184bb04060b54071806107e21e04176cbcf05da32ca1f8cf7f07e207644998e970efa1c6416382c904ee020406883a50bf10fc65a28e4105763a5c1bf42ed99c219b467641ab863a25f2009c01304f206ac3c084fc8357004c29882d500260a6c282801b0a5e1c645e1805900d63dfc0dd827707e21df404b82ef076e108452c401380261e043cb84fc8027006c16a801309622f0c00d84b11f8214b4814852106c208ec75885428027006c16a81ab049628bc5dd844100260ff43ce8cf302aa0bb20d5c01d1e56006c16a80591d0227e429984a109a20b9c17782fd05fe01040d583f10a851cc661d8d9119e5154e61d8fa519e50fc61f883b7012e154a1f8c42307e204ca2a9c731005d004e0098440896b234c73342d59006006c16a80430976369426988d30a4614243c08ced19c22f3c65987c719be130456f8037075a1c4467586870aa50b56401801b0f9a148c29882790a5e13f43c0871905aa12d417782e5061229640e684170f491f3640184b504961e543c087e3145e40c409344b59ede12d427a44839a12335c696848318011e962cc8421096613942a58647066d1e663ff8fa51a0a341c6488d090e771e8465b424d9922093461e472787ee1fd2371cd0f1f4a31221b3c23b06cd19b6260904485773dbc02c8f6d01a60aea2a1c1270fc613f2284c71908a113f66708fa5187113d61e1801d1c7a3db471782e505de127425384a905b600347238532896b0d6c401801b003a38f4177880505ca134400682c705fe19cc1c883610a6608ec7e2446b863622321f7cd19193234a465f87a11a410f0e00c8e32878313ac48e4367856212d2176d09b0f310b5671e82d4834f125c26e87d48277130481d8386803b02cc40185510ac23a1c292851f1b4a0c9459d813b034e0074169c66d0aca006c16941fb806e320a0dec3771a0a343c6488bd309b6093482d401d8276158400e83251d0e369405988030aa206f41e18ead0a82150c23583ad05da0cda0dec13b16760d9c743813b0ac200741d68b3b064a369429380b305aa049c0d6802d120a23a447d909b067a23e41638330803b04ec59d83250ac23a1c6d2851f0a4a02cc4018551003a069e36990310a8a1cec6e08ead03aa1e941e1401d834e006c2b08525003a15a4743813b1b4a07ea0d3c13b0ac23a1c6d28525003615440d383c30ce206f42b481fb8ffe07ec1bbc27d1f4907ee0fd8d0f1a0a341c6488cb71a12130c1bb84db0782014c27e84f4834f04ec59d81a706cf19c481941a782762cec05981a705ab200c0208450834f04ec74383b70ac23694292801b05aa0dec50f814d088210840d342d5864a0d6c59d80811d0e0edc2b08da506ce069e09385088277158474380b31006069c36982b11bce158416a83ad0166016403d8019064a3dbc59d87cd010219b44018e87034e1b4c15890311d5a38f4854817f1eae0bb411d81ad03ee1c9c09d42eda1520eb428f8525003616bc1f683ee85ab02cc1928f6f16761f34040866d10063a1c2b081a70da640c47568e3d1b4a15441db82d50f020bb2247c1c503490bb661c8ce719c233946718fdd078242ea16ac66d06ce08ec2d782d505d901767d3805c86ab007c247400d8a5a0032028c4bd00a106de23181b6819f033c1aa44b9803612e225ac01b0969128e00d84a28baf02cc37144838076120a264c4c90bad0bc620882f0895f3d9c25744398b8e10e2133c01b04cd0dbe00d836e8be317c43f9481385263ea2373c2930dcd1a8e14a86a28a8f035c2a345af803616ba408c07100ce) (q (ReplayFast.packedGroup 6 0x3904740823d0f52038e14387e0804f002c02885cb037a010c11084a1093e122c71582f5086a10ec40183c300f6234c6b6805700aa08f41ea80310fea009c09940a3801601442e582f5037a010c101843b003a0ef41dc8461074e09e41ef80e300c22a4c13e81bb028a3fbc5b880310d6a0a84240825708a6133c131893d17a233cc67f8cfb1182028c2038a1106a2278a1efc00b00a2172c0de83a7022f087c1dc80430406200c1e1807b11a60154150850d08fa0f7c1968e2b0b2a0b7c1e28116865b0ee428684e507aa115419643df8086080c2438eeb0f990e9e005801d00a2172c17a83b9037a122c1d38e2b07be3dfc1f783f18a72256c5888dbb1c750fbe005801d00a2172c17a87a9074d0f7e028800b0b9606f42458e2b0086200c1e1848707dd0bd66778bcf19c2339c6768ce3098e15543df41bd8d5202945c881bd05ea0f7c5e9803518790f7e01e8542874f2674459831912950cf602b8059047a092c5b842f5867a0e1438887090d7e19e453d84ed09b630fa0a2c21f0542025c286871904ed01ae2e28e8080a3002c00e805101c60bd43c081ab077a0ee40de806b0882374455f8f4280d7080c00583b9077a1e040308f7f152601ac211841507be087c0a282c9005e025c15041458efa05141d343df801611bc1dc87e307be0fbe29c87a887bf3ce434887a885eb33bc5e78ce119ce33b4263855507bd0146005801d0036200c1e180510f0206ac1dc81bd0086234c0a083090606193416384871f560a843d487e2837b02940de855518962c6c688405199de2f3c6708ce719da0bd467186a9006e37ec26d804311a61c1c385807b191a19dc3b1804b071e0e340288429077e32cc348846f088106ae1f788a5035625aa1f7c7330e510d9e1278c8b19222fc41788c9c867b30f468282511bbd0cde3fe82a0865b087c31942ed99de339c2aa8cec853f38a415042878fe2261418988ae84fb0a7c21a825d0376189438d41fb9802103c69641ef9a7a30246258287193506f631b866c822f045c7d541a7900601ec02a8a888343340c5fd841119e5061e005801d0f1a029433681871e9e02a20c3c66d014a2e441df8f391eda061c7d28337187e379461641879a2230f45e98d050342080208bca310d2103be2aa80d198963e9468840cf87721c8c1de40239b46008c3ff80a989062232052cad70dc5027e2a685588063069c3e7401399e22fe42088ce08017004c018866f04f2002c071806100d607645498f7f013e17642ce85db0722029411e801b037615640a9864701520a5422c82ed0fa2276c3ed40a9803609e4125829b0aa61e74134869a814b004c04f859d001607642ec85db072213440358061087600c433782050ab2048427080a5052a08140dd82790aa602a4170839b0f6a3db474489da81530b9419689da814b08141f882ba813f002c7bf8a9303b201ac0308013087600c433785cb0d2638ac052820309a60a540dd8335015208f40a98187095a16dc08b809f05ba414204fc56901c60ba42c182d10fea00bc068807d075a027c13e81fa8153004c3498031014a0a540058a93066a080c0dd8f7f00d601840718435087619bc15d85bd0e7a09dc31a80cf00fa0e6c1fb83ad0fea00b4062809e814b002c0098e2b1526038c21d80310cde09e42e580a90496054c4b98531014a081c0dd84b30aa6281c3ce40a5902a02943cc81bd08160d9a054c00b00d6004c21d8031040a06ec840400b802610d421d80310cde172c00e801b10060f0c00585d909a216546b680a90086234c17182df0f6a07bc0a983c501de142c6848d2919ce34946498cd7058713042b882c281df03bc11dc11903ea093c69841f597e232442038c94823333845fc840719d103be0d380d3946e339a054c0130016176c2ca84d1003600c413c801d0cda02a4282855901a6092c0a983c50a15034e4018fc71c7a13d4090823b0fd9002e0098e2b001607d40a988d31c7a0bba005c0131c56200c00d843b006219bc2e5801d0ad212b425085b70d8603540698043052a234c5bf81190be2142402b805507aa002c71a82e90faa160c3fa833d075a03ba19ec7c707ba09f60d3879c801715a400582dd1b3e07ec126827d0a1634246948d2d0816136213ec1a704fa093c687840b1a7d09f6648840b1939093664b8d371a76126466c41a791b61fbc18989c0801715a417487d5035a160c1d687f50f8e0fbc0d3824f0a16002c69640d38ad2004c71583c3100610ec01882790b96034c12680411c6a121c5a38fc4849b0bac2c187f483eb006c2598030819f0aec067827683e3006c03d87e906c107be2ca84b2830f080c259411980860a5425a40ef805a241c47840d381a62f0462686311879034e7d28bd30c26344a062c91712620cf449040a9853600c2052cbd3187a32dc0d080c480ff128429940319b4a004c2e580310b3a1cf43338ebd0d26046405482070a0a14b436140319b4a004c00e84a51e5600c40ec8f7f00c201ac21d81f5014a092c06985050ab238ac03f873081a708f46d285cb0153092c0f887ff0fc21f1413e8155178230b47768ade814b369471782430c6a27e406982c90ab202a409982ee80ff2c4475180ef03de061c4a44031803a3cac2528da50026200c1e18031049601fc28286d30ab20bbc7158041090d01fe6d285cb003a008c3ff850b077e) (ReplayFast.packedGroup 6 0x2b345878b2d15fe0b0c5824031800a10ec011800b01d603b403080b70b9600fc21a807b0406122c110836709421c843fa80ab00a200bc018813719c22fe46748cf119a215c4820407b801602cc2e5803f01362944125807b0bb617642cf859d0eda07bc055879500a2038c5b88513014501ee005809b14a203ac076803f00360bac09b859080230044011c0050cde008a015c5551811008e01180050876002c01f83c3005602fc099402b816e002c01f807b00ae001411e80231d0e10d421d80550786006c01589c70526087c35a818101de16547e482df0fe6066c069811903ea34c4127879d066236d432381f081df38ac17483d507ee1fd4069c03101a500ae0118e8704f2002c01f807b000a13f4336802b0dc603bc19e4023801600fc03d8055016e001401183550c8619545668b2d160a2c7c1ea8565034d008e005803f00f6015c11e88031e460f0c0d5848b044238ac34984a10d321b9c0118f3b05b506ae005803f00f6015c11e81ab04961f443ca41ab9006002c8558f22816f002c01f805900f602e4002800b007e016403d80eb01da02cc7b78205087610d40d58f6d057638bc79c808b093a129c254802f04ea1c8409b817709e61a0c05b81df076a389c24041df9c4e2cba0d5c00b007e016403d80eb01da081412f859081a326d422040058356001403080d11e9e1e0400d800b01da03ac58280a1007e16420d5c0d10036002c00280eb01da018401f835b01421642068c0d11e9e00120abc14b086104de08187f681a3001400580b9000a018400580b3007e004400d802301a21e046768ce719be04dc67780ab0aaa00bc16689010dba421a09bccdf19c2008c01f89c705de30e42688d910bae13f4125827b1eda022c81882cd090d0346011801b001600fc1648590813f1554677402385d2122c1724011816e002a002c011026e002c01f807b06ae0d540028e871c6a0ff413c805500b2200c00d84250832108c06889c700460b7435b821f0c56027c1b6824d0c7a18ec31f86490b0a0f541b0819b035613dc320838f147a34242aa8d0e81a309e4371866d005603442aa83e31f4a311c6268353188904de008800b007e200c70d80c106da18f403d80590c7e139431d836b0386283c13c8ebd00aa006c1ea8137138e204c10f833502ae0ed40cd81ab03be0ff41f684f7071e34246878c91034e33821c7c4c707021c2c3f287630a36182469385551a6d077e02c805706121a8440441ab9a5634f46778c9b034f093c285419b99f2337c3ed850a82af002c01f807b00aa0f5402c84e500ae0c2400d83af0a1e0d842b481570842202a0abc2e90cd63e543fa4137849603ce285866c8153347464e8cc30f42348a015c3b3026d0046015800b007e01ec02c805701e60d5400282791c6a0ff405482dd10260b8c4e383030f0233446598cf119de004466f40a9801603cc1aa82791d0e108c054813787620e42079c35b1f95001601f8197033a0012025ce9d187100ae025838f005502a627e866d0dc603442aa81aa805704d40e481df001600fc03d805910063c8c0c1819b00561e046738c8d16062fe46768ce319c233ac260803b081a18a41c386230e0e03cc09b867702ae1bc434b83c70cfd00ae401800b1e4600fc03d805500b2015c00d876f06122eec0158933167611040d383d507fa0e9c4e380a919ce34ac67c8cbb05061f8a054c3a30fc602a467643a38e821eb21c7c00b017e07da1a8c5af0a821392025c00b007e01ec02c804b06a21e04005803f00f601646468bf919da338c670803b09820e143838677071e10a42204351977611020c0c0bf0015012e21983fd001600fc03d805500b2015c02581810f02339c6468b0517f233b46718ce1009e2b5426087070e1619dc3b1874920860efc67283b10ac233bc1d3855506a209e41498fd519650d46401803f0726122c11084a106a106061fe800b007e01ec02a805900ae0f0c401801b06b60c0c1848a1f009e0b1c3268b3b07aa1a641d389c705be1b9c1a880c10302087c28483a30ec90d461e1819b06a10e9e125850b1d3e34221c8c27900b20ed414b879886fb16fc1f3840f0e5d0d9e32886430bb90d460ba8f1c865b13441c886150a650bd65fe83ff18050bc661d8add19e50a1e33385dc84fb0e7485041d9889e0fd20dec7a5007600dc5df41bb86fe24ca0c3c6670d8505163338626822f0d6c3a64027890a183200ec47706f9002e013800b003a010c08b836d1e9e0dac150863d0c7e200c1e188d3038e121c1964117804e3d3c00e8043004e234c03d811706da0dac35b863b03861f0419a4117804e0074021880311a6008c00583c3044212842458e1b05b60ef417484231c6902961b38d0f1a7e301c1788cda80472e3c228401d804e386c75e800b003a0a940de86a9014a172c2e681171e9e008a08bc00b037a172c01382a50416061a011c3bd0772256c0118815073a0f82051c7390fb1027e6778ced19e2339c6748ceb0aaa0d4a028c5bd04ed009e028843b0b96002c0de820300860bd40518027022e01840ec81bb077a0ee413e814500621ad415087590902114c4008263050e027c1554287850e342469684051a490a1e4ed8d9a822f002c02885cb037a045c013c00b00a2172c0de848b1c56009c7bf83b907e2014400585cb037a010c17a8221004e122c7158f7f093a))) (q (q (ReplayFast.packedGroup 6 0x2b3402782fd06c9055e21982e9084e042c7ff858302fe0b6c119814b846a1c5a095c5210a5a3cc415684e506c6174a003ce1b000d00d601a860a800f00140038f3504ca05bc220801b044a0ec4057814b045a055c09582e903720ab46e98885086106e6269807f0d46099c340864882af0894057815705d2047c4084157844a2a7c00d816f0882001c79a80af0ee2099411684d3076211740dc82ad02ad06e6795807f03723cec16d80210dca091c3e3422d81360bbc1738197033a047c4ca816a82570d7400d84710255089600381ad045a0b742698d9d04ca08941338f311e4e3e3c31642679e5601fc25c422582de110400381ad05ba3744132818304ce1a0c11286e5074d099e132800709a63ff2112c611044908b600381ad023e3684132816f088208b41568811086214f4423422d9e5601fc12a8067102214f422a8546800f001423f867304ca01fc795847507660eb40b784410036001c26986a31ef21a3c46981cb8dca1f1a003c01b05de0b9c7de811f033e0664116800703960952116c19f023e08b423882db095609ac2a64265800a05bc00d85230a5e110421c8217017e14c41738e1b0ce6099422f8d9d1b4210c422e858304ce16da132d0ad042e06640cf811f025a110405f85310ce60954291852f0872085c1118acd0a2a00bc14d826504d20cac3a8416f88663da405f812f076211ec213801b02de374c7ff82e882df04bc795807f02de070c2bec2ef05d2134c2be8ffe8aff35646c88c5a89eb15fc178818f09e91a661db895b012e14e47ab8f3921510fee1e68d2482eb0ec400c904e82df06a40b7817507f51a5e07d843086ab1df46e881cd06a90dce1b983068d1f37440e08bba8d0f1b646af46338c66317a341c5051f063ac22a3c54705cd19fe43b89a3133226a447e82be8cdb042c3fa466b856a3a8a116c22d177512de2e684b68ca312a42e08f848c9303941bf862c8c6f16dc14d40df81be33e2056c1ed015a3d04241c06f0bc908966758cb3179e33c46708483044918ce2e68c5c8a03140419a4311921e24bc18889208c63050c2a1c7190891099613285428a8f0b6c2a382468c53085c309c2ef00824202306c54b079d02660b8809889af0f5c26b41fb83f6349a284c3d70a11180e06c83c507a517de69686071a4d176e1e783d100b63f5a247c3a9048d07e624781f918d212fc63245d99eb200122ebc3b70d220a6a2dfc0d907a916de28285631fc20b6a2c8cbe71b222ff22c0cc011a4a101c684457f988e2b74686457180e2204413282b68ac709a416688108abb03641f583d080ef01dc2adc07500090dbe5f38f9117f90b661b782d9056d106e20d8f988a9b04b40a584b4829b22544378937029a24aa15bc0e5056d150e117802e8a6b1e742a944019a16344c2008d0c8a2f1bb4201c4032059007600e861f08bd143625a801480c30184698450987a20f3c06e907c89eb2f0456e8bd289e7073c0e381a485730ae41b782b70c9a191c07280ff208d13b6072862c89d7311c4368d0c89af08fc84a805b07a501ce23d8072899f0f644fe44cd90d6235c1ec88e081b3036429a42ad8c7a0ab225ac19f0332013a255c199025a013c04c814a894b31bc2028c72891f07e426684c31af9121e247848718c231a2247cc7f18ee318a197cffb110a0cc4197857f1b6104f6440887d111604f444444639276118c49a4015802a135a243c40b07fe31ea241c0371f6111de6dc84de81f3333c6a28d6b01f235ba237c93710de0f64495445f8c8a193432885ba88bb15747ca44559ba210cc068438f871e145a229cc2b1aea30942028c1a882b24b404e8886881f12ac22f430d861a1f0a18ac3150ff105fe0bf8a31059a1172186c7dd06360c3448842398472103c506834b1245103e1a3834512750f6e27d84f91995029e64884df1a09023e04783da8033006405343f1817602bc09f415b82b60fbe0ee8efc84b326e412c89ee87db27441878a02862f0c5c18e89c080d3197c03443e7868e261a1f1c3e311610c4e1f38319062626ea1f3c8c9061a22e21f1c99b061e26221f0cd031a02180c67e432b8b020caa1efcd9117810a166048bf5050a2efa1e3cd090787364462143a7979e32cc1408cde874733846468b7319d90e4604e80b5816a24344498317124d0e3e6ea838486e707542fb43558882071479f41e383c621aa1a9cd4f1b22314a19ecc511b22351a11ec23d11aa0d0446441db83b60fca195c2e71f760bba161c0e101410aee024909c84f71f9c4a6425f84f6337a126c7190611012e0258ce0847b0d1c19c88ca83e31c6418241ef9a2233cc1468bd283bf13546f841ab8982131c6aa41a797f233846788b8719a1066e3d887bb17c9060609b82da829b079c2ad40ef81423c0a071c9c705dd034e289865d06550316233888a81730f141e740ab86620ccc135856280c31e7449e80ab09d6018205bc92d14020cec4f6406180c227941a18a12800f05347a18433000d01fe256807e8147028c0628a050686277a055c79d127a13ac49f40a3818a0d2419d89ee813f2fac5f4407b947a223c1ec8a2080c324fc49340518c36185408b40318b320d82011c1cd091d004604f8cec801705e422f400580460014008800b01da0dca008c023001602e4005802301d603b400285cb007e004421d80310266417446880a1164a) (ReplayFast.packedGroup 6 0x3ec259857905ca148c2ac80f30262134412a806700e2091c02680b106aa0e6a07dc0f3016a09541118acd026201c4033819f02060b9407d80bf076207dc306828a81f702d4079819f015a04c43dc852302060b9412a8223159a1384254829b01f6047c40882690a7a17e415540fb81e602b4098806700e202d40cf801b09a2040c172825504462b34124827903ee04cc14580fb02460e741d684eb02ea033427a410384aa088c566823509c2019c25485b7053602fc1d8814703ee183408181070729067e07980b5026202b4268866f1c363d641b585a90f7229640e28e9705ca0054123825481e7067c07980ad026202d426882790b521ee452c857505ca1e1c0d980050c5e0494717824b0a6906de6e884408367386c7ac836b0d6e00540e2873481e7067c05a81310a5602b4268858704f214442d487b914b219441728241049603cc2a984fd062a1e043d78b7d024a10dc32e879d061a28c41a4896712da254c4b290b70b6206da079c2791c363d641b5839b0386281c7e283b1029e03ca0ccccf317f6103467e40b5816a10fc10b800480c3018405140b5852a02b426881310b5217c410b87b91f320b8c14c801b02de0014032862f016a276c122818512e604641ee8bfb061a0eb46ad416f842e1762098c0ad0b320ff429584d104f2006c20b842508420bec124821705ca06640d980bd076204c40b7836f05e213ac0c6846e8333085c268829b03fa0edc12a8563012e066217dc43d000905be2c08fd281ff1ee47cc840e815b14c429580ac816b07b4092816e815b03fc003843d015a1a8c19582ee815b03fc00384371eb20bec297801b065601bc17782e9138e0fdc056833d06fa02d219ec2e907ee006c1d6848102623fec3fa8a37014633e2195c0ff0617058c00343019a5e101469d42fb81fe01e400340ff887603fa0ccc2311f8903fe07f90ad05de271c1748199086a0fdc1be81ad016903fe0cc80ff033f10fc00240ff8036085c03c86931c5610d4173807101fe0fdc82e80bf0b7e29f42eb4199887e0014856843f000a10fc21a8e2b06ce18a41d683b3042e067c0cc82550536019c1e782d1096a0d9417e82e685a30ac436f409989e60262161c4c30eba13c2145c39b058604ca013c1ad1b3a047c01340f9861615fc7d280f88383081c0e04089811216d20c7c65d031d09ae12784b684cb006c3e6424d80360bea11cc54b0b8508b63c9828a844b141c335420b8412193a0fec2070ddd075e3e98560838315247f141b9841218e20c7c3d90a6d06163ed8cde82ff2764844417588c624b2091c3a10246176a0b7c1a51e8205c42414157859e02aa098c0b907a20b4406c41238a4609340268235096502d6016892c81130c744c9400781123af40448123000e02d4002821702ae0534237888d00f60d2c66f8d030257173467f40b5824604ac4e380b502de001c0988cf917ae063c693412b816a048c35184d30112001c10b836b1e56070c0e381d704ce33e42fb89f713660cfc09540b58246022400383b3016a0012098c13111e502d635180b5042e0dac79581c303ae05d205ac0b519f105d647f8cf913220d0c4d9416f82460224002815789a6085c0a785030a65053e1b6836b0c7e3d820a6c9af029721e41ec89a4825724ec49b89090f3e2462091c0050112001c1248ebd06da0dac31f81c707aa06e4237807b02460d2c398412381123af417782e706da18f431f836b038a071c1ea81b9000e11bc03d814b00fe3cac44689af06d6071c1b6863f07aa0bbc17380ff04920954095806710220d0c2a3820b0245052e07f85230a5e11240a3c25500ce01c4408848f075202c425486368263053449c412b867a1a1c6c8863282470ddc43a40b597ae0a0465d408981120012048c339122d022604883b10766001c00d8123042e134c1c9821901120e6c05a80910246085c003839307660224220839b1e861b941be8cdf17f2061467540898122048c10b8007072602241d984d3028e0064065821903ee006c219812b0262053c0ee86430c96189c03f817482631064219808907620ecc1ad81dd05d215f40ab830109c904ae04881230766109c16e80910246085c003881307660ec4469812b02dd048e0488007024618a400c8f0305dd048e091841905dd048e21980910766001c213813102463bf404386b30196026c0fb82e7132a0fbc1b282fd04a9048e09180b11021051e7988f78816b110417488851cea3e540a58bba812305fc10c84d3042e02442208007044a0edc28184390a663cc405a8d5109a6234c17485c3038102d6112817f09a6085c1db85030a660ab479880910882001c0fe84d3042e0edc2818533055a10e410c8511086207340a381330d320df4711867f016a0e9a112c17f043202442208007044a10bc2168d5109a6085c81182e9110a07042398f2a844b02441d684411e86295411286e5077628da112c6e519cd070622e85051d8d06e612483c682ff001c0488612816b00b405a414b8b8e1154534814a81230244219817f076e06e420c82dd09a6085c28185330257006c469812a83730ba4213810b1ffe0e94408417f89a6085c2198007075a108c23c82e90ce61a8c0bf867300fe3cac2e4876d0dca2c120bfcf791e56006c0e0816f84720f72048c433000e07dc17782e7083a048c1db825500ce204411180950122)) (q (ReplayFast.packedGroup 6 0x4c418b88da82630fb446e4089811204c446c4189959a0d640e481d106b60d5c5878b2d160a06244ca8a5314a22bfc19384bf05e629fc57381a509722ce458483231376085c4c186c1068a0d1c48589bd0c4206a20d2c18914a612fc5738acd160a265457f82f3165a093c52886550c860d6c1ae83570ab6271c1b18953129e21c42af8323055211c44ac418984220d9c59c82e3159a2c14108836716720b7c0c4809b165a093c0e481d1034a08b410b843086cf08445878037160a2cb42608acd093209ac57f875b1f2e0b743878433070d06261088b05165a2b3413c818916720d9c24c82dd15fd0626108809b160a2b341ac81c903a20d6c1ab82df05c62bfc0d28b0903120bcc486833912150d9e04d8b05165a0d640e481d106ae2ce41b385cd034a103a116c09b0392074425e4211961e00dc04d8b2d159a2c141278aa1045a084435e870f1fb112fe04d8a76897b069447f8189831229fa25cc41109350d8e566835906b6093c1b144b789f60c0225ac6170c3a048215ec52705790cee2638400824711bc51b81b30676048a0c4c18916110f0647683c1123512ce4ad853914621c7a257c5fd1fb512ae5fd828317e90e2e254862f04890c6600d838a82b70c9c0ad42cf840e0b3a0f4c1e906311226244863081cb0a64072417782ee1cb2168c05b05a1119602280c1033a0c9c232449d807e1572055c01b01550146268805088ef11dc378426984d20a82247c2170d1109ce0478272891b006442643bb804a0eec713903088e3199473f446389a20284299445d835a1f2a219ca7f080e2c921f7c69101160eda1d4c57707510d960ea83070e7d0bf609784231dfa02341da843308ba0c9c0ad84250a4a147c77e8087008a032c35983a500360c9c1738a0f03ee0d941f7871905960bf41f0445d887604bc2118efd011a0ed4193815b0833109400343e18a4a20342d743a5864e011420c845d0032056c099843b0832117400c8045064e056c09984231dfa023404380cb0d660b74171801b1bb2094c1da821b0866001c28f8a0f03e20d921bec3e1074a0df222fc1490605090e24e821b048511760cb811f033a006c22bc327015e05aa22ac1b300f60d1c0a6423d847a14a220cc2170831111e67e8cd9064632f2216c1a30c55106600280b100360194094432781362e145508419075e394c4ca8b0f064e0ecc5848b3915fe2b9c5998b1909960c8c302858888332c3c1938419085a2a8459c8b290816183a216cb2901362654193864b0c86189c5828e53159a0d641ad8b3915fe2b9c58482f30646181c4de44198492058c002432785c62c142168419064e04941708431959a0d641ad835715fe2c24179909312a510b60028419959a088c12a440f92062c22202c077014110060c68b1487f7011c1774225879e08941e843f987ee34921c7c4cb0b250e2e2bd8e2286d33fa438c41618082058c6a8415b82c2056a143c5bd050d056e03a815a8603131c1c742d9897a13bc3b08dda859f0dfc80342bd9e8a1d4a15ccd091a56300468f803b15e1099e13380bf218e0b8c1e342678a621a9209ec401027a0c02117c255000907361248004838315541c74141815e05020abc1570e0a1514269838b00360dfc2cb86470c7e189c23f847909fe193478a80e506ba070402482dd057216143b982250d7223420e0c5fb0b2e0ba42c187f5146e342469683fb17ad055e02184d300360d7484e82d902ae18fc323837f071608942cb82cf0c4e389c0558479039a0ba4031850c82af134c16c84af0776134c16c84af02ee389c351802100360c9405540e589a6006c4e3804701ca0da457b8505011617b40ab844707260ecc0e0826682af08bc118815706c1039602389c709a60e2c54280e501660e4c1d9825304cf12bc34082bc81cb134c1c58a85008e14cc13389f90766071c0728d9307250e2e2a28f7886d3398c1d984d300360da41bf85971e610da60238a850c5a13b4340839286330c641b4436583ee0d92158c2b100b904fe103813f04ea09cc072838a87bf123422e43c788fe06b2070c05501c104360e7810c8277125c09d43439e5640941a140e781ce31aa1ddc025059a40c21d4c42f0e410e9630386411a810df669c86051a750dde1fc89a084571374115406b860601ac74541398272251a1b9c2cd0f1d0dbe6738d29049e324a1b1c2f312a10d561fb82ea86a73bac5a983c48687006c280433f9fea248a19ec785067a35f42628d7a867b12f425f8d7e865b3d4467741e78c8a18ec19641e38be60cf40f38882821b075408680d883c307840f1433d8be6233a195c81508221f120aac155187a130c687430d98923a7468742f19a263a7462642b597aa2f6c3308bd2848f0f7c5e942418a060f3a0d9c883099e28220cfc3471d5d051e6868e9d188d04f620583ff1a6904c645e88cc81f734a4621825119cd03e639382ea81e7139c3a540a18a62028205ac121048d02b62de8372814303cc03c813d016a02b400d80f301f6040c259857905ca15d42b985770a4615645f7835d049204c429584d104f219cc040854f01420a6c1d980bf0762115c07c86e508de28dc066835281430d7415982b50ae2028408f81f6827b02d4056801b01e603ec08184b30ae615dc291855902620dac0e29076824704f41bb89f2820708c412a40fb81e601e405a80ad0036) (ReplayFast.packedGroup 6 0x2ec31640278036007c0a4862109a206b46d083c9009a0b8400682671cda060c2ce812d00061df418185030466009a001c2490bf618445258cb319be30e4001834c82b3095402c80b4809b007c0a48621009a06b2006c01f0292188400681ad024e01361708149003e134430a861b04ce006c7938683009a020405dc59706fd013628284d10c9a15cc0ac81fc801b06bc00f8149003612c405780bb08a2013400641af803e05c40818e6d0b3a1b9412f41a39be61a540314103803e05242688a9f15ee3c9c2bc810303f9052600f85a5029104d609a874e829311fc00d8ed3034606bc534814904ce11fc7698fc11e523bd47bd801f0b46006c6f984490bd2143c04680bb0825074e604840d1a7106be00f859d035e39b413381710c2209a40d1847f1da6168c2cb818304e60b8c16f8695015e09ec0e980f117f2338434e8cea83a70b7c171801b030610ac11b836114762fe46708ceb19a22e5420181d284f72a245258bf919c233ac206898e84e7006c139819d032e047c22b42739be60b947ca907684d306bc00f82490bda02f477841af834611fc769801f0b3a3ca40b882671cda06bc16f8cc10f661b9477a8fc11ef506be23f8ed31e5205c4133801f1cda3c9c0d786e51dea0c1c7bd8df305c633020d7cedf0f59068e23f83bc807b165c2d183c4807300e43c48c3c807300f401c8bfc82e311fc1e4401f88fe18ac03b8171003e0f2415680d5000d05c63348a43201d007e00f801b034604940f686db05de3d040b880430bc9068e15e807700362754112800681c704941e3401f803e01dc07183a50346047c216812505ce179c0a286270cd2001a071c2ef138e275200fc01b003e073c0e380bb0d56021c0d187eb055a016c228401f803e01141fd401f8036007c2428141035e013c315819d01c5052605787ea803f01dc00f8149035e18ac4e382ef017e1192132c51705ea1bb2130c7f5085e0fd20abc1571b4908ee20f88d0846306a47bc81751f0108b62658a8f1b8a1c2424b8756844b163c06a40a5855a0352036c2170539018e00d806d00c60292110c54f136d02461af88fd068a0242106c7fb11b5081e34882a083cf165c00641898c220e444334159846205620c0c189030107760c483a883b7062433e40ef831203ba0e4c189051506e60c4850c803b062400e41b58312076a0d7c1890d1504de0c48136835706243b641a98312079a0d3c1890b75066e0c48736830b062434f417583120aaa0b9c18903b904160c4810482d706240b5408183120202027c189009d04fe6d1814c817b05cc22c406180c2019404582070251018621f8060801712041d7800a80c301e409f81750f720a4c04580bd05ca3d6403080731c5e016417f827680c3022c1498297040e1584032802f059a042c030873082eb02fc09fc07501162ebc09f40cd82ea3d240668a24827f01d40458f23087e3f44527808b017604fc5a382cd0b521354172415f821e0ba20acd0bd04c900360c4800c82731e6c09c415784a6055a09cc8ff0107020c1bb412398920a2469e411d8b2e168c1b0410781420a72052c18903da194a047c217039101ce1258249000a10fc1248005008601cc032808f1e2a01d405284d5155a0b7c2ec8185014210f421b836f0ac206cc4468a37063608ec67081ab19a22fe47cc90a101ea10042398cea814b010c124800500e6019404780a51e2a01d408388a7034e10f451b836e820f010c124800500e6019404780a51e2a01d400d84bb020e00bc085843d04760dbc2b08a36820f0624002809301ae0aba047c189003605640af811d0252023c15b40738492001421f818900e6041c091824905ba00140b280430442127c0ae81a9034e3d6484e807502720c84163820d03ba06e41c98055035d04e60c48073020e048c12482dd000a05940218221093e05740d481a70942427400d81391d0606d41b4819b03ba17920cdc249000a3d640c287a90335069e1fe83df0fe9066e1de89a708f6276a09cc189049200140b28f59067a01d47ca82db03021fd401280e1087a0c5409c81a7033508363d4827b0d91048e124800500e6058c0524107831201cc0218249000a01d400d8123074a0294032820d02ca05740ee8395020e00ba106c005138e0cf403a83a51eb2069e00280650036054424e843d087e03c408587f5036a0c5467088c517f1048e1248005024601d405083368247010c0398249000a058c052807500360b3403280a104d200ba039c0430492001426a8aad1eb2069c1068123030a0924002843f0b5201cc4ed420f94960f02091c249000a01d40218aad041e0b8c26a8f5905be226c0d385a5014208340c2836f086e048c7d582a106de0924002807500360ebc6118ed309ca0d84532839f214208ec51b4123803602e41da847f08c211cc091420d841a069c26a801b0c8a191c2fa84e506c1083612480050036010c1128458834f092400282df030a010c5568f5905c6083c00d85750aee16542cc8597034e0834503822580ca15ea106c0051eb20184032820c834f1b9c19880bf00c10296124800502a202940d34211886e0fda107c0430492001403a856101424272106c1ed0945000e37986f51b661aec107820d0926000c13041d19e7214e411241c9803616f45178e5b10f608d42cf85950e4906a60c48272834b138c33d86008263)))) (q (q (q (ReplayFast.packedGroup 6 0x12b42bc877482830e2c2d4413fa0ca2f3a076c345013a0a3a00fc01f20f9036e1a3829080bf03b4104805e81b30c4c06d895e80af015c09f40818cce163c040404f876e0ee400b8480805f0364017804f07a502567ae804f812a013a094c5bd08a1048e0a6850900e6252208bd09507a904360918cfe81bf02e41e885770af20432048c4db0aaa1962007cce701be30046848d290252335c0078d2d0b9a2bf2007c0df180204a466b80f51a12045c0218d2909aa003c0028aad02a202441fe8407213e34942bb827900ea10fc21b80a10e063ecc2fd82b88123342469484c11189003e684803b0492024400741299a12045c09482df1a5904a668480df180234a4260803b19ce10442e6800f049200140a88409087a10dc1fc40df9a12037c69682e3022d037e0b18d29025201446498ce70932037a094c1171a1101562118054822f03ec1e140df85ba335a007cd0901be30042608e9d1886339c08b8d2d05be335c07a88c502a20014028800f1925045e2e6822c81bf342426083871d3a1c34621876b05ba0b8c66b8d2d0ada2b8c67340dd896a1ee2007cd2919ae003c24c8d2c801f088c12a809119ae0bcc1248d09001e3452048c4d50122094c6498ce719ae0bcc12483fd1a12101c692857701ba172c20d847307e610a42488d1481bb342469484c119ae0bcc26e83cb0dc2137c68a4091821e427c6738d2904a6324c66b80dd1a4e0bcc087821719f2063406f80030b4a3af447f890f145e024206fccf9042e094c6498ce719ae0bcc09480df145e0c0c08b8df30271037e67380df13ba244c1e48e1b118e0c7435840df99f2085c26a8d2719ce1824695814101be23fc1a38341121a242c1b58a0f03860d0a06fcd2719f21824695821707923efc0118e1b01ca2a7c0d486110662037c1a389ba8283243c7c083c9004504a636585a10cde27041f389d281bb043c69681fb0935014603b88d2805b3af42cb83a103a2000c30d86150c4214b4290801b078a0d843f980b9026e01440d380dd07620e742dc85a5036a0504094802d04ca0c42094c01b02521b920a0cceb074e338467483ff134d04de30a8140822f0db41b5863d038a0c1a00ec66d05d1005e03b86210a4214b42938017003a0a1c2448006803b14b429086190036187c00b81170962149c03b8621003a3a0c7158006803b14b429086190036187c00b85310c4204841b0902905760b2c1744017803a0ecc23c84730c4217ec00b8bd71a5a34241e68d25110a0b5421b84e8802f007475d83ad0a4e01dc00b8137030e01e45b1418784920c6c03984d7036504de00e83ad0a4e14b42908077003618840c38137111a092426b8072826f061c03c897a803b149c296852100ee006c3108187000d005e29886210c3e148400d852d0d86149c00e80071d7611fc1d983ad19c2339466f8ce719e22f3c5ba8adf0e0e1c4438986bf044e30e409b83bf07ae3b246598079002d04de237814d068a06ca00ec6210c3e148400d852d0d8611e403a801d088103ae014892280bf017c0758136814b166c052419780862de20bdccdf031a33aa0b8cc3919c2046474e416b8cc6197c520409181221f7a0a4c8d107ee0ba20a0c61b010104be09c817b140e0d841368ec280473a1c011412b82162042011cecf05a6008c137403f8822343a011c03f0046340c01f812b025d00fe011812f000a02640b5824d02e205040a4828120ca086400d803e830335042e68d3c82833ac47bd90650bfe0a342e68d40825f05ac1698ecf000604bc11e81410d5d04be0028099004604bc0b8c255046a0b9c16585af0ac104be0978005004609242a88d0319fe2fec0df875b0e1e3734679412f85a6026409782dd036d05ae04c83251ee1052665f85cd1985008e011809985a63b3c372402385a6008c09782e1036d00fe0578b3b0825008e002802304aa006c17282ff013200fc05784128133008c0028255100a08d400d809914ce158204cc00500460b94163824d05a6000c04c82711ed23f4204cc02305ca0b2400280991021008e0118f5f0b8a17042d74141868e0ce418e89fa8047001416f8219060e1ed405780228263006c2cc85a706f504b609684a9095a1284363412d8036075a00bd0c5002e12ea08fc23308bd040e289819e80af0284151405582c6015402b81b881c73ce411f40db913a0c3c4a840c5818a223a06bc2fd0187006478140bd99aa342c64882c51a0902ee2659062816b022c791404d872e2b42010c01b06f5007e15380c306fd00367888a8c8007000c0028021003e165c006812505ca013423f812503da3b4c6f986951e2605cc0c0803f04ee0164184404d801a049417281ed003e168c2cb8003003618846f986951e2606040dd852100a100860718003000900360018267003e0b8c0ef83c68007007c73681490c42185400182e3035a37cc07283c90b3a169405e82df0762374c00686210c36185454f8027172a008405a81ca804f09940988ceb149633942d68ce8801b134400d80268007013400f81490c42000c6f984d100360034013c5210a85003630a861b02b1000e013801f02e20034133859d0176040c00d8e6d030606740cb804505c2013c0a080028177009c00f81490c42006c0e781c70d2a021c08f816a809b007c0a486210036013406b80db0fd61a52026c0270206007c0a484d10036) (ReplayFast.packedGroup 6 0x24b455587010d4e05a405b81eb010228ac0248a231dee065450b8a2508c20fa2024c92d010627b43378a01144e221c55586f90dd602045158ac105823acc12b85e30df61ddc05b81eb0036026c20a89a7011e0bdc15f8069019a062c50b858717f60e741738049015a085c4e783d709ae25cc2e789b6811f10544d3809b125a020c4f6866f1402289c55586f90dd602045158ec11d6502063378a01144e020c4f68887125a2aac37c86eb0e021a9c0b480b70cca006c2ce808f134e10541c18a2308c2285c04c87430a22020436782208133289c2ef811b143a3c6c4db408f8b3a05a429886d70c4a11842ef8e45023e0ca2041c66f0106023c515859d0bda189400b8144811f24b44438a01144e2aec37d86d1011e269c28980d301da03f4512408f925a2aec37d87770df21b5438086f70d1a1a9c1a485fb064219940f5834f108a09e40978ffb144a0334240809f0896045c17c85e1199a064c07b80990d99020e093866f110e280451380031456031c1a389a70142020c37c86d5025e02fc79d87670546191431d82df0bb9020e0a88191010608340478972818f19bc4438a0103d6289c7378103142e031c3378887140207ac5138e6f0e021a340818a3701d1040e37c86d5110e006c08189a7014202fc0978f3b02ee0a8c323821d0b7d04be12b82631c0a26da081c1eb04f2074476a8f3b02ee28ac2ef86470b7e040c2308f34824f10fc46d411f8582057a08bc09f0896111475541079d5a39ac7eb40ff83c21e0a07ec2571ff5016e79c823f00b6045a027c1c3009d036e0a6807b111a196c06d81b281f3063c50d40b9893e12b428180b88113219c2f783d90111038621e8210818315b4302838e817b0714224406b802a02840558503075a0ec429984d303a201aa055c3cf1c56001c03c801e814b134c0d5409f95762e9473d409981320f646d640998ad613141bc8ddd0a761d7c09a872b0b660f9201fcd3f007e301a04bcd6d07ee1e3a031c10b05c90116163848f1fca047c022857b11be09da013c30505960d42010c021008e02cc1d285510ac23ab41928565138e03943348249153e009c359833502722fec67f8cf30076196426d8cf4804f15844e3824901660e942a8802700462fe46708ced0076196426d8ce2804f158405989c701ca02bc1d8801b07e2018c6f080e0804315147a3864701660e9404b8ecf00063cec013856105a6271c269802105d20ecc2c182cb1816068c21386e5134e337c6788cb319d6181c12c4027812e3b3c2a28f470a7e1504323864d008e02cc1d2801b09aa077c16f8559004204c42bb85611e760ec47f680af0766104c0d18026812f150431f804701660e9400d80c1011a025c26a8021089a0db42b48577025e33ec67b8bfb19fe33cc0d28cfd0766158204bc0b31f3e191c2a28f47008e1acc19a863f074a15441b6813917f633fc6818cf30342337c2e6803b0276136202fc05f0ab5024e332816a805f105c01740838cca07a203ec4c11fed01ae14d845c80ab13040e0404f8e2a03fa01ac14300d500be0ea81dc802b005421d8425005d005620280150082058c01a8003026603f41dd4035802a10140e8801f049200d4017866f05a61a8c00784550e6100be00a8405012607442828163000e0c94017815705ba2bac7584035802a10140e88505003601040b1801f0492134417182e108c6045412a84b30f46110438182d101fe3d0c02e804f01321e5200ac405010601f401a801b0082058c00f80970436055c1718015013e001c3378e2b02a607dc0c282410391005604b801f0436058c01a80d700fa015400a8ffd014a0b8c03e830a812f025c041c07d006a01040b1801f0492094c08380d7013e42040418ebd0cde3e0204fc43b0831020e09388ff026642040bb81e7010501f601a8163003e092404f8253020e01f405580d7024d02ae1928b3b05a6283c12488ff0c2221ec293808381061cc204fc01f04aa0b8c00d803502c20b7459d83250b0a0f8201ac163003e092401a8551004601f412983a507462f3a03ec25f1de100d600d809f0fd601f470d80030306007c12483a1015e02ac1298155048e049c01a9027187902ae050800f04aa086c299850308aa0f7204fc067003d024e04986d302ae41a404bc255003d024e00f80930566055c12a40938a0a09c404986470c7e193400f833305ba21ec0ac402f803e00bc31d830b00ce0954168805d013e009404b8163003e092405580230f2e3bc2055c04102c61ba4099409f8a0a01043698275041602aa017c1630aca001a00fc02f0bb2101400f8da5000a2cec0b1843f087a10dc05e80f902a20bac0fc83f71402027c18d8a28817b05444bd80bd1d160fdc3fa817101c70c342e682f0817b0d5405e402f880a369400f8005001e058c0b2815d087a10dc017824b01f225ca017c00500ca01bc03b80f9003628dc79c80e305d60b24499802e817b07e43fa8315013f2fe4670807fa10633a203ac9cb08a6094404f401f89a202f400f84051ef206a403f817505f616a200fc531000a02f400f807500e6003c016850a817b00140b1852b0916149c2a8801f09a210fc21e870314b201cc01c897302e234c40fa8b6d0179007e202848b00b213440028187003e058c21f843d0282186c30a813705ca0bfc0cd4187840a12a40c38244833b01fc7958816830f)) (q (ReplayFast.packedGroup 6 0x140168c4b0107092402bcd911a2100b66888c091a7a1e2c0298d4104a633bc64d8d1b005a1b14387804a805b00b416f8cdc80a7373438887090d7e19e402980050492084c625825319de09ac64d405382a22e1c66e908301c234ca025cd11181200ec69e878b070901060b1804b00820012025c2e300a5010603384250082058c00382e30242095402b80bd03b60454036804a80af19bc1b6863d013d014e2128163000e0e6c29e80af07721a4402b404b8186015a024c791050a1044558402f9aba025a016c24f00a500a600386b4804f071401740218942061a00bc7f501c20ba200ac029016603aa003c0150092001c2d280210059001e00f8249080a00840258e1b001e009c072807b01ee0d2c041800709a614cc281825307b9001e0038015003e10f40258e1b0042003c2028027020603fc07b807b00920344072824907fa051c2338017023a105c0978bb70136416407c80c4810700843518730800f012400a843d00421084003404b804e005421e802100921014025800f025a01ac66f404b80960084504404b804e00840258117001d012e0138015087a0124010804b001e01ae068831d0205012e02480210126009c00a801f087a046c339840504920ff42888ce120ce0dd46c886fd18721dfc26986a3014a14cc65985ab09ee003c0ff80d100f6036c16b85d10baa1c1c2c580f2804f0084013404988760052016c43d000d005e071804a802b003c00f8099005a101400b8049004214cc812806b0a06005401387c70fea01ec054858d01a210d402683f70822020a04cc405002e0124269801505dd01ae124802d080a005c0248021204a01ac072801504a6302c1d9832b0b2101ae0108017004d00b600b802d001d012601084d1046100b601080ef004f01ac05c811c802f101401080030222005c296802d001e02dc04e8099009203bc514802701560ec409f409981322f645e9840b004e2f7a04cc0030132009c60540b7816e005c2968027025500b60078003125a005c202802101ee00b4095c01518150446095800f002e10144d38437004226bc0018111005a04f4605900301323b8a095c405004226bc00789a702223af4095801719d63384205802d19e104ae095826e805700ac60341339e7203a2098c0dd1c5100ae015800e816707ac059408993ea05b44f94069807230f40348cb68037006c241407780ee0222047c077011d020603b80808173006c05c40ff80ee03fa06dc07701b5012603b8048825f006c0ce40ab80ee02aa04cc077013101ae03b806a808b006c022412d80ee115202bc07700ad048e03b812281bf006c06f40eb80ee03aa062c077018902d603b80b4818701dc061412b8036089201ec01b0079049e00d87f28017006c005412180361faa08fc0770749047603b8462823701dc0f1411780ee06ca08ac07705a1044603b814a800f01dc003410f803616fa083c01b0c05040e03b84cc803301dc00c410180361eda07ec0771dfd032e03b80ca80f701dc03d40f780ee11ba077c077146d03b603b839281d301dc285402980ee00a2072c0770299035e00d810081ab006c1f540d38036104a068c0771119031e03b851c817b01dc0fb40b780ee221a059c07710dd01a613f8069099102b61fe811101de2fe2053c4f90e0e1c2c389876307322b3c221903480a70bcc029822a8143155425b4089815e07dc0b9408397e2301c24c8bf680bf0cfc500405d98ba01f462a40318042158200ac0770029009e2ce86210006185400d853100ee00840168521003e01c403c8067004e003c30d80230952048401881f11d7a02246688ce119da2fe46758cdf01ea1304200403180ce01c400d8031010605e409585668063019c03c807101a200c440882db07de0c62018c0250919009e11d839b01ae116c426402380360472010c52b0062369403c8031167614ac2928197004e14ac01880210a4a02cc00d8015022a283c12480b30aa206f402e802303120ad202ecce319da19846704031803e095403c8067049202cc00a8b3b0a3e149400d811500ba00c43ca405d8ce20dc405e81068063006c372843905de08d40188440809b10fc00785cb1a1e341426d805d000a094c1248c9100a601345e9805f0f163444278855505b215bc3aa8cb71a0e1b8411482a7042e14e202fc05d05a6017c6838503080a080c269847d01aa14ca02fc05d000a094c64882d31a0a003c3d08cb7052a031a026c05d000a094c6488d051a1e003c02685551a220ec40728a9f0e76341a026cd0500ba00141298c9104923384687800f0b9606fc3aa86770dc2410c0538d0705e6023466a805f074a013202ec5cb19c2343c68284db01422ff40e68c3d001e08bc02c8077002a34441008bd3058609e43d3805d0562074436f404d97fa10fc056801b086a10ec08780b704f204b46828d0f044608bc0028249001e01340638d10809b15540268a2705e633541fb82df0fe9031e10d8d050036003c11286a30a6632dc28187a11a0d02de687843f015a088c117807700360014007812d043640ac0a689af06a615541e781531a22140c0c240ad887e172c6878d051922338426d80510143043c01c87471879027e09988d10d2e110204cc15b01ad023e0d9846b0a150206040850a810717ac0be4081899a0c7c44640699bd20852024c66f1402289c04189ed110e) (ReplayFast.packedGroup 6 0x362278fb303b212b40644003800e00640098cc10116000c13c8005016a019c090801300060014124802d001a0a24398400d802630ec00c8003000a00b4006824900910066009878c802f01a40074003800e004c0018cc10f1a005c21e8060802f003c003802d002604342aa843d0132006400b40038026001c660878d04f2000c05a4019824a001c00982790f1a03f4660401384f2004c1718007005a047c00787a9004600640e8842300d1004e01280470026009c6788bf919c23734386876b04f2337c17480070f5a00b40638dcf0c0a060c674810b0b0629cc675846d08861a144424025804e001c3d5401380660034013827909aa0b7c003802d0f561eb402380c703062fe466880f519c2004c3118025023100ce0138007006609e43d5807903bd00ce003802d02a2009c5fc8cf119c213145c38cd101c201fa013c007005a00cc141802704f2003c01b803d00f20034024c00f050609e402480b503a2386c0464049895632dc65f8cb90076024201ec00f04f237c404b849f0aaa026c3de8cbe806f092403980051be2016421f8f5904863ce4047403384f22fec67a8cff09b633cc0d8803b0fae00f43304027805a009c016803704f200cc14685ff09b606f40f7800f0aaa19843eb824909164192019c27917a233fc01984db03de06c432b87d7007b09242e6848b1a0500de5fd828d177d009e5ea828d19e9009621080270aee1c0c21a8fc904ba00bc01282cf02e9008e288878d03de0b8c0118bdf17b22f4420582dd179a03043bc870f2039008e288878d05c60df40f784c7051a00dc6818cfd081602ec386876b05ba408466940198a220ee400c851104f21e343d482dd0965006628882790fea01240e880ce801b001c006800304f200640658023000e03541da4023800609e4007847908e6028c00c80c3075e00f4041860d014a236c07681671d7a008c1308076807b028c13c800308f2003c00380a501da021c75e806b21a200f47a2406b800602f40348081010a02b4014806a814b028c13c8003000e02d466040a3800e00363d48029001e09e475e87ab0dca0034050c06b010900360068fc11c0217047f481cf024d027631e80d280a3125432c40418082165c2d183af0c420a7c020862108f20ebc239859d096a01442208239040d0146253843700de01940b2816302ba02541d5880f1e720dcc7d582a0808318841d78479013a11cc02887a9096a1674039894900f2010411c8440813b165c2d180231c520e7c020c7a900a6003a018c031008101ae018806a813700c4099408f8062023a04cc031144d025e0188978812700c44d7408d806204b2044c031024502160188116810700c4081407b806201ea040c03101ed01a601880ee80bf00c43b44057806203a202ac0310bdd014e01880e4809f00c406840398aaa00b200ec03900d2406427d8c3317ea29bc65e4011842e004200acd0d197a34dc602803b0141004617d8010802733ac66f8bf919a2338407a833a8023047c023801309aa014c0278015003a2fec10b802905260a6413c8011001d00761d78198802b004c0278ebd042e0b7c149801d0052000c02982990b0e011c13c801500aa02341d78ed30f6a05fc0188ced02f6083a02ac27905320a4c0098053009e085c007858709aa000c014801d05be3af400a8047023e00460188ebd000600b406f80f7011e044c6598ce1002212da00ac11f17ea2fdc5fc8323001e00c400a808f12320efc3668bff073a0ebc602805f01124262027c0130526020402b8055017e12047fd89db09aa19bc027836a80ab020414c802d0526047c13c8bfb19e60f6c01d805519fd015e009805305320a4c08f82df005a13541328199004e0cbc7cc866f0c6a085c02b844719d610fc06c408180260b7c0298299005a1354149811f04f20ebc1328027065e3e643378635042e066402b8d0d197a34dc602803b09f6015602a800e80af182402b840d196e33547c48ce080af2fd45fb8f8917f1014e14c802d00ae014c05f83af0062289c00780ef0aaa0e740668d3680a7015c0298299005a0a4c08f82790bf6000c1d7892d010206346868cbd00762d42040cbfd17ea131c25740578062289c14c802d0526047c13c800f0aaa02fc1da802b197e348468780850076029c1c4405380620a640168293196a13ec08f8bfb04f233cc263803b071202fc383870b0e261d8c28d85fb00a633f406684431f3a33dc1ce80ef001d014e24083af08863e7467b401d85be22ea009c2990026007400980bf05320a4c13c809b00ae014c1be40579456004e08f8017017e0a64009801d00ae0df4515405785320a4c009801d04f2026c029c3af0062289c016800f0aae118424080ef1ff6053c01880ef077e24b450080a316aa33dc3668cb4803b00c43158f45075e003c1e780ee8027085c08f804718161fd4174801d0292004c2c18abf0062087c023800f020e10d4040405183a21a42016c04b189600b40b180830009012e016804b02c60142025c02d023e2f74688803719de326c69e80730dfe0b8c0c0404380ae312a016c02d181201e4029843f19de34f44bd81810096010c3888c4b0d7e0792029cd11181233bc69e832d0f16014c6a080439a2200c4604807905be337407a8043155a05bc26a81510cea0ff40e984071a6610fc21b8577001e3ecc06f808e805b))) (q (q (ReplayFast.packedGroup 4 0x401180090006024c0d882ed04a601c403c80290cde003c04683a102520f8a004c009000e3644000800f0006009c049400b800600e404940098002002400180928013003c62480070071000613c8405004a0044005886d001e010c000855518910006011806704f2101401280b10022002c436800f00862e44000801918fa0ebc073800918e1006613c886d002200643f28381092a1c2c3b1851900b9006620683ff17da035c63c400184f210140128011001621b4021801900762f9c13c800b004a21b40088c3f080a0094008800f00862b446db80250162008c03380d704f2002c202801110da003c02180190002136c6d7838d00fa0efc01583af00621292015c023004a02c403380d704f2002c436800f002200c4243400b880a003c0138ce1001e008c01280b110220044202806700e201e4026800b076a00ac70680451f5601b2015c05506da18fc1b581c707aa020c02f804e8017338405f80110056015475e836d0c7a18ec20e809f00c6002a015c3af19c202c401580d30c9a0f3c050402b813a0db2013c0391a1d009620282a5042e008e00780570742001400d80f1087a25cc0b2815d086e058c04b801f005a00ac1b58d9b0aaa343c698803f067615dc084802f214234dc55784750f3900660288300802700d449982c9021d) (ReplayFast.packedGroup 3 0x2e21f804f087a01a421b80e102124284082836503e6096c2d58085011e1dec03d4009800e0004124800502ca01940ae806f087a10fc21b816300e6000c13c801f012a006c0048021001601a400683bd002202fc1968b91010209940828115002a11a400e400d9f6603740208e2f1fa204043e4400b80e603ec00884d5077a04c41504009802e1fd40068c0a800f0004124800502ba01bc0398f390026016a001c0010492007c0018005001e058c21b843d001602244d380531a6209f401f4001801e006400080230012000c04980070096155c0058d1904a63264176807900a626c41df847711620bcc38e4019800e)) (q (ReplayFast.packedGroup 1 0x2c03a80e105d5002e0008249000a10f40038003003e00241dc801101f601a405f80810162006c1da8165087e058c03980dd1c5e002c08c8f59011d) (ReplayFast.packedGroup 0 0x60004124801f000a058c21e800700120ee400880fb00d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25707 : (runProg 6 (evenMask 217) (s25707,get4 s25707 0) p25707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h48 h68 h88 h90 h92 h94 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u68 Z1853 68) 100) 108)
  have u98 := (R u108 (R u100 (R u68 Z1859 68) 100) 108)
  have u116 := (R u108 (R u100 (R u68 Z1864 68) 100) 108)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25707 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4288,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5734 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2142,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2142,Z2142⟩,Z3191⟩,⟨⟨(R u1 Z201 1),(R (R Z4845 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1084,(R (R Z6116 u24 24) u88 88),Z1084,Z1084⟩,⟨(R Z2397 u112 112),(R Z7290 u116 116),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3328⟩,⟨⟨(R u65 Z441 65),Z5085,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,(R (R Z6352 u24 24) u88 88),Z1383,Z1383⟩,⟨(R u113 Z2731 113),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3618⟩,⟨⟨Z669,Z5320,Z669,Z669⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6548 u98 98),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2956 113),(R (R Z7781 u99 99) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4484,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,(R (R Z5834 u48 48) u112 112),Z913,Z913⟩,⟨(R u108 Z2174 108),(R Z7157 u104 104),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3220⟩,⟨⟨(R Z270 u38 38),Z4930,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z6178 u24 24) u88 88),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u113 Z2527 113),(R (R Z7343 u94 94) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3451⟩,⟨⟨Z492,Z5141,Z492,Z492⟩,⟨Z1447,(R (R (R Z6375 u24 24) u88 88) u104 104),Z1447,Z1447⟩,⟨(R u102 Z2787 102),(R (R (R Z7543 u24 24) u88 88) u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3668⟩,⟨⟨Z712,Z5372,Z712,Z712⟩,⟨(R u102 Z1901 102),Z6608,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u90 Z3007 90),Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4637,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z965,Z5872,Z965,Z965⟩,⟨(R (R u108 Z2291 108) u112 112),(R (R Z7207 u24 24) u88 88),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,(R u127 Z3251 127)⟩,⟨⟨Z294,(R (R Z4987 u48 48) u112 112),Z294,Z294⟩,⟨Z1235,Z6220,Z1235,Z1235⟩,⟨(R u49 Z2544 49),(R (R Z7409 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3498⟩,⟨⟨(R u79 Z543 79),Z5195,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1509,(R Z6408 u94 94),Z1509,Z1509⟩,⟨(R u127 Z2837 127),(R (R Z7566 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3741⟩,⟨⟨(R u15 Z741 15),Z5601,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1978,(R (R Z6903 u24 24) u88 88),Z1978,Z1978⟩,(R u127 Z3057 127),Z4122⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),(R (R Z4718 u48 48) u112 112),(R u100 (R u68 Z174 68) 100),(R u100 (R u68 Z174 68) 100)⟩,⟨Z1048,(R Z6063 u98 98),Z1048,Z1048⟩,⟨Z2348,(R Z7251 u98 98),Z2348,Z2348⟩,(R u63 Z3269 63)⟩,⟨⟨Z349,(R (R Z5051 u48 48) u112 112),Z349,Z349⟩,⟨(R u90 Z1324 90),(R Z6284 u116 116),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2633 113),(R (R (R (R Z7502 u24 24) u88 88) u92 92) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3557⟩,⟨⟨(R u108 Z604 108),Z5257,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1627 u24 24),(R Z6492 u92 92),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z7696 u94 94) u98 98),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z3811⟩,⟨⟨(R u15 Z759 15),(R (R Z5659 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2083,(R Z6960 u94 94),Z2083,Z2083⟩,(R u63 Z3127 63),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4302,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5747 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2146,(R (R Z7093 u24 24) u88 88),Z2146,Z2146⟩,Z3197⟩,⟨⟨(R u65 Z225 65),(R (R Z4890 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1094,(R Z6128 u94 94),Z1094,Z1094⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7305,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3392⟩,⟨⟨(R u65 Z450 65),(R (R Z5098 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1392 u92 92),(R (R (R Z6358 u24 24) u88 88) u94 94),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2743 113),(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3633⟩,⟨⟨Z688,(R (R Z5348 u48 48) u112 112),Z688,Z688⟩,⟨(R Z1737 u38 38),(R Z6564 u98 98),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2966,(R Z7802 u104 104),Z2966,Z2966⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4502,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R (R Z5848 u48 48) u112 112),Z940,Z940⟩,⟨Z2189,Z7169,Z2189,Z2189⟩,(R Z3227 u94 94)⟩,⟨⟨Z275,Z4936,Z275,Z275⟩,⟨Z1141,(R Z6186 u92 92),Z1141,Z1141⟩,⟨(R u113 Z2531 113),(R (R Z7355 u98 98) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3458⟩,⟨⟨(R u90 Z499 90),Z5147,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1470,(R (R Z6386 u24 24) u88 88),Z1470,Z1470⟩,⟨Z2794,(R (R (R (R Z7549 u24 24) u88 88) u104 104) u116 116),Z2794,Z2794⟩,Z3691⟩,⟨⟨(R Z720 u94 94),Z5400,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1913,Z6628,Z1913,Z1913⟩,Z3012,Z4000⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4660 u48 48) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z970,Z6032,Z970,Z970⟩,⟨Z2312,(R (R (R Z7212 u24 24) u88 88) u116 116),Z2312,Z2312⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z315 15),Z4991,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1264 90),Z6232,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2548 49),(R Z7432 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3517⟩,⟨⟨(R u79 Z555 79),(R (R Z5204 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,Z6444,Z1516,Z1516⟩,⟨(R u127 Z2847 127),(R (R Z7637 u92 92) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3763⟩,⟨⟨(R u79 Z745 79),Z5607,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1989,(R (R Z6932 u24 24) u88 88),Z1989,Z1989⟩,Z3068,Z4142⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4740,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1057,(R Z6076 u104 104),Z1057,Z1057⟩,⟨Z2367,(R Z7256 u98 98),Z2367,Z2367⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z5057,(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R Z6295 u24 24) u88 88),(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨Z2658,(R (R (R Z7506 u24 24) u88 88) u92 92),Z2658,Z2658⟩,Z3575⟩,⟨⟨(R u15 Z621 15),(R (R Z5264 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1631 u24 24),(R (R Z6508 u94 94) u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2912,(R (R Z7740 u98 98) u99 99),Z2912,Z2912⟩,Z3817⟩,⟨⟨(R u15 Z764 15),(R (R Z5683 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2109,(R Z7043 u98 98),Z2109,Z2109⟩,(R u127 Z3152 127),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4356 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,Z5751,Z887,Z887⟩,⟨Z2156,(R Z7117 u92 92),Z2156,Z2156⟩,Z3201⟩,⟨⟨(R u65 Z233 65),Z4908,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1102 u24 24),Z6140,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u49 Z2509 49),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3417⟩,⟨⟨Z472,Z5125,Z472,Z472⟩,⟨Z1401,(R (R (R Z6363 u24 24) u88 88) u98 98),Z1401,Z1401⟩,⟨Z2753,(R (R (R Z7529 u24 24) u88 88) u98 98),Z2753,Z2753⟩,Z3641⟩,⟨⟨Z693,(R (R Z5359 u48 48) u112 112),Z693,Z693⟩,⟨Z1871,(R Z6579 u99 99),Z1871,Z1871⟩,⟨(R Z2989 u26 26),(R Z7841 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3876⟩⟩,⟨⟨⟨Z35,(R (R Z4538 u48 48) u112 112),Z35,Z35⟩,⟨Z950,(R (R Z5858 u48 48) u112 112),Z950,Z950⟩,⟨(R Z2241 u99 99),Z7186,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u102 Z283 102),(R (R Z4948 u48 48) u112 112),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1167,(R Z6195 u98 98),Z1167,Z1167⟩,⟨(R u113 Z2536 113),Z7393,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3465⟩,⟨⟨(R u90 Z505 90),Z5177,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1495 u94 94),(R (R (R Z6392 u24 24) u88 88) u116 116),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u102 Z2799 102),(R (R (R Z7554 u24 24) u88 88) u116 116),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3710⟩,⟨⟨(R u15 Z726 15),(R (R Z5413 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1960 102),Z6668,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u63 Z3025 63),(R (R Z4036 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4692,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z985,Z6042,Z985,Z985⟩,⟨Z2327,(R (R Z7227 u92 92) u94 94),Z2327,Z2327⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z331 79),Z5009,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1271 90),(R Z6248 u92 92),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2572 113),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3528⟩,⟨⟨Z565,Z5235,Z565,Z565⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6456 u92 92) u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2859,(R (R Z7651 u92 92) u98 98),Z2859,Z2859⟩,Z3773⟩,⟨⟨(R u79 Z749 79),Z5636,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2025 u99 99) u104 104),(R (R (R Z6948 u24 24) u88 88) u94 94),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,(R Z3094 u44 44),(R (R Z4176 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),Z4771,(R u100 (R u68 Z183 68) 100),(R u100 (R u68 Z183 68) 100)⟩,⟨Z1071,Z6095,Z1071,Z1071⟩,⟨Z2381,(R Z7269 u116 116),Z2381,Z2381⟩,(R u127 Z3299 127)⟩,⟨⟨Z406,Z5066,Z406,Z406⟩,⟨Z1341,(R Z6308 u94 94),Z1341,Z1341⟩,⟨(R Z2671 u36 36),(R (R (R Z7511 u24 24) u88 88) u92 92),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3596⟩,⟨⟨(R u79 Z646 79),(R (R Z5288 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z6528 u94 94),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2932 49),(R (R Z7753 u98 98) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3832⟩,⟨⟨(R u79 Z787 79),(R (R Z5694 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2122,(R (R Z7054 u24 24) u88 88),Z2122,Z2122⟩,(R u127 Z3163 127),Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4454 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z904 90),(R (R Z5824 u48 48) u112 112),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u108 Z2166 108),(R Z7133 u98 98),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3211⟩,⟨⟨Z244,Z4921,Z244,Z244⟩,⟨Z1121,Z6168,Z1121,Z1121⟩,⟨(R u49 Z2518 49),(R (R (R Z7317 u24 24) u88 88) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3434⟩,⟨⟨(R Z484 u26 26),(R (R Z5134 u48 48) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1411,(R (R Z6370 u24 24) u88 88),Z1411,Z1411⟩,⟨(R Z2777 u38 38),(R (R (R (R Z7536 u24 24) u88 88) u99 99) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3649⟩,⟨⟨Z704,Z5366,Z704,Z704⟩,⟨(R Z1896 u38 38),(R Z6595 u99 99),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u90 Z3001 90),Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4550,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z960,(R (R Z5865 u48 48) u112 112),Z960,Z960⟩,⟨(R u108 Z2278 108),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u102 Z289 102),Z4979,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1177 u88 88),Z6204,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2540 113),(R (R (R Z7402 u24 24) u88 88) u99 99),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3491⟩,⟨⟨(R u15 Z518 15),(R (R Z5188 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1502,(R (R Z6398 u24 24) u88 88),Z1502,Z1502⟩,⟨(R u63 Z2815 63),(R (R Z7562 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3733⟩,⟨⟨(R u15 Z732 15),Z5493,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z6696,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,(R u127 Z3049 127),Z4080⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4708,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1025,Z6052,Z1025,Z1025⟩,⟨Z2343,(R Z7240 u94 94),Z2343,Z2343⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z341 79),Z5034,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1280,Z6264,Z1280,Z1280⟩,⟨Z2594,(R (R Z7497 u24 24) u88 88),Z2594,Z2594⟩,Z3539⟩,⟨⟨(R u68 Z593 68),Z5244,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6472 u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2883 u24 24),(R (R (R Z7690 u94 94) u98 98) u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3797⟩,⟨⟨(R u79 Z754 79),(R (R Z5648 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2040,(R (R Z6955 u24 24) u88 88),Z2040,Z2040⟩,(R u108 Z3100 108),Z4192⟩⟩,⟨⟨⟨(R u100 (R u68 Z187 68) 100),(R (R Z4795 u48 48) u112 112),(R u100 (R u68 Z187 68) 100),(R u100 (R u68 Z187 68) 100)⟩,⟨Z1076,Z6104,Z1076,Z1076⟩,⟨(R u102 Z2391 102),(R Z7280 u116 116),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3320⟩,⟨⟨(R u1 Z426 1),Z5076,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,Z6336,Z1364,Z1364⟩,⟨(R u49 Z2706 49),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3614⟩,⟨⟨(R u79 Z657 79),(R (R Z5307 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6539 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2947 113),(R Z7765 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3848⟩,⟨⟨Z811,Z5706,Z811,Z811⟩,⟨Z2134,(R (R (R Z7083 u24 24) u88 88) u92 92),Z2134,Z2134⟩,Z3175,Z4262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4294,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5736,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2143,(R (R Z7089 u24 24) u88 88),Z2143,Z2143⟩,Z3194⟩,⟨⟨(R u1 Z206 1),(R (R Z4855 u48 48) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1085,Z6120,Z1085,Z1085⟩,⟨Z2401,(R Z7291 u116 116),Z2401,Z2401⟩,Z3375⟩,⟨⟨(R u65 Z446 65),Z5086,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1388 u92 92),(R (R (R Z6353 u24 24) u88 88) u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2732 113),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3619⟩,⟨⟨Z671,Z5340,Z671,Z671⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6556 u98 98),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2958 113),(R Z7783 u99 99),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4496,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R (R Z5839 u48 48) u112 112),Z917,Z917⟩,⟨(R u108 Z2175 108),Z7159,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3224⟩,⟨⟨(R Z271 u38 38),(R (R Z4933 u48 48) u112 112),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1127 u94 94),(R (R Z6179 u24 24) u88 88),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u113 Z2528 113),(R Z7345 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3452⟩,⟨⟨(R u90 Z495 90),(R (R Z5144 u48 48) u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1452,(R (R (R Z6376 u24 24) u88 88) u104 104),Z1452,Z1452⟩,⟨(R u102 Z2789 102),(R (R Z7545 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3686⟩,⟨⟨Z715,Z5390,Z715,Z715⟩,⟨(R u102 Z1905 102),Z6615,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u90 Z3009 90),Z3980⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4648,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z966,Z5890,Z966,Z966⟩,⟨Z2295,(R (R (R Z7208 u24 24) u88 88) u104 104),Z2295,Z2295⟩,(R u127 Z3252 127)⟩,⟨⟨Z300,Z4988,Z300,Z300⟩,⟨(R Z1259 u26 26),(R Z6222 u116 116),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2545 49),(R (R Z7410 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3500⟩,⟨⟨(R u79 Z544 79),Z5197,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1510,(R Z6412 u98 98),Z1510,Z1510⟩,⟨(R u127 Z2840 127),(R (R Z7567 u92 92) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3745⟩,⟨⟨(R u79 Z742 79),(R (R Z5604 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1980,(R Z6905 u92 92),Z1980,Z1980⟩,(R u127 Z3061 127),Z4124⟩⟩,⟨⟨⟨(R u68 Z175 68),(R (R Z4720 u48 48) u112 112),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1051,(R Z6064 u98 98),Z1051,Z1051⟩,⟨Z2354,(R Z7253 u98 98),Z2354,Z2354⟩,(R u63 Z3271 63)⟩,⟨⟨Z353,(R (R Z5052 u48 48) u112 112),Z353,Z353⟩,⟨(R u90 Z1334 90),Z6288,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2635 113),(R (R (R (R Z7503 u24 24) u88 88) u92 92) u99 99),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3560⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z5261,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R Z1628 u24 24),(R (R Z6495 u94 94) u98 98),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7719 u94 94),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3813⟩,⟨⟨(R u15 Z760 15),Z5660,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2084,(R (R Z6971 u92 92) u94 94),Z2084,Z2084⟩,(R u63 Z3128 63),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4320,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z864,(R (R Z5748 u48 48) u112 112),Z864,Z864⟩,⟨Z2153,(R (R Z7094 u24 24) u88 88),Z2153,Z2153⟩,Z3198⟩,⟨⟨(R u65 Z226 65),(R (R Z4894 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,(R Z6132 u98 98),Z1095,Z1095⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7307 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3395⟩,⟨⟨(R u65 Z452 65),Z5115,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R (R (R Z6359 u24 24) u88 88) u94 94),Z1393,Z1393⟩,⟨(R u113 Z2744 113),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3635⟩,⟨⟨Z689,Z5350,Z689,Z689⟩,⟨(R Z1786 u36 36),(R Z6566 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2976,Z7807,Z2976,Z2976⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4510,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,(R (R Z5849 u48 48) u112 112),Z941,Z941⟩,⟨(R Z2212 u44 44),(R Z7171 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3228 u94 94)⟩,⟨⟨(R u102 Z277 102),Z4939,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1150 u24 24),(R Z6191 u94 94),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u113 Z2532 113),(R Z7360 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3460⟩,⟨⟨(R u90 Z501 90),(R (R Z5168 u48 48) u112 112),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1471,(R (R Z6388 u24 24) u88 88),Z1471,Z1471⟩,⟨(R u102 Z2795 102),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3697⟩,⟨⟨(R Z721 u94 94),(R (R Z5404 u48 48) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1923,(R Z6632 u104 104),Z1923,Z1923⟩,Z3018,Z4002⟩⟩,⟨⟨⟨Z88,Z4676,Z88,Z88⟩,⟨Z972,Z6035,Z972,Z972⟩,⟨Z2318,(R (R Z7213 u24 24) u88 88),Z2318,Z2318⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z318 15),Z5001,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1265 90),Z6236,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2549 49),(R Z7436 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3521⟩,⟨⟨(R u79 Z556 79),Z5205,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1520,Z6448,Z1520,Z1520⟩,⟨(R u127 Z2849 127),(R (R Z7641 u92 92) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3765⟩,⟨⟨(R u79 Z746 79),(R (R Z5628 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2001,(R Z6934 u92 92),Z2001,Z2001⟩,Z3071,Z4146⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),(R (R Z4747 u48 48) u112 112),(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨Z1063,Z6080,Z1063,Z1063⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z7262 u99 99) u116 116),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u68 Z380 68),Z5060,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R Z6296 u24 24) u88 88),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2665,(R (R (R Z7508 u24 24) u88 88) u92 92),Z2665,Z2665⟩,Z3589⟩,⟨⟨(R u15 Z622 15),Z5265,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z6512 u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2920 49),(R (R Z7741 u98 98) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3823⟩,⟨⟨(R u15 Z766 15),Z5688,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2110,Z7047,Z2110,Z2110⟩,(R u127 Z3153 127),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4426,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z888 u26 26),Z5752,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2159 u44 44),(R Z7127 u94 94),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3203⟩,⟨⟨(R u65 Z237 65),Z4910,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1108,(R Z6144 u104 104),Z1108,Z1108⟩,⟨(R u49 Z2510 49),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3418⟩,⟨⟨Z477,Z5126,Z477,Z477⟩,⟨Z1402,(R (R (R Z6364 u24 24) u88 88) u98 98),Z1402,Z1402⟩,⟨Z2768,(R (R (R Z7530 u24 24) u88 88) u98 98),Z2768,Z2768⟩,Z3642⟩,⟨⟨Z694,Z5360,Z694,Z694⟩,⟨(R Z1892 u38 38),(R Z6580 u99 99),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2990 u26 26),(R Z7852 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4540 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z951,(R (R Z5859 u48 48) u112 112),Z951,Z951⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R Z7188 u24 24) u88 88),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u102 Z286 102),Z4949,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1168,(R Z6196 u98 98),Z1168,Z1168⟩,⟨(R u113 Z2537 113),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3467⟩,⟨⟨Z507,(R (R Z5179 u48 48) u112 112),Z507,Z507⟩,⟨(R Z1496 u94 94),(R (R Z6394 u24 24) u88 88),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2801,(R (R Z7555 u24 24) u88 88),Z2801,Z2801⟩,Z3718⟩,⟨⟨(R u15 Z728 15),(R (R Z5414 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1970 102),Z6669,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u63 Z3035 63),Z4046⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4694 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u68 Z999 68),(R (R Z6046 u24 24) u88 88),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2329,(R Z7234 u92 92),Z2329,Z2329⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z334 79),Z5010,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1273,(R Z6252 u94 94),Z1273,Z1273⟩,⟨(R u113 Z2574 113),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3531⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z5236,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6460 u92 92) u99 99),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2860,(R Z7677 u92 92),Z2860,Z2860⟩,Z3774⟩,⟨⟨(R u79 Z750 79),Z5637,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2027 u104 104),(R (R (R Z6949 u24 24) u88 88) u98 98),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R Z3095 u44 44),Z4186⟩⟩,⟨⟨⟨(R u68 Z184 68),(R (R Z4780 u48 48) u112 112),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1072,Z6096,Z1072,Z1072⟩,⟨(R u102 Z2382 102),Z7271,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u1 Z411 1),(R (R Z5069 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1343,(R Z6312 u98 98),Z1343,Z1343⟩,⟨(R Z2672 u36 36),(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3598⟩,⟨⟨(R u79 Z647 79),(R (R Z5294 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z6532 u94 94),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2940 113),(R Z7755 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3842⟩,⟨⟨(R u79 Z790 79),(R (R Z5702 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2130,(R Z7061 u104 104),Z2130,Z2130⟩,(R u127 Z3164 127),Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4456 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z905 90),(R (R Z5828 u48 48) u112 112),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2168,(R (R Z7134 u98 98) u116 116),Z2168,Z2168⟩,Z3214⟩,⟨⟨Z247,Z4924,Z247,Z247⟩,⟨(R (R Z1123 u88 88) u94 94),Z6172,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u49 Z2524 49),(R (R Z7318 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3436⟩,⟨⟨(R Z485 u26 26),Z5135,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1412,(R (R Z6371 u24 24) u88 88),Z1412,Z1412⟩,⟨(R Z2778 u38 38),(R (R (R Z7537 u24 24) u88 88) u99 99),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3661⟩,⟨⟨Z706,(R (R Z5369 u48 48) u112 112),Z706,Z706⟩,⟨Z1897,(R Z6597 u99 99),Z1897,Z1897⟩,Z3003,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,(R (R Z5869 u48 48) u112 112),Z961,Z961⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u102 Z291 102),Z4980,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1179 u88 88),(R Z6208 u104 104),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2541,(R (R (R Z7404 u24 24) u88 88) u104 104),Z2541,Z2541⟩,Z3493⟩,⟨⟨(R u15 Z519 15),(R (R Z5189 u48 48) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1503,(R (R Z6399 u24 24) u88 88),Z1503,Z1503⟩,⟨(R u63 Z2823 63),(R (R Z7563 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3735⟩,⟨⟨(R u15 Z734 15),Z5587,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6700,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,(R u127 Z3050 127),(R (R Z4108 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4710 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1026,(R Z6056 u92 92),Z1026,Z1026⟩,⟨Z2344,(R (R Z7241 u94 94) u104 104),Z2344,Z2344⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z5038 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1287,(R Z6268 u104 104),Z1287,Z1287⟩,⟨(R u49 Z2597 49),(R (R (R Z7498 u24 24) u88 88) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3540⟩,⟨⟨(R u108 Z595 108),Z5245,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6480 u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2884 u24 24),(R (R Z7691 u94 94) u98 98),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3799⟩,⟨⟨(R u79 Z755 79),Z5650,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z6956 u24 24) u88 88) u116 116),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,(R u108 Z3109 108),Z4196⟩⟩,⟨⟨⟨(R u68 Z188 68),Z4827,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨Z1081,Z6108,Z1081,Z1081⟩,⟨(R u102 Z2392 102),Z7282,(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3324⟩,⟨⟨(R u65 Z434 65),Z5077,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,Z6344,Z1366,Z1366⟩,⟨(R u49 Z2707 49),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3615⟩,⟨⟨(R u79 Z658 79),(R (R Z5308 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6540 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2952 113),(R (R Z7766 u98 98) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5707,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2135,(R (R (R Z7084 u24 24) u88 88) u94 94),Z2135,Z2135⟩,Z3177,Z4264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4298 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5737,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2144,(R (R Z7091 u24 24) u88 88),Z2144,Z2144⟩,Z3195⟩,⟨⟨(R u1 Z213 1),Z4857,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1086,(R Z6124 u92 92),Z1086,Z1086⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7293 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3378⟩,⟨⟨(R u65 Z447 65),Z5087,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1389 u92 92),(R (R (R Z6354 u24 24) u88 88) u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2733 113),(R (R (R (R Z7522 u24 24) u88 88) u98 98) u99 99),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3620⟩,⟨⟨Z678,Z5341,Z678,Z678⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6558 u98 98) u116 116),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2961,(R Z7786 u99 99),Z2961,Z2961⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4498 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R (R Z5843 u48 48) u112 112),Z922,Z922⟩,⟨(R u108 Z2178 108),(R Z7160 u116 116),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R Z3225 u94 94)⟩,⟨⟨(R Z272 u38 38),Z4934,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z6180 u24 24) u88 88),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u113 Z2529 113),(R Z7349 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3455⟩,⟨⟨(R u90 Z497 90),Z5145,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1464,(R (R Z6378 u24 24) u88 88),Z1464,Z1464⟩,⟨(R u102 Z2791 102),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3689⟩,⟨⟨(R Z718 u94 94),(R (R Z5393 u48 48) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u102 Z1906 102),Z6616,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u90 Z3010 90),Z3986⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4657 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z967,(R (R Z5898 u24 24) u88 88),Z967,Z967⟩,⟨Z2300,(R (R Z7209 u24 24) u88 88),Z2300,Z2300⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z308 15),Z4989,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1260 u26 26),Z6227,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2546 49),(R Z7412 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3505⟩,⟨⟨(R u79 Z550 79),Z5200,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1514,Z6428,Z1514,Z1514⟩,⟨(R u127 Z2841 127),(R (R Z7590 u98 98) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3746⟩,⟨⟨(R u79 Z743 79),Z5605,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1983,(R (R Z6918 u24 24) u88 88),Z1983,Z1983⟩,(R u127 Z3062 127),Z4126⟩⟩,⟨⟨⟨(R u100 (R u68 Z176 68) 100),Z4730,(R u100 (R u68 Z176 68) 100),(R u100 (R u68 Z176 68) 100)⟩,⟨Z1052,(R Z6067 u99 99),Z1052,Z1052⟩,⟨Z2355,(R (R Z7254 u98 98) u116 116),Z2355,Z2355⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R (R Z5053 u48 48) u112 112),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),Z6292,(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R (R Z7504 u24 24) u88 88) u92 92),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3561⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z5262,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1629,(R (R Z6496 u94 94) u98 98),Z1629,Z1629⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7722 u94 94),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3814⟩,⟨⟨(R u15 Z761 15),Z5661,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2107,(R Z6980 u92 92),Z2107,Z2107⟩,(R u63 Z3140 63),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4340,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z885 u26 26),(R (R Z5749 u48 48) u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2154,(R (R Z7108 u92 92) u98 98),Z2154,Z2154⟩,Z3199⟩,⟨⟨(R u65 Z227 65),(R (R Z4899 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,(R Z6135 u99 99),Z1096,Z1096⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3397⟩,⟨⟨Z455,Z5116,Z455,Z455⟩,⟨Z1399,(R (R (R Z6360 u24 24) u88 88) u94 94),Z1399,Z1399⟩,⟨(R u113 Z2745 113),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3637⟩,⟨⟨Z690,Z5352,Z690,Z690⟩,⟨(R Z1788 u36 36),(R Z6568 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2977,(R Z7822 u104 104),Z2977,Z2977⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z948,(R (R Z5853 u48 48) u112 112),Z948,Z948⟩,⟨(R u108 Z2218 108),(R (R Z7174 u24 24) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R Z3229 u94 94)⟩,⟨⟨Z281,Z4940,Z281,Z281⟩,⟨(R Z1153 u24 24),(R Z6192 u94 94),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2534 113),Z7375,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3462⟩,⟨⟨(R u90 Z502 90),(R (R Z5174 u48 48) u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1491,(R (R (R Z6390 u24 24) u88 88) u116 116),Z1491,Z1491⟩,⟨(R u102 Z2796 102),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3701⟩,⟨⟨(R Z722 u94 94),(R (R Z5408 u48 48) u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u102 Z1958 102),(R Z6652 u104 104),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u63 Z3019 63),Z4032⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4678 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z974,Z6036,Z974,Z974⟩,⟨Z2319,(R (R Z7214 u24 24) u88 88),Z2319,Z2319⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z320 15),Z5004,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1267 90),(R (R Z6238 u24 24) u88 88),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2550 49),(R Z7440 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3524⟩,⟨⟨(R u79 Z557 79),Z5206,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1525 u26 26),(R (R Z6451 u92 92) u94 94),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u127 Z2850 127),(R (R Z7646 u92 92) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3767⟩,⟨⟨(R u79 Z747 79),Z5630,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2019,(R (R Z6946 u24 24) u88 88),Z2019,Z2019⟩,Z3086,Z4172⟩⟩,⟨⟨⟨(R u68 Z181 68),Z4749,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1069,Z6087,Z1069,Z1069⟩,⟨(R Z2373 u38 38),(R Z7265 u104 104),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u68 Z390 68),Z5061,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z6304 u92 92),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R Z2668 u36 36),(R (R (R (R Z7509 u24 24) u88 88) u92 92) u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3591⟩,⟨⟨(R u15 Z634 15),Z5266,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),(R Z6519 u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2921 49),(R Z7747 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3826⟩,⟨⟨(R u79 Z785 79),(R (R Z5689 u48 48) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2115,(R Z7050 u116 116),Z2115,Z2115⟩,(R u127 Z3154 127),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4440,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z889 u26 26),Z5818,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u108 Z2163 108),(R (R Z7130 u98 98) u104 104),(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3208⟩,⟨⟨(R u65 Z238 65),(R (R Z4917 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1109,Z6148,Z1109,Z1109⟩,⟨(R u49 Z2514 49),(R (R Z7314 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3420⟩,⟨⟨(R Z482 u26 26),Z5127,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1403,(R (R (R Z6367 u24 24) u88 88) u99 99),Z1403,Z1403⟩,⟨(R Z2774 u38 38),(R (R (R (R Z7532 u24 24) u88 88) u99 99) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3644⟩,⟨⟨Z695,Z5361,Z695,Z695⟩,⟨(R Z1893 u38 38),(R Z6587 u99 99),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u90 Z2995 90),Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z952,(R (R Z5863 u48 48) u112 112),Z952,Z952⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z7191 u94 94),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u63 Z3239 63)⟩,⟨⟨Z287,Z4950,Z287,Z287⟩,⟨Z1171,(R Z6199 u99 99),Z1171,Z1171⟩,⟨(R u113 Z2538 113),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3488⟩,⟨⟨Z512,(R (R Z5183 u48 48) u112 112),Z512,Z512⟩,⟨(R Z1497 u94 94),(R (R Z6395 u24 24) u88 88),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2806,(R (R Z7556 u24 24) u88 88),Z2806,Z2806⟩,Z3719⟩,⟨⟨(R u15 Z730 15),(R (R Z5484 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z6672,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,(R u63 Z3037 63),Z4056⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4696 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R Z6047 u24 24) u88 88),(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2330,(R (R Z7238 u94 94) u98 98),Z2330,Z2330⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z335 79),Z5011,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1274,(R Z6256 u98 98),Z1274,Z1274⟩,⟨(R u113 Z2576 113),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3536⟩,⟨⟨(R Z588 u44 44),Z5240,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6464 u92 92),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2871,(R (R Z7685 u92 92) u116 116),Z2871,Z2871⟩,Z3793⟩,⟨⟨(R u79 Z751 79),(R (R Z5643 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2028 u99 99) u104 104),(R (R (R Z6950 u24 24) u88 88) u99 99),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,(R Z3096 u44 44),Z4188⟩⟩,⟨⟨⟨(R u100 (R u68 Z185 68) 100),Z4787,(R u100 (R u68 Z185 68) 100),(R u100 (R u68 Z185 68) 100)⟩,⟨Z1074,Z6100,Z1074,Z1074⟩,⟨(R u102 Z2383 102),(R Z7272 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3317⟩,⟨⟨(R u1 Z414 1),Z5071,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1355,Z6328,Z1355,Z1355⟩,⟨(R Z2673 u36 36),(R (R (R (R Z7513 u24 24) u88 88) u94 94) u99 99),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3602⟩,⟨⟨(R u79 Z648 79),Z5296,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6535 u98 98) u99 99),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2943 113),(R (R Z7756 u98 98) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3843⟩,⟨⟨(R u79 Z792 79),(R (R Z5703 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2131,(R (R Z7068 u24 24) u88 88),Z2131,Z2131⟩,(R u127 Z3165 127),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4466,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z907 90),(R (R Z5832 u48 48) u112 112),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2169,(R Z7136 u98 98),Z2169,Z2169⟩,Z3215⟩,⟨⟨Z261,Z4925,Z261,Z261⟩,⟨(R (R Z1124 u88 88) u94 94),Z6175,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u113 Z2525 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3437⟩,⟨⟨(R u90 Z488 90),Z5136,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1413,(R (R Z6372 u24 24) u88 88),Z1413,Z1413⟩,⟨(R Z2779 u38 38),(R (R (R Z7538 u24 24) u88 88) u99 99),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3663⟩,⟨⟨Z708,Z5370,Z708,Z708⟩,⟨(R u102 Z1899 102),(R Z6600 u99 99),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u90 Z3004 90),Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4634 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z962,(R (R Z5870 u48 48) u112 112),Z962,Z962⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R (R Z7205 u24 24) u88 88) u98 98),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u102 Z292 102),Z4983,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1180 u88 88),Z6212,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2542 49),(R (R Z7407 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3495⟩,⟨⟨(R u15 Z531 15),Z5191,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,(R (R Z6400 u24 24) u88 88),Z1504,Z1504⟩,⟨(R u63 Z2826 63),(R (R (R Z7564 u24 24) u88 88) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3737⟩,⟨⟨(R u15 Z737 15),Z5597,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z6712,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,(R u127 Z3051 127),Z4116⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4712 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1027,(R Z6060 u94 94),Z1027,Z1027⟩,⟨Z2345,(R (R Z7245 u94 94) u116 116),Z2345,Z2345⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z344 79),Z5040,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1322 90),Z6272,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2598 49),(R (R Z7499 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3553⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z5246,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6487 u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7693 u94 94) u98 98),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3800⟩,⟨⟨(R u79 Z757 79),Z5652,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z6957 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R (R Z3119 u92 92) u116 116),Z4204⟩⟩,⟨⟨⟨Z194,(R (R Z4834 u48 48) u112 112),Z194,Z194⟩,⟨Z1082,Z6112,Z1082,Z1082⟩,⟨Z2393,(R Z7287 u116 116),Z2393,Z2393⟩,Z3326⟩,⟨⟨(R u65 Z437 65),Z5081,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,Z6348,Z1381,Z1381⟩,⟨(R u49 Z2719 49),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3616⟩,⟨⟨(R u79 Z659 79),Z5310,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6544 u98 98) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2953 113),(R (R Z7767 u98 98) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5728 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2136,(R (R (R Z7085 u24 24) u88 88) u98 98),Z2136,Z2136⟩,Z3185,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4300 u48 48) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5743 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2145,(R (R (R Z7092 u24 24) u88 88) u116 116),Z2145,Z2145⟩,Z3196⟩,⟨⟨(R u65 Z221 65),(R (R Z4885 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1093,(R Z6127 u94 94),Z1093,Z1093⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7296 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3380⟩,⟨⟨(R u65 Z449 65),Z5095,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1390 u92 92),(R (R (R Z6356 u24 24) u88 88) u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2739 113),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3632⟩,⟨⟨Z684,Z5345,Z684,Z684⟩,⟨(R Z1736 u36 36),(R Z6563 u98 98),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2965,(R Z7793 u99 99),Z2965,Z2965⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4500 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R (R Z5847 u48 48) u112 112),Z935,Z935⟩,⟨(R Z2187 u98 98),Z7162,(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R Z3226 u94 94)⟩,⟨⟨(R Z273 u38 38),Z4935,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1129,Z6184,Z1129,Z1129⟩,⟨(R u113 Z2530 113),(R Z7351 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3456⟩,⟨⟨Z498,Z5146,Z498,Z498⟩,⟨Z1465,(R (R Z6380 u24 24) u88 88),Z1465,Z1465⟩,⟨(R u102 Z2793 102),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3690⟩,⟨⟨Z719,(R (R Z5399 u48 48) u112 112),Z719,Z719⟩,⟨(R u102 Z1907 102),Z6623,(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R u90 Z3011 90),Z3992⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4658 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,Z5939,Z969,Z969⟩,⟨Z2302,(R (R Z7211 u24 24) u88 88),Z2302,Z2302⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z309 15),Z4990,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1262 90),Z6228,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2547 49),(R (R Z7423 u92 92) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3506⟩,⟨⟨(R u79 Z551 79),Z5201,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1515,Z6436,Z1515,Z1515⟩,⟨(R u127 Z2846 127),(R (R (R Z7633 u92 92) u94 94) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩,⟨⟨(R u79 Z744 79),Z5606,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1984,(R Z6921 u94 94),Z1984,Z1984⟩,(R u127 Z3063 127),Z4138⟩⟩,⟨⟨⟨(R u100 (R u68 Z177 68) 100),Z4738,(R u100 (R u68 Z177 68) 100),(R u100 (R u68 Z177 68) 100)⟩,⟨Z1053,Z6071,Z1053,Z1053⟩,⟨Z2358,(R Z7255 u98 98),Z2358,Z2358⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z377 u24 24),Z5054,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R Z6294 u24 24) u88 88),(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨Z2652,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z2652,Z2652⟩,Z3572⟩,⟨⟨Z618,Z5263,Z618,Z618⟩,⟨(R Z1630 u24 24),(R Z6504 u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z7737 u98 98) u99 99),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z3816⟩,⟨⟨(R u15 Z763 15),Z5662,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2108,(R (R Z7039 u24 24) u88 88),Z2108,Z2108⟩,(R u127 Z3151 127),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4354 u48 48) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z886 u26 26),Z5750,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2155,(R Z7112 u92 92),Z2155,Z2155⟩,Z3200⟩,⟨⟨(R u65 Z232 65),(R (R Z4900 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1100 u24 24),(R Z6136 u99 99),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3399⟩,⟨⟨Z459,Z5120,Z459,Z459⟩,⟨Z1400,(R (R (R Z6362 u24 24) u88 88) u98 98),Z1400,Z1400⟩,⟨Z2750,(R (R (R (R Z7528 u24 24) u88 88) u98 98) u116 116),Z2750,Z2750⟩,Z3639⟩,⟨⟨Z691,Z5356,Z691,Z691⟩,⟨(R Z1789 u36 36),(R Z6571 u99 99),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2986,Z7839,Z2986,Z2986⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4534,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z949,(R (R Z5857 u48 48) u112 112),Z949,Z949⟩,⟨(R u108 Z2219 108),(R Z7177 u94 94),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u102 Z282 102),Z4941,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1154 u24 24),(R Z6194 u98 98),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2535 113),(R Z7382 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3463⟩,⟨⟨(R u90 Z504 90),Z5176,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1494 u94 94),(R (R (R Z6391 u24 24) u88 88) u116 116),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u102 Z2798 102),(R (R Z7553 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3703⟩,⟨⟨(R Z723 u94 94),(R (R Z5412 u48 48) u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u102 Z1959 102),Z6660,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u63 Z3024 63),(R (R Z4034 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4680 u48 48) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z979,Z6040,Z979,Z979⟩,⟨Z2326,(R Z7220 u104 104),Z2326,Z2326⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z5008 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1268 90),Z6244,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2551 49),(R (R Z7446 u98 98) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3527⟩,⟨⟨Z562,Z5209,Z562,Z562⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6452 u92 92) u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2852 127),(R (R Z7648 u92 92) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3769⟩,⟨⟨(R u79 Z748 79),(R (R Z5634 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R (R Z6947 u24 24) u88 88) u92 92),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R Z3092 u44 44),(R (R Z4174 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),(R (R Z4764 u48 48) u112 112),(R u100 (R u68 Z182 68) 100),(R u100 (R u68 Z182 68) 100)⟩,⟨Z1070,Z6094,Z1070,Z1070⟩,⟨(R u102 Z2379 102),Z7266,(R u102 Z2379 102),(R u102 Z2379 102)⟩,(R u127 Z3297 127)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5062,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),(R Z6307 u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,⟨(R Z2670 u36 36),(R (R (R Z7510 u24 24) u88 88) u92 92),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3595⟩,⟨⟨(R u79 Z645 79),Z5267,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1655 u92 92) u94 94),(R Z6520 u94 94),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u49 Z2930 49),(R (R Z7748 u98 98) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3830⟩,⟨⟨(R u79 Z786 79),Z5692,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2121,Z7052,Z2121,Z2121⟩,(R u127 Z3162 127),(R (R Z4240 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4450,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z901 90),(R (R Z5819 u48 48) u112 112),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u108 Z2165 108),(R Z7131 u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3209⟩,⟨⟨(R u65 Z239 65),Z4919,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1112,Z6164,Z1112,Z1112⟩,⟨(R u49 Z2515 49),(R (R Z7316 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3432⟩,⟨⟨(R Z483 u26 26),Z5131,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1404,(R (R (R Z6368 u24 24) u88 88) u99 99),Z1404,Z1404⟩,⟨(R Z2776 u38 38),(R (R (R Z7535 u24 24) u88 88) u99 99),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3645⟩,⟨⟨Z702,Z5362,Z702,Z702⟩,⟨(R Z1894 u38 38),(R Z6588 u99 99),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u90 Z2998 90),Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4548,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z953,(R (R Z5864 u48 48) u112 112),Z953,Z953⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z7195 u104 104),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u102 Z288 102),Z4951,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1176 u88 88),(R Z6200 u99 99),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2539 113),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3489⟩,⟨⟨(R u15 Z513 15),(R (R Z5187 u48 48) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1499,(R (R Z6396 u24 24) u88 88),Z1499,Z1499⟩,⟨(R u63 Z2814 63),(R (R (R Z7561 u24 24) u88 88) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3722⟩,⟨⟨(R u15 Z731 15),(R (R Z5490 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z6695,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,(R u127 Z3045 127),Z4078⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4706,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,(R (R Z6048 u24 24) u88 88),Z1023,Z1023⟩,⟨Z2342,(R (R Z7239 u94 94) u99 99),Z2342,Z2342⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z5032 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1277,(R Z6260 u99 99),Z1277,Z1277⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R (R Z7494 u24 24) u88 88) u104 104),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3538⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z5243 u48 48) u112 112),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6468 u92 92) u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2873,(R (R Z7686 u92 92) u116 116),Z2873,Z2873⟩,Z3794⟩,⟨⟨(R u79 Z753 79),(R (R Z5647 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2029 u99 99),(R (R (R Z6952 u24 24) u88 88) u104 104),(R Z2029 u99 99),(R Z2029 u99 99)⟩,(R Z3097 u44 44),Z4190⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),Z4792,(R u100 (R u68 Z186 68) 100),(R u100 (R u68 Z186 68) 100)⟩,⟨Z1075,Z6103,Z1075,Z1075⟩,⟨Z2384,Z7279,Z2384,Z2384⟩,Z3318⟩,⟨⟨(R u1 Z415 1),Z5072,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,Z6335,Z1356,Z1356⟩,⟨Z2700,(R (R (R Z7514 u24 24) u88 88) u94 94),Z2700,Z2700⟩,Z3613⟩,⟨⟨(R u79 Z656 79),(R (R Z5303 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6536 u98 98) u99 99),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2946 113),(R Z7758 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3847⟩,⟨⟨(R Z810 u112 112),(R (R Z5704 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2133,(R (R Z7082 u24 24) u88 88),Z2133,Z2133⟩,(R u127 Z3166 127),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4470,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z908 90),(R (R Z5833 u48 48) u112 112),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2172,(R Z7144 u99 99),Z2172,Z2172⟩,Z3217⟩,⟨⟨(R Z269 u38 38),Z4926,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1125 u88 88),Z6176,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u113 Z2526 113),(R (R Z7332 u92 92) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3439⟩,⟨⟨(R u90 Z491 90),Z5137,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1414,(R (R (R Z6374 u24 24) u88 88) u104 104),Z1414,Z1414⟩,⟨(R u102 Z2782 102),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3665⟩,⟨⟨Z710,Z5371,Z710,Z710⟩,⟨(R u102 Z1900 102),Z6607,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u90 Z3006 90),Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4636 u48 48) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z964,(R (R Z5871 u48 48) u112 112),Z964,Z964⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R (R Z7206 u24 24) u88 88) u99 99),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u102 Z293 102),Z4984,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1181,Z6219,Z1181,Z1181⟩,⟨(R u49 Z2543 49),(R (R (R Z7408 u24 24) u88 88) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3496⟩,⟨⟨(R u79 Z539 79),Z5192,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1508,(R Z6404 u92 92),Z1508,Z1508⟩,⟨(R u127 Z2834 127),(R (R (R Z7565 u24 24) u88 88) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3739⟩,⟨⟨(R u15 Z739 15),Z5600,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1977,(R (R Z6887 u24 24) u88 88),Z1977,Z1977⟩,(R u127 Z3056 127),Z4118⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4716 u48 48) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1046,(R Z6062 u98 98),Z1046,Z1046⟩,⟨Z2347,(R Z7247 u94 94),Z2347,Z2347⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z5047 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1323 90),Z6280,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2610 49),(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3555⟩,⟨⟨(R u68 Z602 68),Z5247,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1606,(R Z6488 u92 92),Z1606,Z1606⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R (R Z7694 u94 94) u98 98) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3810⟩,⟨⟨Z758,Z5656,Z758,Z758⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R Z6958 u24 24) u88 88),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,Z3124,Z4206⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4836,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1083,(R (R Z6114 u24 24) u88 88),Z1083,Z1083⟩,⟨(R u102 Z2394 102),Z7289,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3327⟩,⟨⟨(R u65 Z440 65),(R (R Z5084 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R (R Z6350 u24 24) u88 88),Z1382,Z1382⟩,⟨(R u113 Z2727 113),(R (R (R (R Z7519 u24 24) u88 88) u94 94) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3617⟩,⟨⟨(R u79 Z660 79),Z5312,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6547 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2955 113),(R Z7768 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3860⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5730,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2141,(R (R Z7087 u24 24) u88 88),Z2141,Z2141⟩,Z3186,Z4270⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25707 ok25707)
