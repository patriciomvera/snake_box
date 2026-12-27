import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s28625 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 1319055) (lf 7896125281440327368728) (lf 1319055) (lf 1319055)) (node (lf 8486466157489772093634) (lf 9298239994716249522262) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1080992019110461640) (lf 7231952432688632627242) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 900803498022609030) (lf 3457393) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3959808043) (lf 8265060165114212745244) (lf 3959808043) (lf 3959808043)) (node (lf 12322920488879339945998) (lf 1099000915765919782) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 134153707094086) (lf 16309182643) (lf 16309182643))) (node (node (lf 88520417976457) (lf 6641530507245635469328) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416622741) (lf 8855355988668131672116) (lf 12416622741) (lf 12416622741)) (node (lf 15101141145) (lf 6789032397843495747592) (lf 15101141145) (lf 15101141145)) (lf 16846315739)) (node (node (lf 10330320810210796666888) (lf 6862891440528599253016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16845856939) (lf 8043699256020504772672) (lf 16845856939) (lf 16845856939)) (node (lf 12987084341976450695200) (lf 7305739392490930634764) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 3293511) (lf 1409359877) (lf 1409359877)) (node (lf 6509830173) (lf 9150566928849641881624) (lf 6509830173) (lf 6509830173)) (node (lf 15638012101) (lf 1004393985495842824) (lf 15638012101) (lf 15638012101)) (node (lf 8389501035) (lf 101167015591986) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624500363) (lf 3219847) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 9298275991627431346204) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 11946156082) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028021) (lf 1099005860212736104) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013723795) (lf 6715425569931664982032) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 9150593965840568942644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 747672312182259720) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16980599005)) (node (node (lf 6789122479188201341064) (lf 8264925054926368129048) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138550948823196) (lf 7600977402648716738632) (lf 138550948823196) (lf 138550948823196)) (node (lf 1925351) (lf 127552744914956) (lf 1925351) (lf 1925351)) (lf 3277077))) (node (node (node (lf 2617319431) (lf 3293523) (lf 2617319431) (lf 2617319431)) (node (lf 15101075617) (lf 7379508363183486566428) (lf 15101075617) (lf 15101075617)) (node (lf 120410282221707) (lf 1004410478438940684) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194319) (lf 882806689282687032) (lf 16175194319) (lf 16175194319))) (node (node (lf 112710479093893) (lf 918820090991108124) (lf 112710479093893) (lf 112710479093893)) (node (lf 16107700398) (lf 9150512897748741242926) (lf 16107700398) (lf 16107700398)) (node (lf 16443482309) (lf 14966882372) (lf 16443482309) (lf 16443482309)) (lf 16577880247)) (node (node (lf 10268876947) (lf 8264961079325340647440) (lf 10268876947) (lf 10268876947)) (node (lf 4362543157) (lf 9150485880549023481910) (lf 4362543157) (lf 4362543157)) (node (lf 12839492372788972978204) (lf 9002839845076273135624) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 2056431)) (node (node (lf 1286173) (lf 7379517368183718068248) (lf 1286173) (lf 1286173)) (node (lf 1581217) (lf 8855446071655795523656) (lf 1581217) (lf 1581217)) (node (lf 1892455) (lf 7305793440084505690132) (lf 1892455) (lf 1892455)) (lf 3408159))) (node (node (node (lf 1677795335) (lf 3473761) (lf 1677795335) (lf 1677795335)) (node (lf 100617059360903) (lf 7379562406379015110684) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 14966489108) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194345) (lf 1044936275868319800) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745239183) (lf 1135019264605519907) (lf 11745239183) (lf 11745239183)) (node (lf 1482805) (lf 7379562419573154644020) (lf 1482805) (lf 1482805)) (node (lf 1761481) (lf 14093639762) (lf 1761481) (lf 1761481)) (lf 13872528070710125199416)) (node (node (lf 10268893319) (lf 8855355968876922372112) (lf 10268893319) (lf 10268893319)) (node (lf 106115288703129) (lf 9298077849736501100602) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980353229) (lf 9003056017858387312648) (lf 16980353229) (lf 16980353229)) (lf 8658034753)) (node (node (lf 14832378013) (lf 7527136356769936703512) (lf 14832378013) (lf 14832378013)) (node (lf 11953940561512599404548) (lf 8855446073854818779212) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8121032807) (lf 7231952430489609371686) (lf 8121032807) (lf 8121032807)) (lf 3440943)))) (node (node (node (node (lf 286739) (lf 3473729) (lf 286739) (lf 286739)) (node (lf 1269903) (lf 9150503878454858579992) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 9150666047623862812768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 8560118005998136262698) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3178869) (lf 2885787659) (lf 2885787659)) (node (lf 102266259726474) (lf 7896134290838605381660) (lf 102266259726474) (lf 102266259726474)) (node (lf 999912930287337614) (lf 1004410480452206634) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867061) (lf 13556875338) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 720655664502898824) (lf 7379400270195359711248) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443154581) (lf 8265069185507607035956) (lf 16443154581) (lf 16443154581)) (node (lf 51133398278219) (lf 8117197971152999383048) (lf 51133398278219) (lf 51133398278219)) (lf 16846119099)) (node (node (lf 10330428900450345582600) (lf 7600761203478323494936) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12953542837) (lf 9298077853035035983936) (lf 12953542837) (lf 12953542837)) (node (lf 1153045214564941984) (lf 8560117989505461846028) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293443))) (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (node (lf 4362346513) (lf 9298167903037351002136) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 1004410478170505224) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 882803390747803698) (lf 8389501005) (lf 8389501005))) (node (node (lf 15944059559941) (lf 3441021) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040452267) (lf 8264952088618760306734) (lf 16040452267) (lf 16040452267)) (node (lf 1728661) (lf 1099000916571226162) (lf 1728661) (lf 1728661)) (lf 16980549861)) (node (node (lf 14161436819) (lf 7527082309176361648144) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 9298276004821570879540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817037) (lf 93467615510536) (lf 53332555817037) (lf 53332555817037)) (lf 1056887)) (node (node (lf 6107389979) (lf 6715425574329711493144) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 8855355999663247949896) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 9003056020057410568204) (lf 1876069) (lf 1876069)) (lf 3408153))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 15369412741) (lf 8043591149838238384156) (lf 15369412741) (lf 15369412741)) (node (lf 8043708269824413548682) (lf 14966423564) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 891813888537444408) (lf 16040911055) (lf 16040911055))) (node (node (lf 918820095354028164) (lf 1008905279020367907) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1466419) (lf 9298276001523035996206) (lf 1466419) (lf 1466419)) (node (lf 65426781003847) (lf 1004413780866187334) (lf 65426781003847) (lf 65426781003847)) (lf 9150697582724241866934)) (node (node (lf 99516071190661) (lf 7600896307069098344464) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639541) (lf 9150503894947532996662) (lf 8120639541) (lf 8120639541)) (node (lf 123709890977949) (lf 882780301003620360) (lf 123709890977949) (lf 123709890977949)) (lf 2023647)) (node (node (lf 51129237020685) (lf 8855256894083166552088) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 9298239987019668127816) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 108861583835156) (lf 7047274535) (lf 7047274535)) (lf 3522847))) (node (node (node (lf 4899086345) (lf 3162467) (lf 4899086345) (lf 4899086345)) (node (lf 126455515504774) (lf 8265006121918684200988) (lf 126455515504774) (lf 126455515504774)) (node (lf 121509793849485) (lf 1099000914557960212) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255348851) (lf 9002902928456405270596) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745222791) (lf 6862873421732043227152) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 9150449850652492824628) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711950551) (lf 15570108511) (lf 16711950551) (lf 16711950551)) (lf 16712114361)) (node (node (lf 14429642899) (lf 8265105194513416765456) (lf 14429642899) (lf 14429642899)) (node (lf 1116998273120780468) (lf 9298167921729048674362) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1826911) (lf 81373255860236) (lf 1826911) (lf 1826911)) (lf 17249050873)) (node (node (lf 8117288054694580748428) (lf 8265006119719660945432) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369609413) (lf 9298239989218691383372) (lf 15369609413) (lf 15369609413)) (node (lf 8121098345) (lf 828753598149492774) (lf 8121098345) (lf 8121098345)) (lf 3309875)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 1564823) (lf 9150512885654113337368) (lf 1564823) (lf 1564823)) (node (lf 57729259986953) (lf 122604673818632) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 107763548586026) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 1053944579064422538) (lf 8265105201110486532124) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1728595) (lf 1004418177033715754) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798452) (lf 127558113624156) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3422740499) (lf 8264843985735028801552) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 8265105214304626065460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 6789068426640514777096) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 70926889558125)) (node (node (lf 12416393367) (lf 9150287705672744402968) (lf 12416393367) (lf 12416393367)) (node (lf 16980074677) (lf 9150548936441364922432) (lf 16980074677) (lf 16980074677)) (node (lf 843843) (lf 107761535320076) (lf 843843) (lf 843843)) (lf 3326221))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 10805813393) (lf 6641611578635998052380) (lf 10805813393) (lf 10805813393)) (node (lf 99739700883462732043010058) (lf 9127583752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211047) (lf 11946262578) (lf 7584211047) (lf 7584211047))) (node (node (lf 5167620109) (lf 3359103) (lf 5167620109) (lf 5167620109)) (node (lf 131403384971431) (lf 9297996778346138517550) (lf 131403384971431) (lf 131403384971431)) (node (lf 14161584277) (lf 12348547128) (lf 14161584277) (lf 14161584277)) (lf 2023543)) (node (node (lf 29139004497941) (lf 8264952072126085890064) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 7527136373262611120182) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398229021) (lf 97865662087176) (lf 51133398229021) (lf 51133398229021)) (lf 974959)) (node (node (lf 12550643867) (lf 7527082313574408159256) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 9150512912042392404040) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 93468420816916) (lf 7852630117) (lf 7852630117)) (lf 3522841))) (node (node (node (lf 11208351879) (lf 3490139) (lf 11208351879) (lf 11208351879)) (node (lf 15302295684) (lf 9297969746852769595420) (lf 15302295684) (lf 15302295684)) (node (lf 1679437) (lf 1004393986301149204) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 115461069619256) (lf 1974385) (lf 1974385))) (node (node (lf 1140973575) (lf 1008916274136809507) (lf 1140973575) (lf 1140973575)) (node (lf 102816619602099) (lf 9150404814656219037748) (lf 102816619602099) (lf 102816619602099)) (node (lf 12618104422856248573974) (lf 1004423676470984774) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 66528440295481)) (node (node (lf 12147990677) (lf 8265006115321614434320) (lf 12147990677) (lf 12147990677)) (node (lf 66524816023577) (lf 9298276005921082507318) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766861) (lf 891787500258377736) (lf 139103053766861) (lf 139103053766861)) (lf 9445859000902036996286)) (node (node (lf 10537361557) (lf 7379535382582227583000) (lf 10537361557) (lf 10537361557)) (node (lf 1630403) (lf 9150512914241415659596) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 134150351650836) (lf 15638257863) (lf 15638257863)) (lf 3522857))) (node (node (node (lf 110510650499207) (lf 3211625) (lf 110510650499207) (lf 110510650499207)) (node (lf 7046897703) (lf 8043681221830785957916) (lf 7046897703) (lf 7046897703)) (node (lf 112713499443340) (lf 1004410480183771174) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577896691) (lf 13154222148) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 7600743184681767469072) (lf 1187857) (lf 1187857)) (node (lf 1482931) (lf 8265042163909842763828) (lf 1482931) (lf 1482931)) (node (lf 16711868569) (lf 1826924) (lf 16711868569) (lf 16711868569)) (lf 2056315)) (node (node (lf 7896026202252887867526) (lf 8855446040869469945872) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11584834533905444192282) (lf 7527172407557188288576) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 778319) (lf 91268860657676) (lf 778319) (lf 778319)) (lf 17249018097)) (node (node (lf 516129) (lf 7527172385566955733016) (lf 516129) (lf 516129)) (node (lf 47834058006599) (lf 9298167932724164952142) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803303) (lf 127554489745446) (lf 136905372803303) (lf 136905372803303)) (lf 3473719)))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 8191210140627507527822) (lf 9150548914451132366872) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13490512069) (lf 1826879) (lf 13490512069) (lf 13490512069)) (node (lf 16846250155) (lf 127554758180906) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 164933992267788) (lf 9150593952646429409308) (lf 164933992267788) (lf 164933992267788)) (node (lf 12470512453668770955282) (lf 1004403883919212594) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905641320629) (lf 134155988795496) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659219) (lf 6641611572038928285712) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 8855419039062914973748) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 8559955857719852957704) (lf 121510733373595) (lf 121510733373595)) (lf 14020102025499227619436)) (node (node (lf 12416393365) (lf 7084333434206809341976) (lf 12416393365) (lf 12416393365)) (node (lf 16980025501) (lf 9150593972437638709312) (lf 16980025501) (lf 16980025501)) (node (lf 1892581) (lf 8560181039900245147660) (lf 1892581) (lf 1892581)) (lf 3457297))) (node (node (node (lf 1220741) (lf 3490127) (lf 1220741) (lf 1220741)) (node (lf 12953329817) (lf 9150368772665060474908) (lf 12953329817) (lf 12953329817)) (node (lf 120410416455883) (lf 1099000913752653832) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449731119) (lf 7453367412465659838520) (lf 7449731119) (lf 7449731119))) (node (node (lf 112710479093899) (lf 3506559) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174817455) (lf 9150485876150976970798) (lf 16174817455) (lf 16174817455)) (node (lf 1810581) (lf 1099000916973879352) (lf 1810581) (lf 1810581)) (lf 16712130791)) (node (node (lf 10182836931262867980292) (lf 7084369458605781860368) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023607) (lf 9298023804341949300790) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 101164197019656) (lf 68725987057693) (lf 68725987057693)) (lf 2105583)) (node (node (lf 12550627467) (lf 9150395792063801491480) (lf 12550627467) (lf 12550627467)) (node (lf 1441222253865320504) (lf 9298122893429356281928) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15638241477) (lf 7231952420594004721684) (lf 15638241477) (lf 15638241477)) (lf 3473693))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 3691307015) (lf 8264961085922410414108) (lf 3691307015) (lf 3691307015)) (node (lf 51132458688525) (lf 1004410478975811604) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657386792662171752) (lf 134152767569976) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5301723143) (lf 1008918473160097827) (lf 5301723143) (lf 5301723143)) (node (lf 837769598330101906) (lf 8264979113515059462196) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14430036119) (lf 14966931530) (lf 14430036119) (lf 14430036119)) (lf 113643749955258445950943288)) (node (node (lf 5838675991) (lf 9150485859658302554128) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297269) (lf 8855337977568157040698) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304989) (lf 9127690248) (lf 15101304989) (lf 15101304989)) (lf 8658067553)) (node (node (lf 14832345243) (lf 8855274908481676066840) (lf 14832345243) (lf 14832345243)) (node (lf 11953940561512800755778) (lf 8265123241897275113548) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577781959) (lf 93469628776486) (lf 16577781959) (lf 16577781959)) (lf 3506477))) (node (node (node (lf 684626317392527492) (lf 3285391) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 162734700544008) (lf 9298059818845317169180) (lf 162734700544008) (lf 162734700544008)) (node (lf 1695823) (lf 14966636582) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 9003056050843736145988) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784712) (lf 8855121781696298680336) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16443154611) (lf 7600977391653600460852) (lf 16443154611) (lf 16443154611)) (node (lf 2040009) (lf 1099000918718709842) (lf 2040009) (lf 2040009)) (lf 16980599027)) (node (node (lf 18143619751945) (lf 9298275985030361579536) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824107) (lf 9150485886046581620800) (lf 12550824107) (lf 12550824107)) (node (lf 1827023) (lf 6789203536828359393292) (lf 1827023) (lf 1827023)) (lf 17248952513)) (node (node (lf 516111) (lf 8855337958876459368472) (lf 516111) (lf 516111)) (node (lf 127007486189767) (lf 8265123247394833252438) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789388489) (lf 1098969576329019430) (lf 132506789388489) (lf 132506789388489)) (lf 3440955))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 155653) (lf 155653)) (node (lf 1564833) (lf 8043699234030272217112) (lf 1564833) (lf 1564833)) (node (lf 7896134315035445444742) (lf 8855446081551400173658) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129425608) (lf 7305739408983605051434) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 900803498022609028) (lf 3482023) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3959775243) (lf 8855355975473992138780) (lf 3959775243) (lf 3959775243)) (node (lf 12322920488879339913230) (lf 1004400584847409194) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007157) (lf 1044943972449714246) (lf 2007157) (lf 2007157))) (node (node (lf 9731940489) (lf 6715317483540607893520) (lf 9731940489) (lf 9731940489)) (node (lf 16443187381) (lf 9150503893848021368884) (lf 16443187381) (lf 16443187381)) (node (lf 16711753881) (lf 7231754255613330292744) (lf 16711753881) (lf 16711753881)) (lf 16846315707)) (node (node (lf 10330428900450345598996) (lf 7084252369413516525592) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 102816351084699) (lf 8265060184905422045248) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 7453313345080875483148) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 3424585) (lf 4630585349) (lf 4630585349)) (node (lf 2214797329) (lf 9298140881439586730008) (lf 2214797329) (lf 2214797329)) (node (lf 13490495625) (lf 1004396184519131144) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930637) (lf 7748461271151486107698) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 6862999539014284247086) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810643) (lf 14966734898) (lf 1810643) (lf 1810643)) (lf 16712114405)) (node (node (lf 14161207443) (lf 6862999522521609830416) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 9298167918430513791028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 6789167505832317108232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249050845)) (node (node (lf 1269787) (lf 8855220865286147522584) (lf 1269787) (lf 1269787)) (node (lf 138551351476380) (lf 7896125307828606435400) (lf 138551351476380) (lf 138551351476380)) (node (lf 1990887) (lf 9396125708) (lf 1990887) (lf 1990887)) (lf 3293461))) (node (node (node (lf 4764803079) (lf 3342675) (lf 4764803079) (lf 4764803079)) (node (lf 319523) (lf 7527082315773431414812) (lf 319523) (lf 319523)) (node (lf 120410416439435) (lf 1004411577950584844) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194287) (lf 9002893914660080746552) (lf 16175194287) (lf 16175194287))) (node (node (lf 702640716170477700) (lf 918820090991370268) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16107552912) (lf 9298140893534214635566) (lf 16107552912) (lf 16107552912)) (node (lf 16443285653) (lf 1004418178778546244) (lf 16443285653) (lf 16443285653)) (lf 16577781975)) (node (node (lf 10537312403) (lf 9150404794865009737744) (lf 10537312403) (lf 10537312403)) (node (lf 35737953542169) (lf 9298059833138968330294) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305051) (lf 7305793433487435923464) (lf 15101305051) (lf 15101305051)) (lf 2056415)) (node (node (lf 15944730714125) (lf 7527091320773662916632) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105537) (lf 9150593976835685220424) (lf 2105537) (lf 2105537)) (node (lf 7449944167) (lf 107762072190996) (lf 7449944167) (lf 7449944167)) (lf 3440927))) (node (node (node (lf 1140924421) (lf 3490145) (lf 1140924421) (lf 1140924421)) (node (lf 127005875364007) (lf 7527136358968959959068) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625468941) (lf 1004418175557320724) (lf 59929625468941) (lf 59929625468941)) (node (lf 17248952553) (lf 1098979471933669432) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892722831) (lf 5756068777307456864272) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579221) (lf 7527136372163099492404) (lf 31339638579221) (lf 31339638579221)) (node (lf 2040023) (lf 14966997074) (lf 2040023) (lf 2040023)) (lf 16712130805)) (node (node (lf 12282175639) (lf 9150503874056812068880) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184565) (lf 9150512904345811009594) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832738461) (lf 1098953083654602760) (lf 14832738461) (lf 14832738461)) (lf 8657969249)) (node (node (lf 10537312397) (lf 7600923333064909127704) (lf 10537312397) (lf 10537312397)) (node (lf 13758963909) (lf 9150593979034708475980) (lf 13758963909) (lf 13758963909)) (node (lf 7047274569) (lf 7305739406784581795878) (lf 7047274569) (lf 7047274569)) (lf 3457327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 9298077831044803428376) (lf 1564827) (lf 1564827)) (node (lf 1646665) (lf 9298240000213807661152) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 828755797172748330) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033271307) (lf 3277173) (lf 5033271307) (lf 5033271307)) (node (lf 128655344124075) (lf 9150512887853136592924) (lf 128655344124075) (lf 128655344124075)) (node (lf 1071978770998050958) (lf 1004411579963850794) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250681444) (lf 127557442535506) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1204243) (lf 7526974222785304559632) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 8855364995867386429492) (lf 1499191) (lf 1499191)) (node (lf 67626206978131) (lf 8559919828922833928200) (lf 67626206978131) (lf 67626206978131)) (lf 9298289549712696230074)) (node (node (lf 84122774184073) (lf 8043483061248158040088) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953542813) (lf 8855365002464456196160) (lf 12953542813) (lf 12953542813)) (node (lf 843877) (lf 828739304498331660) (lf 843877) (lf 843877)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 3260747) (lf 9463472261) (lf 9463472261)) (node (lf 6509830161) (lf 9150666008041444212760) (lf 6509830161) (lf 6509830161)) (node (lf 50033081294923) (lf 1004411577682149384) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623630630988) (lf 108863597101106) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1946296333) (lf 3473789) (lf 1946296333) (lf 1946296333)) (node (lf 11745419407) (lf 9150395804158429397038) (lf 11745419407) (lf 11745419407)) (node (lf 14832787653) (lf 1004410481391730744) (lf 14832787653) (lf 14832787653)) (lf 139104664461493)) (node (node (lf 7748434236364146507923) (lf 7600869285471334072336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 8043618185729653817398) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 8560054936911655288840) (lf 68725987057755) (lf 68725987057755)) (lf 1056879)) (node (node (lf 85232590957988797898440714) (lf 6862999526919656341528) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516143) (lf 9150503904843137646664) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 91269397528596) (lf 7315726437) (lf 7315726437)) (lf 3424537))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (node (lf 1474692) (lf 8264952078723155656732) (lf 1474692) (lf 1474692)) (node (lf 8634004080183119200394) (lf 1004418175020449804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911023) (lf 111063023042616) (lf 16040911023) (lf 16040911023))) (node (node (lf 918820095555379332) (lf 1008905279020490804) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 32439284441139) (lf 7084369478396991160372) (lf 32439284441139) (lf 32439284441139)) (node (lf 47834326425623) (lf 13288333382) (lf 47834326425623) (lf 47834326425623)) (lf 2039929)) (node (node (lf 10268876933) (lf 8043618164838932889616) (lf 10268876933) (lf 10268876933)) (node (lf 66524279119897) (lf 8265105215404137693238) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853197) (lf 9002893888271801679880) (lf 14832853197) (lf 14832853197)) (lf 2023615)) (node (node (lf 10477894764999764770828) (lf 9150404799263056248856) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 614467) (lf 9298276015816687157320) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 8560181044298291658772) (lf 6912794663) (lf 6912794663)) (lf 3162407))) (node (node (node (lf 4899151881) (lf 3260771) (lf 4899151881) (lf 4899151881)) (node (lf 126456052375686) (lf 8855301932278463594524) (lf 126456052375686) (lf 126456052375686)) (node (lf 121509793800333) (lf 1004396186532397094) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679251) (lf 111063828348996) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 7084234350616960499728) (lf 13892706439) (lf 13892706439)) (node (lf 12416622771) (lf 7527172400960118521908) (lf 12416622771) (lf 12416622771)) (node (lf 15101255833) (lf 15571083368) (lf 15101255833) (lf 15101255833)) (lf 17249018089)) (node (node (lf 12282159239) (lf 9298122862643030704144) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780440) (lf 9150666026733141884986) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 794719) (lf 8559955859918876213260) (lf 794719) (lf 794719)) (lf 17249050865)) (node (node (lf 270363) (lf 8855301930079440338968) (lf 270363) (lf 270363)) (node (lf 13758931077) (lf 9298276018015710412876) (lf 13758931077) (lf 13758931077)) (node (lf 7584161865) (lf 107763280150566) (lf 7584161865) (lf 7584161865)) (lf 3326259)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 1826967) (lf 9298086838244058185752) (lf 1826967) (lf 1826967)) (node (lf 57729259970569) (lf 122606687084582) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 8560172049193664806954) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3408249) (lf 10403029131) (lf 10403029131)) (node (lf 7315218445) (lf 8855401011470265925660) (lf 7315218445) (lf 7315218445)) (node (lf 12470512453668972421186) (lf 1004423674591936554) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250566708) (lf 14764834908) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3422773267) (lf 8855139796094808195088) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957927) (lf 8855401024664405458996) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 7231790284410349322248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 70926889558109)) (node (node (lf 88520954912905) (lf 9297861658262689251352) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953493661) (lf 8855419045659984740416) (lf 12953493661) (lf 12953493661)) (node (lf 843811) (lf 8560172032700990390284) (lf 843811) (lf 843811)) (lf 3375377))) (node (node (node (lf 10000375941) (lf 3359055) (lf 10000375941) (lf 10000375941)) (node (lf 12953329821) (lf 6862972507520915324956) (lf 12953329821) (lf 12953329821)) (node (lf 99740291179273090748661770) (lf 14966390792) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 134152364916786) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384971407) (lf 9150449847353957941294) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443400341) (lf 14966784056) (lf 16443400341) (lf 16443400341)) (lf 8121147479)) (node (node (lf 10182728842672787832836) (lf 8855247882485865283600) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136309) (lf 8265006136212335362102) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 8560090965708674318344) (lf 68725718605853) (lf 68725718605853)) (lf 115457138689183988937637950)) (node (node (lf 14698127515) (lf 8043591147639215128600) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 9298086864632337252424) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 8560054943508725055508) (lf 7315693637) (lf 7315693637)) (lf 3326235))) (node (node (node (lf 13355835527) (lf 3178845) (lf 13355835527) (lf 13355835527)) (node (lf 15302295684) (lf 7084369465202851627036) (lf 15302295684) (lf 15302295684)) (node (lf 59928551710789) (lf 1004396185324437524) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946281) (lf 120958627840056) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154255887) (lf 1080973869248479267) (lf 3154255887) (lf 3154255887)) (node (lf 100617462112403) (lf 7379535397975390371892) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038389123694614) (lf 122608834936902) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 70926621122617)) (node (node (lf 6641530511650192507012) (lf 9150449830861283524624) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639513) (lf 9150449853951027707962) (lf 8120639513) (lf 8120639513)) (node (lf 121510733389981) (lf 9002902895471056437256) (lf 121510733389981) (lf 121510733389981)) (lf 2105473)) (node (node (lf 121506572230805) (lf 7527109335172172431384) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 8043744298613848326220) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1044916484659019796) (lf 15638257831) (lf 15638257831)) (lf 3375405))) (node (node (node (lf 84122371432581) (lf 3244397) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046750217) (lf 8265042150715703230492) (lf 7046750217) (lf 7046750217)) (node (lf 120960038027404) (lf 1004411579695415334) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846332147) (lf 134153572876356) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035172900632860393480) (lf 7895891089861657165840) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12148170901) (lf 8855337974269622157364) (lf 12148170901) (lf 12148170901)) (node (lf 1843401) (lf 16375513183) (lf 1843401) (lf 1843401)) (lf 8389615707)) (node (node (lf 1253401) (lf 9150593946049359642640) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909034) (lf 8043681241621995257920) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843423) (lf 8560036924712169029644) (lf 1843423) (lf 1843423)) (lf 17249018081)) (node (node (lf 221207) (lf 7600959361861928157208) (lf 221207) (lf 221207)) (node (lf 47834057990151) (lf 9150666037728258162766) (lf 47834057990151) (lf 47834057990151)) (node (lf 132506789404873) (lf 11140956198) (lf 132506789404873) (lf 132506789404873)) (lf 3506487)))) (node (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 2214830105) (lf 9298122867041077215256) (lf 2214830105) (lf 2214830105)) (node (lf 128106595147973) (lf 14966161471) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 134151828045866) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 20133543948) (lf 9298167905236374257692) (lf 20133543948) (lf 20133543948)) (node (lf 14698602707) (lf 1004410480989077554) (lf 14698602707) (lf 14698602707)) (node (lf 139104664576181) (lf 16375513196) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10403094675) (lf 6715398548333900709904) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 9150566944242804670516) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 6272640657369000624136) (lf 138003407855819) (lf 138003407855819)) (lf 14020102025499227619420)) (node (node (lf 10805780617) (lf 7379481339386699038744) (lf 10805780617) (lf 10805780617)) (node (lf 105565599989916) (lf 9150666030031676768320) (lf 105565599989916) (lf 105565599989916)) (node (lf 1925349) (lf 111060070252556) (lf 1925349) (lf 1925349)) (lf 3490065))) (node (node (node (lf 1613957) (lf 3162451) (lf 1613957) (lf 1613957)) (node (lf 15100813465) (lf 9297942725255005323292) (lf 15100813465) (lf 15100813465)) (node (lf 129206509478091) (lf 1004393985764278284) (lf 129206509478091) (lf 129206509478091)) (node (lf 110620845065368920025317422) (lf 107764488110136) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321394720901) (lf 1008885487810928656) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174669969) (lf 9298059828740921819182) (lf 16174669969) (lf 16174669969)) (node (lf 2007237) (lf 1004411581708681284) (lf 2007237) (lf 2007237)) (lf 16712130775)) (node (node (lf 10182836931263069331460) (lf 7379517363785671557136) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3825655833) (lf 7527172402059630149686) (lf 3825655833) (lf 3825655833)) (node (lf 68725718491165) (lf 8117396129536604045320) (lf 68725718491165) (lf 68725718491165)) (lf 2105567)) (node (node (lf 14698111115) (lf 9297969744653746339864) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 8265123239698251857992) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908965) (lf 101165002326036) (lf 1908965) (lf 1908965)) (lf 3490077))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (node (lf 6912663591) (lf 9150404801462079504412) (lf 6912663591) (lf 6912663591)) (node (lf 59928551710733) (lf 1004411578487455764) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723052) (lf 945857084065988664) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5301985295) (lf 1080976068271767587) (lf 5301985295) (lf 5301985295)) (node (lf 1089971177462849682) (lf 8855274923874838855732) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 135804116066455) (lf 1004418179181199434) (lf 135804116066455) (lf 135804116066455)) (lf 13872528070710259515448)) (node (node (lf 5838659603) (lf 9298059812248247402512) (lf 5838659603) (lf 5838659603)) (node (lf 106115288719513) (lf 9298059835337991585850) (lf 106115288719513) (lf 106115288719513)) (node (lf 139103322218701) (lf 134149546344456) (lf 139103322218701) (lf 139103322218701)) (lf 8658067521)) (node (node (lf 10805813397) (lf 9150422813661565763608) (lf 10805813397) (lf 10805813397)) (node (lf 11953832472922519257092) (lf 8855419052257054507084) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577781927) (lf 8560054953404329705510) (lf 16577781927) (lf 16577781927)) (lf 3522861))) (node (node (node (lf 7379382255801213173892) (lf 3375473) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1333122668064718856) (lf 7600977378459460927516) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 61028197556295) (lf 1004418176765280294) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 1098986069003436100) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971768328) (lf 9150269686876188377104) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1515701) (lf 7896125296833490157620) (lf 1515701) (lf 1515701)) (node (lf 1646745) (lf 134155384815724) (lf 1646745) (lf 1646745)) (lf 16980599019)) (node (node (lf 31338296188949) (lf 6420169582758764707864) (lf 31338296188949) (lf 31338296188949)) (node (lf 12550824091) (lf 9298059838636526469184) (lf 12550824091) (lf 12550824091)) (node (lf 1843297) (lf 97865930522636) (lf 1843297) (lf 1843297)) (lf 17248821441)) (node (node (lf 86441664369572614215221262) (lf 9150485864056349065240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113812943986823) (lf 9298140915524447191126) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835899593) (lf 6789203553321033809962) (lf 136904835899593) (lf 136904835899593)) (lf 3473723))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 155655) (lf 155655)) (node (lf 1826977) (lf 8265060162915189489688) (lf 1826977) (lf 1826977)) (node (lf 8486430125394151096454) (lf 9150593986731289870426) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621465800) (lf 7453313361573549899818) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1138699) (lf 3506545) (lf 1138699) (lf 1138699)) (node (lf 7181131819) (lf 9150503880653881835548) (lf 7181131819) (lf 7181131819)) (node (lf 113813078204559) (lf 828755794152849450) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 9003056051943247773766) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10805715085) (lf 6862891436130552741904) (lf 10805715085) (lf 10805715085)) (node (lf 1482901) (lf 9298077846437966217268) (lf 1482901) (lf 1482901)) (node (lf 1117015867253129368) (lf 7305541231908302716936) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16846250203)) (node (node (lf 10330428896601853558792) (lf 7379400274593406222360) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109995) (lf 8855355995265201438784) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585337444088922144) (lf 101164465455116) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3227907))) (node (node (node (lf 1409392645) (lf 3490121) (lf 1409392645) (lf 1409392645)) (node (lf 4362346521) (lf 8855446045267516456984) (lf 4362346521) (lf 4362346521)) (node (lf 15638012041) (lf 1004400582565707784) (lf 15638012041) (lf 15638012041)) (node (lf 8389533805) (lf 828760195219259442) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 7527082325669036064814) (lf 11745452199) (lf 11745452199)) (node (lf 1728709) (lf 1004418177570586674) (lf 1728709) (lf 1728709)) (lf 136905641205941)) (node (node (lf 12013756563) (lf 7084360451406527102992) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 9150666023434607001652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 7231889363602151653384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1153060609606975708)) (node (node (lf 3959660571) (lf 9150368770466037219352) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 8043699260418551283784) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 134149814779916) (lf 1990891) (lf 1990891)) (lf 3326229))) (node (node (node (lf 4764852231) (lf 3359063) (lf 4764852231) (lf 4764852231)) (node (lf 352291) (lf 7600869292068403839004) (lf 352291) (lf 352291)) (node (lf 129207314768011) (lf 1004413776973873164) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943823) (lf 108863999754296) (lf 16040943823) (lf 16040943823))) (node (node (lf 918813498284261508) (lf 927840484519739427) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131954281660560) (lf 9150593962542034059310) (lf 131954281660560) (lf 131954281660560)) (node (lf 1098999269451923604) (lf 122608700719172) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 16577781943)) (node (node (lf 86321931657349) (lf 9297978747454954586128) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023605) (lf 8265060179407863906358) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709890977997) (lf 107761266884616) (lf 123709890977997) (lf 123709890977997)) (lf 2056383)) (node (node (lf 18143888187405) (lf 7600878297068635340824) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248559265) (lf 9298167929425630068808) (lf 17248559265) (lf 17248559265)) (node (lf 7986815079) (lf 8560172037099036901396) (lf 7986815079) (lf 7986815079)) (lf 3473695))) (node (node (node (lf 1677860873) (lf 3514795) (lf 1677860873) (lf 1677860873)) (node (lf 100067236438150) (lf 7600923335263932383260) (lf 100067236438150) (lf 100067236438150)) (node (lf 12249124504285601153036) (lf 1004423673115541524) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 140753663541480) (lf 108864805060676) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222795) (lf 6641512492847125954576) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864371) (lf 8265006135112823734324) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761433) (lf 14764728412) (lf 1761433) (lf 1761433)) (lf 16712130793)) (node (node (lf 14429659287) (lf 9298077826646756917264) (lf 14429659287) (lf 14429659287)) (node (lf 136902151184537) (lf 9150566947541339553850) (lf 136902151184537) (lf 136902151184537)) (node (lf 16980353181) (lf 6567707499954620760076) (lf 16980353181) (lf 16980353181)) (lf 8657969217)) (node (node (lf 121506572181645) (lf 7896071238244798824472) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840344261) (lf 9298167931624653324364) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121032805) (lf 101166210285606) (lf 8121032805) (lf 8121032805)) (lf 3506479)))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 1826971) (lf 8265069170114444247064) (lf 1826971) (lf 1826971)) (node (lf 57729259987013) (lf 9298276029010826690656) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742795) (lf 9002839863767970807850) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885804043) (lf 3309941) (lf 2885804043) (lf 2885804043)) (node (lf 128654538793098) (lf 9298086840443081441308) (lf 128654538793098) (lf 128654538793098)) (node (lf 1071978770998018190) (lf 11409285162) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936103172250681396) (lf 14093746258) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3422724115) (lf 7600761199080276983824) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 9150512901047276126260) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278171) (lf 630578721870413832) (lf 51133398278171) (lf 51133398278171)) (lf 2072701)) (node (node (lf 10268893333) (lf 8264843990133075312664) (lf 10268893333) (lf 10268893333)) (node (lf 16980123835) (lf 9150512907644345892928) (lf 16980123835) (lf 16980123835)) (node (lf 942181) (lf 9002839847275296391180) (lf 942181) (lf 942181)) (lf 3326211))) (node (node (node (lf 10000343173) (lf 3293515) (lf 10000343173) (lf 10000343173)) (node (lf 6510092321) (lf 9298239960631389061144) (lf 6510092321) (lf 6510092321)) (node (lf 58829174300683) (lf 1004413776705437704) (lf 58829174300683) (lf 58829174300683)) (node (lf 1957999) (lf 115460666966066) (lf 1957999) (lf 1957999))) (node (node (lf 42333143965709) (lf 3506557) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040452263) (lf 9150404811357684154414) (lf 16040452263) (lf 16040452263)) (node (lf 16443482323) (lf 1004411580903374904) (lf 16443482323) (lf 16443482323)) (lf 16980549813)) (node (node (lf 1220629) (lf 7896017190651223769104) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 9150422830154240180278) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555816989) (lf 9002776794681489833992) (lf 53332555816989) (lf 53332555816989)) (lf 1007735)) (node (node (lf 10537361555) (lf 7084360455804573614104) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 9298077857433082495048) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 6567806583544469602324) (lf 7852597349) (lf 7852597349)) (lf 3473689))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 1867956) (lf 8855247889082935050268) (lf 1867956) (lf 1867956)) (node (lf 8634058123378647646346) (lf 122604942622732) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040714415) (lf 8560199078488010473528) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 918839882200645667) (lf 1171471) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 7379517383576880857140) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12617996332616565440534) (lf 14966898758) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 66528440393833)) (node (node (lf 12147957909) (lf 8855274904083629555728) (lf 12147957909) (lf 12147957909)) (node (lf 4362543129) (lf 9150593966940080570422) (lf 4362543129) (lf 4362543129)) (node (lf 16980353243) (lf 108860778528776) (lf 16980353243) (lf 16980353243)) (lf 1958111)) (node (node (lf 10478164982626875818004) (lf 9297978751853001097240) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 680003) (lf 8043708269816829296716) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 127553281785876) (lf 16040927463) (lf 16040927463)) (lf 3424553))) (node (node (node (lf 79791760533807327459983364) (lf 3309923) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981531652230) (lf 9150449837458353291292) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120960038027460) (lf 1004400584578973734) (lf 120960038027460) (lf 120960038027460)) (node (lf 7852679219) (lf 120959433146436) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 7379382255796850196496) (lf 13892968591) (lf 13892968591)) (node (lf 12416622771) (lf 7896107282434980642868) (lf 12416622771) (lf 12416622771)) (node (lf 16711868617) (lf 884799) (lf 16711868617) (lf 16711868617)) (lf 16712016057)) (node (node (lf 14429642887) (lf 9150566924451595370512) (lf 14429642887) (lf 14429642887)) (node (lf 1116998273120764056) (lf 9298239979323086733370) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 778331) (lf 6789149493632830849036) (lf 778331) (lf 778331)) (lf 17249050849)) (node (node (lf 270359) (lf 9150449835259330035736) (lf 270359) (lf 270359)) (node (lf 8412634141899923931268) (lf 9298140911126400680014) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121032777) (lf 882796793678037030) (lf 8121032777) (lf 8121032777)) (lf 3359031)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 1564815) (lf 8265105198911463276568) (lf 1564815) (lf 1564815)) (node (lf 1477237857281687560) (lf 122607895044152) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943787) (lf 108863060230186) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3424633) (lf 11476770955) (lf 11476770955)) (node (lf 20133003276) (lf 8855419025868775440412) (lf 20133003276) (lf 20133003276)) (node (lf 12470404365078690807826) (lf 122606955888682) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104933028083) (lf 134155183489116) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570256915) (lf 9150287701274697891856) (lf 5570256915) (lf 5570256915)) (node (lf 101717107859607) (lf 9150548929844295155764) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825607806998102042) (lf 7305577260705321746440) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 68727329366109)) (node (node (lf 10805780629) (lf 6641611576436974796824) (lf 10805780629) (lf 10805780629)) (node (lf 16980123829) (lf 9150566950839874437184) (lf 16980123829) (lf 16980123829)) (node (lf 942187) (lf 882782500026875916) (lf 942187) (lf 942187)) (lf 3408145))) (node (node (node (lf 1155205) (lf 3440975) (lf 1155205) (lf 1155205)) (node (lf 15100813469) (lf 7527055294175667142684) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233316286277107722) (lf 1004418174752014344) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 1044932977333436466) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720907) (lf 3408255) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 7527172397661583638574) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810629) (lf 1004418177973239864) (lf 1810629) (lf 1810629)) (lf 8121147447)) (node (node (lf 10182836931263069331474) (lf 9150395787665754980368) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4362543159) (lf 8855301946572114755638) (lf 4362543159) (lf 4362543159)) (node (lf 68725987057741) (lf 7231952413996934955016) (lf 68725987057741) (lf 68725987057741)) (lf 2105595)) (node (node (lf 12550627475) (lf 8264952076524132401176) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 8043744296414825070664) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 97866467393556) (lf 7852564549) (lf 7852564549)) (lf 3375389))) (node (node (node (lf 11208417415) (lf 3244381) (lf 11208417415) (lf 11208417415)) (node (lf 1368103) (lf 7379517370382741323804) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1004400583371014164) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242088) (lf 127555697705016) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301739535) (lf 1135017065582231587) (lf 5301739535) (lf 5301739535)) (node (lf 133602945179827) (lf 7527109350565335220276) (lf 133602945179827) (lf 133602945179827)) (node (lf 14430134471) (lf 1099000917913403462) (lf 14430134471) (lf 14430134471)) (lf 66528306077753)) (node (node (lf 1237015) (lf 7527172381168909221904) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 7527172404258653405242) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305037) (lf 111059801817096) (lf 15101305037) (lf 15101305037)) (lf 8658067577)) (node (node (lf 10537361549) (lf 8043618169236979400728) (lf 10537361549) (lf 10537361549)) (node (lf 1728707) (lf 8265105227498765598796) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 6789167522324991524902) (lf 16040911047) (lf 16040911047)) (lf 3391789))) (node (node (node (lf 110510650499205) (lf 3309933) (lf 110510650499205) (lf 110510650499205)) (node (lf 7046897673) (lf 8855337961075482624028) (lf 7046897673) (lf 7046897673)) (node (lf 990904631520952460) (lf 1004413778718703654) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662547) (lf 990899677409542212) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224988445433233416) (lf 8043465042451602014224) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16443154611) (lf 9150485879449511854132) (lf 16443154611) (lf 16443154611)) (node (lf 2040033) (lf 16376389748) (lf 2040033) (lf 2040033)) (lf 8389615675)) (node (node (lf 13745439023113) (lf 9298167898639304491024) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104751532957909018) (lf 8265042170506912530496) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827035) (lf 9002758782482003574796) (lf 1827035) (lf 1827035)) (lf 17249018049)) (node (node (lf 221199) (lf 8043681219631762702360) (lf 221199) (lf 221199)) (node (lf 98531217785703672605851654) (lf 9298239990318203011150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 134151559610406) (lf 136904835915977) (lf 136904835915977)) (lf 3359035)))) (node (node (node (node (lf 873778601320824964) (lf 3162439) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 2214830097) (lf 8265123213309972791320) (lf 2214830097) (lf 2214830097)) (node (lf 15638012103) (lf 1004379691844468744) (lf 15638012103) (lf 15638012103)) (node (lf 1126030764498567338) (lf 9003056036550084984874) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11476885643) (lf 3539321) (lf 11476885643) (lf 11476885643)) (node (lf 61026049777679) (lf 9150666010240467468316) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309248211) (lf 1004411580500721714) (lf 16309248211) (lf 16309248211)) (node (lf 139104933028069) (lf 1044956067077619804) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 7527055287578597376016) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 9298140896832749518900) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 6789149491433807593480) (lf 120410684874907) (lf 120410684874907)) (lf 14020102025499227553884)) (node (node (lf 12416458905) (lf 7527055291976643887128) (lf 12416458905) (lf 12416458905)) (node (lf 138551351525556) (lf 9298239982621621616704) (lf 138551351525556) (lf 138551351525556)) (node (lf 1990885) (lf 115458116829196) (lf 1990885) (lf 1990885)) (lf 3522833))) (node (node (node (lf 1105927) (lf 3227987) (lf 1105927) (lf 1105927)) (node (lf 12953329809) (lf 6862999529118679597084) (lf 12953329809) (lf 12953329809)) (node (lf 113813212455051) (lf 1004400582834143244) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194347) (lf 7748515317645549535288) (lf 16175194347) (lf 16175194347))) (node (node (lf 112709673787525) (lf 1080947480969109528) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174817425) (lf 9150503890549486485550) (lf 16174817425) (lf 16174817425)) (node (lf 1613973) (lf 1004413780731969604) (lf 1613973) (lf 1613973)) (lf 16712130743)) (node (node (lf 86321931657363) (lf 7896026197850478526480) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120639543) (lf 8043681236124437119030) (lf 8120639543) (lf 8120639543)) (node (lf 12839492374438441861196) (lf 8560117987306438590472) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 2105535)) (node (node (lf 14698373275) (lf 6863008534118911098904) (lf 14698373275) (lf 14698373275)) (node (lf 1441222253865320480) (lf 8855419050058031251528) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 2007269) (lf 7748461254658811691028) (lf 2007269) (lf 2007269)) (lf 3522845))) (node (node (node (lf 13745036271623) (lf 3408225) (lf 13745036271623) (lf 13745036271623)) (node (lf 56628540137479) (lf 7527109337371195686940) (lf 56628540137479) (lf 56628540137479)) (node (lf 59929625468997) (lf 1004413777510744084) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200723048) (lf 9002956965054864048184) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956875) (lf 1080976068271767619) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376486105234) (lf 9150422829054728552500) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 9076798001593970114710) (lf 122609103372362) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 13872496543863466164280)) (node (node (lf 5838921751) (lf 7600977371862391160848) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184567) (lf 8265060181606887161914) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890863261) (lf 8560280116893024223240) (lf 123709890863261) (lf 123709890863261)) (lf 8658034801)) (node (node (lf 10805813389) (lf 9297996766251510611992) (lf 10805813389) (lf 10805813389)) (node (lf 97926681079912863791333380) (lf 9150566957436944203852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 9002776811174164250662) (lf 15503777959) (lf 15503777959)) (lf 3359023))) (node (node (node (lf 900799099506311300) (lf 3408241) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 162734700691464) (lf 7896125283639350624284) (lf 162734700691464) (lf 162734700691464)) (node (lf 43435743043599) (lf 1004423674323501094) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 127556637229126) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956877) (lf 9297843639466133225488) (lf 9731956877) (lf 9731956877)) (node (lf 12416622741) (lf 8043699249423435006004) (lf 12416622741) (lf 12416622741)) (node (lf 2039961) (lf 6124949611188743929864) (lf 2039961) (lf 2039961)) (lf 16980599003)) (node (node (lf 31337759285257) (lf 6641530511643681980440) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845856947) (lf 7600977398250670227520) (lf 16845856947) (lf 16845856947)) (node (lf 1585337444088922204) (lf 8560090967907697573900) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 9482761497348356702400)) (node (node (lf 1319067) (lf 9298059816646293913624) (lf 1319067) (lf 1319067)) (node (lf 127008023060679) (lf 9150593984532266614870) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 97867943788586) (lf 136905372803273) (lf 136905372803273)) (lf 3506491))))) (node (node (node (node (node (lf 155659) (lf 3440961) (lf 155659) (lf 155659)) (node (lf 1269911) (lf 8855355973274968883224) (lf 1269911) (lf 1269911)) (node (lf 8486466154191170060422) (lf 9298239996915272777818) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621449416) (lf 101166478721066) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1006739467) (lf 3539313) (lf 1006739467) (lf 1006739467)) (node (lf 102816082649227) (lf 9298077833243826683932) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998051014) (lf 1004403883382341674) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867109) (lf 127556905664586) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10805715081) (lf 7084252365015470014480) (lf 10805715081) (lf 10805715081)) (node (lf 2007221) (lf 8043708256622689763380) (lf 2007221) (lf 2007221)) (node (lf 1794139) (lf 76974940848136) (lf 1794139) (lf 1794139)) (lf 16846250171)) (node (node (lf 10330428900450345598984) (lf 7526974227183351070744) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227823600260169882) (lf 9150503900445091135552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248821469) (lf 7748461250260765179916) (lf 17248821469) (lf 17248821469)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (node (lf 6509830169) (lf 9150593950447406153752) (lf 6509830169) (lf 6509830169)) (node (lf 1044945627757707400) (lf 1004403881100640264) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194637) (lf 107764085456946) (lf 7584194637) (lf 7584194637))) (node (node (lf 1140957195) (lf 3416479) (lf 1140957195) (lf 1140957195)) (node (lf 11745452175) (lf 8043591159733843034158) (lf 11745452175) (lf 11745452175)) (node (lf 2007251) (lf 122607492759602) (lf 2007251) (lf 2007251)) (lf 16712114357)) (node (node (lf 14161240211) (lf 7379508356586416799760) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 9298239976024551850036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 7305676339897124077576) (lf 1810525) (lf 1810525)) (lf 1056891)) (node (node (lf 6107144219) (lf 9297942723055982067736) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 8265060189303468556360) (lf 516155) (lf 516155)) (node (lf 1089999768121016514) (lf 990868891083964428) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3375385))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 417827) (lf 7896017197248293535772) (lf 417827) (lf 417827)) (node (lf 8634058124478226456770) (lf 9396019212) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943791) (lf 8560181064089500958776) (lf 16040943791) (lf 16040943791))) (node (node (lf 918820095555379338) (lf 963869282075574307) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16107700368) (lf 9150666020136072118318) (lf 16107700368) (lf 16107700368)) (node (lf 1761367) (lf 1099000917779185732) (lf 1761367) (lf 1761367)) (lf 16577650871)) (node (node (lf 10537345173) (lf 7527109330774125920272) (lf 10537345173) (lf 10537345173)) (node (lf 3825639449) (lf 8855355989767643299894) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218715) (lf 8117450172732132589576) (lf 139103322218715) (lf 139103322218715)) (lf 2023663)) (node (node (lf 51129505521685) (lf 8264961083723387158552) (lf 51129505521685) (lf 51129505521685)) (node (lf 565315) (lf 9150666034429723279432) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 882786898073387028) (lf 7047274567) (lf 7047274567)) (lf 3490079))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 40133852274697) (lf 40133852274697)) (node (lf 126456052433063) (lf 7896071240443822080028) (lf 126456052433063) (lf 126456052433063)) (node (lf 112713566560397) (lf 122605479493652) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990771) (lf 891820485607211076) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 6715299469142098378768) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412501) (lf 8855301945472603127860) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101255881) (lf 14967079004) (lf 15101255881) (lf 15101255881)) (lf 16712114409)) (node (node (lf 12282159251) (lf 9298086833846011674640) (lf 12282159251) (lf 12282159251)) (node (lf 864792845495992472) (lf 9150593969139103825978) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9298167940976811278492) (lf 6789068428839538032652) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8657838145)) (node (node (lf 14832345229) (lf 8043645190834743672856) (lf 14832345229) (lf 14832345229)) (node (lf 15369576645) (lf 9150666036628746534988) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642313) (lf 8560118003799113007142) (lf 66528037642313) (lf 66528037642313)) (lf 3162419)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 1237135) (lf 8855364980474223640600) (lf 1237135) (lf 1237135)) (node (lf 40136939708425) (lf 9298276037806919712880) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742763) (lf 7305793452179133595690) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3252619) (lf 5033517067) (lf 5033517067)) (node (lf 128655344099466) (lf 8043744272225569259548) (lf 128655344099466) (lf 128655344099466)) (node (lf 8781650092016033906830) (lf 14966669354) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316468) (lf 134154512400466) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5570207763) (lf 7895909104260166680592) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 9298086853637220974644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072694859) (lf 9002641686692668473352) (lf 67626072694859) (lf 67626072694859)) (lf 68727732084845)) (node (node (lf 10268893321) (lf 8855139800492854706200) (lf 10268893321) (lf 10268893321)) (node (lf 12550840477) (lf 8855401031261475225664) (lf 12550840477) (lf 12550840477)) (node (lf 942183) (lf 7305793435686459179020) (lf 942183) (lf 942183)) (lf 3211529))) (node (node (node (lf 1122437) (lf 3342667) (lf 1122437) (lf 1122437)) (node (lf 10805813401) (lf 9298275989428408090648) (lf 10805813401) (lf 10805813401)) (node (lf 99740291233317385855918146) (lf 9127321608) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211051) (lf 127555295051826) (lf 7584211051) (lf 7584211051))) (node (node (lf 5167521805) (lf 3539325) (lf 5167521805) (lf 5167521805)) (node (lf 96218744414351) (lf 9150422825756193669166) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443400389) (lf 1004413779926663224) (lf 16443400389) (lf 16443400389)) (lf 9298276040563618513076)) (node (node (lf 15944596496403) (lf 8043591143241168617488) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825655861) (lf 7379562420672666271798) (lf 3825655861) (lf 3825655861)) (node (lf 68725718605901) (lf 6789203534629336137736) (lf 68725718605901) (lf 68725718605901)) (lf 1007727)) (node (node (lf 10537361547) (lf 7379508360984463310872) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 8855365006862502707272) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 6789167512429386874900) (lf 7047258181) (lf 7047258181)) (lf 3490073))) (node (node (node (lf 13355786375) (lf 3391835) (lf 13355786375) (lf 13355786375)) (node (lf 1867908) (lf 9150395794262824747036) (lf 1867908) (lf 1867908)) (node (lf 8634058124478159274122) (lf 1099000914021089292) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 909828287046959160) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973579) (lf 981894675969933347) (lf 1140973579) (lf 1140973579)) (node (lf 92487031319405306755432466) (lf 8264961099116549947444) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248672278) (lf 1004418178912763974) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 66528440393785)) (node (node (lf 10537312389) (lf 9297996761853464100880) (lf 10537312389) (lf 10537312389)) (node (lf 8120705081) (lf 9150666024534118629430) (lf 8120705081) (lf 8120705081)) (node (lf 14832853149) (lf 8117459179931387346952) (lf 14832853149) (lf 14832853149)) (lf 1958079)) (node (node (lf 10478164982626875817996) (lf 7084387477402337886232) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1614019) (lf 8265069198701746569292) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 9932996628) (lf 16577798375) (lf 16577798375)) (lf 3457321))) (node (node (node (lf 84122371432583) (lf 3342691) (lf 84122371432583) (lf 84122371432583)) (node (lf 3825524745) (lf 7527172387765978988572) (lf 3825524745) (lf 3825524745)) (node (lf 990904631520952460) (lf 1004403883113906214) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7718199347) (lf 127556503011396) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 7526956208386795044880) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702591025331) (lf 8043681235024925491252) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430052505) (lf 884831) (lf 14430052505) (lf 14430052505)) (lf 9445854497302812360888)) (node (node (lf 14429905047) (lf 9298140877041540218896) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 9298276008120105762874) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 7305658327697637818380) (lf 778327) (lf 778327)) (lf 17249050817)) (node (node (lf 270351) (lf 9298023787849274884120) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 9150593980134220103758) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820872) (lf 108862791794726) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 1826959) (lf 8855401009271242670104) (lf 1826959) (lf 1826959)) (node (lf 1477237857281671176) (lf 122608834625599) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16846250187) (lf 8560181056392919564330) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 20133543978) (lf 8855446047466539712540) (lf 20133543978) (lf 20133543978)) (node (lf 12470512451469747699730) (lf 1099000916034355242) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114419) (lf 15570141288) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570453523) (lf 9297861653864642740240) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669479) (lf 8265123228703135580212) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 81372987424776) (lf 138003542139083) (lf 138003542139083)) (lf 114852675792889672658419804)) (node (node (lf 10268876937) (lf 6862972505321892069400) (lf 10268876937) (lf 10268876937)) (node (lf 16980123805) (lf 8855446067257749012544) (lf 16980123805) (lf 16980123805)) (node (lf 106994141370981130044981282) (lf 108861046964236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440913))) (node (node (node (lf 13221601413) (lf 3457359) (lf 13221601413) (lf 13221601413)) (node (lf 10805780625) (lf 7895990175650529263644) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233317385788735498) (lf 122604674187272) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960495) (lf 7305793459875714990136) (lf 7449960495) (lf 7449960495))) (node (node (lf 112709673787531) (lf 3441023) (lf 112709673787531) (lf 112709673787531)) (node (lf 12953444497) (lf 8855337970971087274030) (lf 12953444497) (lf 12953444497)) (node (lf 2007261) (lf 122607895412792) (lf 2007261) (lf 2007261)) (lf 7986667575)) (node (node (lf 10182836929063844724740) (lf 9297969740255699828752) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953558553) (lf 9150449851752004452406) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555702301) (lf 7305739390291907379208) (lf 53332555702301) (lf 53332555702301)) (lf 2105591)) (node (node (lf 14698111123) (lf 8855247886883911794712) (lf 14698111123) (lf 14698111123)) (node (lf 1441187619047669792) (lf 8855401035659521736776) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16443580645) (lf 801722104780570644) (lf 16443580645) (lf 16443580645)) (lf 3391773))) (node (node (node (lf 13355901063) (lf 3277149) (lf 13355901063) (lf 13355901063)) (node (lf 3691372583) (lf 7527091322972686172188) (lf 3691372583) (lf 3691372583)) (node (lf 59929625469003) (lf 1004403881905946644) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 12348915768) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723147) (lf 927853678659469347) (lf 5301723147) (lf 5301723147)) (node (lf 133603213631667) (lf 8043618184630142189620) (lf 133603213631667) (lf 133603213631667)) (node (lf 16577650887) (lf 13556768842) (lf 16577650887) (lf 16577650887)) (lf 13872528070710259515496)) (node (node (lf 3691192343) (lf 8855337954478412857360) (lf 3691192343) (lf 3691192343)) (node (lf 101717107974297) (lf 8265042167208377647162) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980386013) (lf 127552476479496) (lf 16980386013) (lf 16980386013)) (lf 8658067569)) (node (node (lf 121506572230797) (lf 8264979098121896673304) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 9298122895628379537484) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 7305676356389798494246) (lf 16040911015) (lf 16040911015)) (lf 3457325))) (node (node (node (lf 110511187435657) (lf 3211631) (lf 110511187435657) (lf 110511187435657)) (node (lf 162731479318536) (lf 9150485866255372320796) (lf 162731479318536) (lf 162731479318536)) (node (lf 120960037978252) (lf 12819152934) (lf 120960037978252) (lf 120960037978252)) (node (lf 16443662515) (lf 1044942872938086468) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971784716) (lf 8264825971336519286800) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12148170901) (lf 9298059832039456702516) (lf 12148170901) (lf 12148170901)) (node (lf 1843353) (lf 122609640243282) (lf 1843353) (lf 1843353)) (lf 8255135803)) (node (node (lf 31337759301653) (lf 9298239956233342550032) (lf 31337759301653) (lf 31337759301653)) (node (lf 11585104751532957843482) (lf 8855337980866691924032) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827031) (lf 6789167508031340363788) (lf 1827031) (lf 1827031)) (lf 17248952545)) (node (node (lf 188431) (lf 8265042148516679974936) (lf 188431) (lf 188431)) (node (lf 98531217821732469624815622) (lf 9298276019115222040654) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 1044926380263669798) (lf 136905372803301) (lf 136905372803301)) (lf 3391803)))) (node (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 4362346525) (lf 8855419023669752184856) (lf 4362346525) (lf 4362346525)) (node (lf 13490512009) (lf 1004384089891045384) (lf 13490512009) (lf 13490512009)) (node (lf 7584194667) (lf 7231952437086679138354) (lf 7584194667) (lf 7584194667))) (node (node (lf 13624369291) (lf 3187075) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594852390) (lf 9298239962830412316700) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14698569875) (lf 1004413779524010034) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 1098999263142969436) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161191059) (lf 9297942718657935556624) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 8855446060660679245876) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675210) (lf 91268592222216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16980599029)) (node (node (lf 12416393353) (lf 8043564126041450856472) (lf 12416393353) (lf 12416393353)) (node (lf 138551351525532) (lf 9298276011418640646208) (lf 138551351525532) (lf 138551351525532)) (node (lf 1876163) (lf 120955675049996) (lf 1876163) (lf 1876163)) (lf 3178773))) (node (node (node (lf 1006706695) (lf 3277139) (lf 1006706695) (lf 1006706695)) (node (lf 15100813457) (lf 7084360458003596869660) (lf 15100813457) (lf 15100813457)) (node (lf 129207314784459) (lf 1004403881369075724) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194343) (lf 8560172056890246201400) (lf 16175194343) (lf 16175194343))) (node (node (lf 112710479126669) (lf 1080947480969371672) (lf 112710479126669) (lf 112710479126669)) (node (lf 12886327440) (lf 9298077843139431333934) (lf 12886327440) (lf 12886327440)) (node (lf 2007189) (lf 13154115652) (lf 2007189) (lf 2007189)) (lf 16577880279)) (node (node (lf 99516071190675) (lf 8043600150440423374864) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524279136281) (lf 8265042165009354391606) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839366271999406604316) (lf 828737105475076104) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 2056439)) (node (node (lf 8043618171440365453450) (lf 7084369463003828371480) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581241) (lf 9298140907827865796680) (lf 1581241) (lf 1581241)) (node (lf 1876165) (lf 828743702544842772) (lf 1876165) (lf 1876165)) (lf 3359007))) (node (node (node (lf 1140924423) (lf 3440993) (lf 1140924423) (lf 1140924423)) (node (lf 88859811120685952352403462) (lf 9150422815860589019164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132458639373) (lf 9932890132) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200706664) (lf 8560280143281303289912) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731956871) (lf 1117004865827602467) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376620322962) (lf 9297996781644673400884) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1843415) (lf 1099000918181838922) (lf 1843415) (lf 1843415)) (lf 13872528070710259417144)) (node (node (lf 10268893331) (lf 8265060158517142978576) (lf 10268893331) (lf 10268893331)) (node (lf 136901614297241) (lf 9150503897146556252218) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103322218653) (lf 1044909887589253128) (lf 139103322218653) (lf 139103322218653)) (lf 8658034785)) (node (node (lf 121506840682637) (lf 7379562404179991855128) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940559313576148996) (lf 9298140910026889052236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 97867675353126) (lf 1908841) (lf 1908841)) (lf 3408175))) (node (node (node (lf 900803497552822404) (lf 3441009) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1400875) (lf 8043699236229295472668) (lf 1400875) (lf 1400875)) (node (lf 12322848423038629232654) (lf 122606687453222) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16846315699) (lf 13288439878) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956873) (lf 6420169578360718196752) (lf 9731956873) (lf 9731956873)) (node (lf 16443187381) (lf 8265060178308352278580) (lf 16443187381) (lf 16443187381)) (node (lf 16711950537) (lf 6272523563778688778248) (lf 16711950537) (lf 16711950537)) (lf 16980598971)) (node (node (lf 84626873552489231146975240) (lf 6715317487938654404632) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12550758555) (lf 7896125303430559924288) (lf 12550758555) (lf 12550758555)) (node (lf 1585320401457348640) (lf 7231952416195958210572) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3162371)) (node (node (lf 1319063) (lf 7600977376260437671960) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 9298167937122211463254) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465828) (lf 8560090984400371990570) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p28625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f261168fc89dcf15d477345838456160a7a3c7671d453ce61e98f389e770f4c79d4f298d023d1a77ac3c71de93c661d38f189e1f0f4c7944ef187923c3a1e7c3cf1de13c962ba8f249d8b00e476242b587660ad2247c579091d0fb61e783ec8a3f15d428f444f87a6113a224c3d30891111e1e98446891315e424444878af2121a246c57909190c8e1d88322864f0ec4193432987620ca21c3c3af070d12861ea84a0880f0f4420344dd8aee1372190c3b106410c961d8832488130f44204440587a21012200c3d10801100e1e8840288970f4c225444d87a611327f6c6411d61148e2ba85228a4315d429045258aea1492753c3d31d4d16262b9858881d30f4407443098b7a0c2277cc3b11df13fae0168f9902a53fa62db86ae9eaf04341668f5702713f9e0c18fe590be1eae44b87aa9fc708740558eab03ea072a79fc5dd1e7d1f063e081fa9fc300a41ef4fdf9ed60f7a7eec10f1f3d1f3644b87cc9093219442447ef912e1fba7edc68f1fb30f7c7ebc81911193f560868f9e9fa70a9c7e8c09905193f3e3d1888c9f9b176c2e986ee81d301642ee840881cb03a4072801c87bf0f1c1ef459f8026167c1274fc98ad61d9c2c04f919f920d347c84fcb869a0cd44bf4fc993be0cec5974fc7805e3e5c7e2c599049d3f0e2e98ec3001a09aa7e0c1bb01ba08627dfc22110ce07343dec80f0f793ef61168fa89f7708dc0d045858ad616127dcc5d30c053ede31f863d0b4d3ed61d8816306413ece42f8895912e22527d8c353067a0d3c4df4faf8ba617fa7b3c5bf1ecd3eb639b873f0e493e7e1e38029026e3dac1ef4f9b9f3e3e6a7d5c9fb00ca25627d4c56b0ece16047908eac9f4f0f4c30d85a69f4b289c03289729f4707f410381a09f4300bc02680789f3f0d3419d8b369f3b081410981a09f37272c19a89ec9f33005c03c4f97809a09aa7cac5db0bae1d42166c24705993e4e11781a09f23270419a89de9f1f0c9c0b1816b00fd3e362e982669f17034c1514f898c3602841474f8792aa02ac5374f8592e602ac54c4f83932202ac47d4f81882616bc1ef4f7f8072054a7becbdb17d214ac5f04f7b8eae1c6a7bcc02707c316cc1f0481990b22062128c5bf007609427bbc5bd0d5d1e8e42c87a29eeb198c33087509ee700d41254f7186a61a3a7b7c03504a53db61e3845f03923bd47898f6b90361e9640087a49ed316ec3324f678076093a7b2c5a10b461c2a7b1c59b0b3a1c2a759c5dd1d65122e2b980e309153d863bd85889ebf18d41d580d305413d7645288a710f90ef63ac83a5045a0ef27adc6350c4a196a7acc75b0775160e2b587630b050c261848f4e9eaf1f9c3cf4f5581961da43a84f5387a215e42bb84088fcf227c3f34f518c4a189c5f24f4f807209427a6c2371e97038c0844f499e9239c42da8e9a9e9316c42d98e729e8f04a4250430f87520c3a7a2c02307ba01b43c7c78f10253a8e1d28ea29e87008c1ee4f4187a2014c07684089e7f016479ec2ad04d13cee04b84489e7306cc0d784489e6f15dc0b4801d035a086279ac8030fbb22cc3ee4f33840608540844f1b90ba1ede45387b69d9f1ad478d46f99d9e20ca065c6fb0df2169a063c0c7001e032a794c097089539ae7448e711e5239aa744ce8908aa114c6d14e899d1211846cd4f318c2e111c38085a69e5f35146aacd5908a63552796c1f501ed3cae0d385129e53116c2298d909e4f18d432e4edb8af203b476d4f258e0212742914f239a8a35642308d069d273a4c738845f1b453a4e22e84631b2139b66cf8e9308c239b2790c80b10c721944314f1f8b763c7601a824e9e370ea412b8635054607dc1884f198dee06a41ba4f17875e1c1c31e87509e2b15d41d787090ea13c4e173810d02713c461a6833b16613c3e2e5804707ed1e3e450878e9e1b079c0644f0b8ed61c92784c6fd0e493c1e42288b30f4d0f661e383d89e0b1c543484f038056040c0624f01878e0f8277fc37f04313bf640a8873911e21ca080c1dd0202030a77dc59b05191e1e3c3888b0d213be6363816f06493bde2ce82f1104f0de416e4193904e227c408418b8326062c10c4ef58b6a00a41f04ef3844207ec2c087bf1166216a3d0c8790f413bc601b83ec9ddf056435981871ddb1b7c775c7af10ca226a774c3a902ae1ad418886df0fda22cc4484ee78dfa148a772c5bb0499020e04a80c28103020c00680809dc71b9437587509dbf0f4c76f43158ba60c54770c05504d53b7e30d80a10895046e04a82a50519046608d811904313b763f3889f11113b6e326848a9db315e4326848e9daf015c00e4ed582c60d5c0d04ed38af2122a410c85910413b46399865d11623b3e459887a9d9b227c413481d8b7a094a3c0c78110393b2e1df836c9d93059410c483f8f0e20fa438c5c707e91e0e3c188709d8f0c141254ec58602092a761c5bb049d20b62dd85bf1ced1e2e3c5882c9d831f5c44187b88f97227c3e54ebf8b7616fc6c94ebd844e15ac03285831d7703ec3ccc86102db220c3cc416982d205b400e4eb982d6059c00e4eb782c2057c00e4eb581a603e2759c05904d53ac62ba8439091507e60fc81f50dea0ddc38e8eaf8fea22cc4514ead874a0ef2755c0ab01e53aa61a08349065e2cda753c1af03661132752cea51c9e118471c4ea588b6115472043db878e0f6a751c22d0775) (ReplayFast.packedGroup 6 0x155c0558d08a05b1f6c815c23f1f37155c2c44ea3839a353e3db87a88fb72ca47cd8d4f0fb6149c8138b210eb214d42958b03163606cc75189b9045e051c0f480a5017e24d4034822b01f6408e0b688610b093a8e3ac806b044e408c49a858510be218443387ab02da203407d80f91d4602940fb8ae9030208cc09681e8a047089c0358759046202fc0f4812d20462ba415e82b7164a2aac45c9029a0321612813c7db0a4e353c812c2350b11408e1a6888b0312351e3d7880a8fb71f6c5748d471f7a2c8280fc3f108291f6e6a78f9b16520e2c56e86f51a8e2c843ac87db126a01a4115858110b6217443087f510ee05b438e80f901f60a4c80dc1f506ed3db67f8807c9a8f13dc6a78d47046a08cc5908fbd15d1351e4dc8b291a8e2c843ac82270b02219c4068f6d15d23a8e1a68ea29edb2ca46a38b210eb226e41138f9b0b0221840b6885d10ee01ac6a7838b15ba1bd438e8625164a407c15c89351d6a2aaa6a3cd4f1a8e3dcc1ce824b036200e42ac81e89a8f3e6c4dc806b1a9e102c594838b15ba1f6c04082511ee60934772824b0b3200346a3855d1e462c0a6a7cb29149e353c80d8f6d07454086319865c9edb293c7cd8b291eda2c843ac8221203e24d4034858110c202ac0b680faa03f1d6415e82b7164a2aac45c901d8b02406643188849edb13dc6a74d099ee634226a7ca4f16520e8c6a785270a722c8412085889abb20cc3c94d4f9f3626e45278b291a9e2c843ac821b0b02218443c816d04363fcc49a82bd056e40626a7cb29149e3e6c20582411a9e020415e82b7164a2aac2c487570bd6189431a865710fa1f5443b829b0e3a02c43798f6c9a9f26e40358a4f1ee63b946a789350156341a6a7c2bd164a17ac6ab4d478816351c6ae840d1a9e137c203501b8a7213dc5905019964a2aac2f58f26a02f18e415150158ba63e5a809c5d10c05404607c8f810cb9403e0e7900381f63ffe0b687b89ff720fc40b4f9b95ea3fec57a8f9b15d22ca43ad8fff20060d341128231077224d440380650f5613840c38159162940362c0900b8e3a402643b885ca00f1e6407c5005844a0d347e4c3bb1016218c7e4500389e62c84594875b044a0d341dd880b10c6201c3d58fc90a4e14d42958b03163613840d98b1502b2061c0c18065025a24d4800c0bf03d13ffe7cd83a29ffb20643e24ff78b76094a7cdcaf5165209447cd838b049a3b941258f7315ba166c00780391fee3fee27d89b89ff321a442d4ff784662ca42798b211fee149c29581e903662c6a7fbc2270eb21bd43ed8581126a21740328ebb10ee2c0c38e847708e218942a98b251e86113a7cdcaf51f36293a7fac78d10b53e6e2798b210eb214e4110858110ba21843db816d10f23e6a7f9c065015603ea75dc22b015e3aec2c04ff18092012c10c47898f121f123edc2bd0fb61d5c59247db8dea0adc15e8aab164a0a0431282970e3a1f6c4574f9b84423e6c49a8fc181563ec679681ce9f370adc15e8aab11722c927c7c1fb10d93e2e07b865b1f031e744434f798c8212327b6cb030a8a2c6a7b0c02b01863d6e00a80789eb316d47ed4f45817200727a1c6410cc93cc606a80f89e5700bc1254f138eb214e42c04f0590c61602779c8790cb51ffe3ff88669dd309fc1bb412982521a0416e4ecf8ad63bca755c3b11f1d3a4e1e38f449cdb0cf476748b98eae3d6a45bc5b11e0922d619f8ee891673a4c73648b1843a3aaa453c5751f8122962308f789143008c7c0489f87563e2a44bcfb11f35223e2b98f6091170e947ac43e1878e0f82441c3c71e8522060148f6c90e315b47954865879221c2080c02b020121661e98f3090a300a478942a187560a8221bc3cb086d0fde1e483f686230ea4188425f8486097a151c3ab054510ce1e5843286e70e9c1b9429f87560a7a167c247059d0eee1d283ba87730e941dc43b7874a0eda1eec3c707b9203e01483da892f0f3424b43f587920fd2249c3cd092512561e684948a2715b428944818ae212023dfc80f0f7d2036407880c8fff203c3ff47db901e1f6a3e8c80f0fa11ec640787b08f3b203c3ce41fb90ca07ea3ddc8650f7520e64328838904b2194428479b90ca1e6a400c86510491ebe43287ae835720040d5400b9002002a3c8c8010f211fae40087ea8f1321643c4484190b2210243cc883110120de44188368fc7220c3f147d791061f5a3e7c8830f9d211e44b88469047225c4114877914e2292427c8a7109d20c645388308fef229c3fb47d5914e1f52434c8b310d11e36459878c909b22cc426484591662112419c8b310651fd645987f48fdb22cc3f6486f90f2222a42bc87910ad215644788549053223c414463b914218ea3e4c89f0f911dfe44f877e9077227c41d4733916a1cca436c8b90e6521ae45b873290d322c4399463b90ee18ea2cbc86b0b2d1f2643485968f8f21bc2cb47c590da165a0fdc7c703f51f0e3e281fa8f7f1f240fd47b38f8607ea3c6c7bf03f506ae3d981aa80171e3400547898f12002a3c2c78500151dfe3bf800a9fdf11dc2264371874e0dc21bac3a706e90dde1d383768a2b15b428a45118ada1442267c56f099d134e2b784d2899b15bc26644d18ade134223fc57108fd120e2b8848288630f2c2184435879610d2217c3cb085d12661e684988b0315ac2c0457d8ad615f22bfc56b0afd)) (q (ReplayFast.packedGroup 6 0x2a12879c02d00f512062408837906e2182878c1ad028607a2877c2cb1e3143b62c090090e35435625084c483f30a040fc500d8eb240321e9c3d507a614827afc2811ebe43541bb50eb85023d7a7a2c563040e05840af906521063d12874c6b7061d439e22090e583761492871c01702a5437e21c90de9a9f353c0e5508ba11620d2870c1b70431437e39a873921bb14941048ed2a1b71bd43798b64a1b31ef40e750d78f761ff286ac7f70fbd22be0d286f5115e073a824c62520913bce430872f1de541b6379887120da1c72869c033018543461078326a12308d484850cf805a3fc400e50cd9fe201e2865c7ab100e0eea864c61b1da5431e2ec8406a0ab09043bd90549f3708fc3b68f9aa18b16f41264b21851a0a2430d8b20a187092c126800f1df543060ac8585099a42fe423885ea17b213c42e4b25846a1ddc59250bb8446019407c50b99d5a073c85bc7bb101542d606a80f6a167158423b50b18c6603547c550af88523b6a79bc0bb1e6d42b60d681af003942ae0ab81869f0317ac03486591f0203ea854c21906360ad23e1c16d0f85429e37c8480a14b17ac0349010a1471d8c11590950b09428635f8750a13f18e4240467b8cf61d4284ec6390541426e06986351f15426606980f6a12f1d642c0509590c221e40b6885b0fba034c31a8f27113e09cc07c5093834a1bd41bb50918eee1622764c5771d91423e756871d10ee2012846c28106ed3fb67f6843901d6039c290849f0039422e42384d08abf1db42af508980ce03e2843c6fd20d306cc83450858456019c7f2c5851fca061a841c0c1029e07a22c1c7632016160a2adc76d0ab640b2840c20f0341351e1dd8d47030d41fe75c8326a08f14e4760c2210156160c760886103ea05b407b503f87e240f635b815d09a140160b183249fff18cc8234473885211ca594cead155603da590c1bd0a4922be38e87bd8f7a22ba568c1a90dee0dda3edd03d054108ee568823b0ed61f6a586c1cf1ffe03da11dc23b16422ca43ac8b0d200940c60d48512a04f158c81f4fc182c60c9a57ac43908d92ba60268268949f10e429049b98eb214d4314900c926b08ac3ac85390b02217443087b702da3f0211dcad10eee409c83f8ae9205624d42798af500d226e42af8a4f047616242939030a0571ddc815507fa04e2b443bb82411f35409e5688777204d41f63218664937326e41b68081069a34e283bc5d304d141ce0ac8186a0d71d6c7564b258ab21622568cb0d15d22b44590822d0fb61d4c8354b1583661492586c3c30fb52c0e03480f895a32c0c3ed87390e6e1d4c592876d0ef62ca457490730aba41dc57a85eb15a224d411480691d5a201c40588230f36105c07d83d7014a11da568c23520ee2bd42f580bf20f222144438839101a412c1dc81ef044a0cac19a89b915a213ac0b18327162a40cc58680e3091a3d2c027907b8bba101a83cc6250cb141de2ae82350a02139c4dc8b15069a08940ac888b100e1eac0c3818300b601940968935017e07a483ac209021141ce3ed877b0eda0e8a838c1a70a6641be379851296071f6c3a98b03164241bc3b79004a0df0f0c3be4b03964a1f6c581876d0ef62ba4594862309e62bd42f58659110e2034825822509ee26e2836c825115941ae756880b10c62ba41168b250eca1612834c4390a493b061108ec0a0cf035481180f6a0cb08bc0a381e8a0c710f4051506188723b6a82fd0290cb541263ab90490b05417637a88b90c6a0a0480dc87b0fba1fd480d82a083f31bd438e81f91146416e3ee82a0a0b308d42ae8588a0af08fc82ac5550b11414e21c9051837a1c24292465f9e0a22b232cc65f0e561962827c2210b01413610f904aa00b2ba41169004a0932174430887710f24122825c7651d59412638e872f0cb540fe1f18476a07b1cbc1bb503985020a82555c79b10151f6e3ed8aab072e157c5908ae9204b08b43b390059d5a3ea640588630b09157e2af90249a133ab414d87d710112c6e3b38eac95bb00bc1294aab8fb62aac2938a4f1a1240e45904aab949e342459082210fb62c6c49a8fa915d20e345558add164a02ac0d28ec18b063c6c0e74aab871a0ae456e8aab0156069414081cf1d820a5258dca4f1a122c841108b1b15ea3ea457482bd056e2c9455585eb0ec640747934b1b89f6293c6848b2104421f6c4dc9005126a40fc29385370a5a2c0c58d86fd207a102c7f985050f2605b424d883310c2147c2c2842908721cac586904781aa120281eca4f1a122c8481f85371606149c81e8af4a07f1f6c5278d09164226e48028935207e02ac7b98d9ea07f40fc0328221015a3af407d87670f2a2ba43db838d039e069456e50059372293c6848b210fb6401429390398a5a2c6c37e87250d520932802cd091642293c3ed9039200941162db8602a08721e432e5041834a073a81fc561160540f61f18f7308ed40168028f7304a211da81dc097019140e62b09005960602c481c8ae90ece401281cc221071a0af456e8b25034a1d8c81bc1cf206b3c6c2c04d0989ee3422819c63307e2120a818c21d0ab6151c5818b1b015a069c0e787b902da140457a806901f540be40688869a13293c4dc8d090a4e40bc49a806509e602042c4824115d20db41a68f7301563402817c527205b08fc2c44d099372293c3ed84f315ea01ac81689350102) (ReplayFast.packedGroup 6 0x117c0138ceb0b5e3c04408883b0a12126408a849302b6042c766808b0862483c306881710ae21bc40d8791014a15a42a0802d032e0bdc345868f0e260b840a981c1016614fc06a822b0b0a216c60d878c85ef065c36a82f68a833174673800908be33ac284860d014a15d42a08c37082611d45d2454198ba339c004859508be009c67585af1e02204441d8509092612640ad808b102e215c437881b0f22102c2a08fdb0d161c4c27d84f90ae615d46028a210a720d1c7f28065016515063068ceb0daa15040cc8cb68a8333ac36a85950a121264085920f014a0bde2ba82f71efe07042a0868908ea2bf217bc2f706023262004c4a919d632f46638cc30b5a19ac90992110a120f2c8b1882b0f1620fc3e280090931484e2bb85790b92171c63880e9197548463068cc4a41b013403f4c7f98fe03a46694c818aee15e464080e919a9047e2bb8575023d334608e82dc98fb00e41254c658aee15e42e485c718fa03a46684c5d897e319462e920d18cd483e28491b0a41b15dc2ba920d18c619d4250801122ed483630683cb22c63b3440888a5097631627ccc0111f3121ae44a886aa417011c2e583f48f0b1e14414845aa4133ecc36f5207908e1eca902c3531ddd480e36585048003114c306883d107e20a440b843500020f82900c59b051d47fe0278f528f0f1e1c40b51fd95fe290c2968afca3f7115478051f98b4a12828dcd1b9103547de2ba857923eb028430d844e8993132c264847d08f63e3a8f9c0150185036606b80d90efd47c62de8f6ea3df0de41ce51ed8aee15d41ea51eb8aee15d42bc84010806168400a844ea3d31d0c39d8724a3cf0de41cd51e58a5a280a8f1c45f1e013f3e7e78690a3c30bfc392512ba256478450e85391445478629685331451427606d909c97af15dc2ba8bd30a562f5a8efc7430e7647763568724a3b7107c8e651d98442474c2c051d7877e0bec1d151d59ed604ca8e9d0190cb944e637b913921dd47460f68584a0871d941dc4f29a086202208fc11f09411a062bb85750216043c0868c4b187a1a0425043d587aa3ca28e7c2fb049930ee62180e9187547360278402a11f1d6c379908ea0f7016483d512b931644ac4c6507583fa41d28e5c2a504d1458e045845922c547262e88404a38f0b748e2c5a5051d470e3a38664903f207c24951c186f20a3a8dfc6fd0a3d067630d844c832306740c8821888b7022c306845aa37b171c208804307e946ee189826a88b7116c21951b98f4a04da8dbc46107b944b6363912c8f13090c12c825b0f1146d6835878d100546ce10f90b8a363045c3378498a35f461c43651ad901a22728d5c2cf0fd61f1a8d4c7610775469e22e83e0a34b142424c51a382fa104c7cf51a180220064062519f802a03128cec8191e01466e36a868ea2c7142421a4c778e9e1cf463b9162a33316fc78e478f8f1e0f7a410c8210f89465e40883dea32b0034127519387660eb415f51919dd6060a8c7c6d50475463630d80a10521462e30787c898ef460c63b51898c2210ca40fc83f103d461e2b880db03f54616473833911d5460e1d883b31f1946063868690a16f42dc0e6517f809e101a8bec08f0c2210d28bdc4210c09458e1d983ad22c545e62dc8421079d45de2de824ea2e30ebc1d99170a2eb0a2c144859b001e093a7b8c66d021a45d416687e90fce1e8c4448f71026d45d619d833d22e704dc7e7868ea2e30254144516f8822171c02183f6a2db135420e85d1080d45ae3378117092d45a6437868ea2cf004412951658cda1a3a8b1c66505811e663cc9142a2c313f41b3481d805e20728afc3b1076601341324b29874e1bd4434467f84522ca233dc67f0cf5457637a871ca2b702b410e81cea13f036c84f515983ea03e28abc8ad10c615f28aac09b012211c2240c22b01aa12042c251538f1e0f6a76bc21902463b5a876c75921d9454606e80df003906b60d781ad229f01cc037801c95572aac1dd514d834a452e37a8374a293090444751478eb214ac2c050b5845642d28a2c3e30989450e1158584a2831adc0ae8310a27f0a04849513d8a72073a89dc1590d66133a89cc7f70e6544de75c801d05a60c9289ac221034e14b481b510b8442442a891c33f224544ce19f81570d6a0c427a8cf51181618a45f051318bd23982897c6b3224a226c43188490b0a07b426750218bd24082896c16f09b944ae2958992a2531bcc8065127844e061a892c6b30db5448e0ab911c8247049c0918218a243189c516511fa23e14d429c8986a23f282c29b8992a23b1d7c7f2c2271fc9446e1d781b1043144662a48588887f06cc21f8524a22f158c06083eb08ed42ae03390aaa1e3158c84190f10039432614686452191445632680ed0919444e7eb868aa0c706bc0739062a1d30574874511185ee3d3a887c7f710092c6e1168b1aa21b1fd41bb50318dee40c2843c551210d3d7e37b8f5ea217069437b852d06ee435c0e74ef387c6158457a46078a76188c3ab82211e263bcc80646058c0a16643034fb1843a1e6c3dd8fb0a20b02b488251098b36003c2278474a20f0354882c21d22073c4c880c79901ed42c63b1822b21611f0e3e180f6a1ff08ac811d02301f1400e80181ca9feb15ac0ac8ff50b0943f60338186a1f7186414750f98de61c7287bc7af0fe543d687a8a990a762f8a87ac5390a6a))) (q (q (ReplayFast.packedGroup 6 0x215441e5133845a089451350df8c8a169a292c5450872437c2c481fd040214943a08ed2a17308843b390b8a1c318943ab865a9fb7027c28c844c9f2f02541474f538e721d043924c81846e229c8a78c738aea4382637c231017e3d2a636c1a718d708840e74c65843e410261dc75f2249308666f91f7192d304e33682cc95bb15cc2ba8bbb14e214e45df4a8f881a3f82425c5770aea14dc2968bd2905715cc2bb857514fa2a3c2948a90903b14ac50547a1821e469233ac5770aea19d4250478b8b7a0c1c12646e9908a22422f1c5bd060609322e0c75f2269056e015815a8b270de41d0459180320044061458f8aee15e463c80e91999162e2b181e885df0c1c40e4179805e093a0adc04d0206067c03c40d78b8217242e3815b232e47fc64985c90b8e056c8cb80d705c2170456e881d0b3a320417482e718de05e4639817b86260b6c00b91ba82b7324c2e385c902b6320417780d705c21704173817902f60034125417b9ea646ec63941798aee15e4610415b8b8e17240bd92130826008c60985c50b16163c2c885930aee15a42bc84bf105612dc25383df18ca1e84408810f1076125c24c85090a1a1e2c8fb815b02f205d4268884b0f7e00fc3bf808d18d5056e0ad85c90b8e129c3d084b718ca163c17784bf1056043c0bd92130826008c2c583df102220ec24c881b0f4a1ba42b981330a5a1784513415b8b92171c25387a1096e31942c782ef097e20ac087817b2426104c011858b07be204441d849910361e94374857302e613ec09981c10bc2056a177c5c70b9209d4637417b8b8e17241778c6f02f6035c1748c9282f712ec6404031833e108c018920c81af05ec06b921305df0bec12840d7992600a42e385c902f60cac60985c50b16163c2c885930b8215dc2b485790bc6320462e83df1022206c41d87a51f2e03a47a98541007a465c8998c6d23da0bbc3d0810f0932125c7cf81390efe069c0ac84d102f230ec06b92069f2f324c014858b02f6171c2e485e3190231741ef88110fce0cac2e2858f0b8231cc7ed8f97232e44cc64e867705de0b6c00b826aa26700a41ef881110761f9c0868f9f059a05d418887f3094e21243d084d1092d3f6e1858313193a31ee08682cc8bc7324c01485e2982f00a41ef88110fce043416691331f3d304e2bb8579182e03a460945e38b16163c2f185e11fb5308664e80e918d91e862bb857918f603a4667417b8b92171c637817b04ea465a0bdc5c90b8e31bc2c5858f0e7615cc2bb87490bbe468c8d5817b19021bbc36a85050816108c7ed921282f746ac61085c7231620ac2e48c6f0976484c8f685c70a82333c8d1810f182e17142c5858f0b22164c2b487a108160f7c7cf8811103605ec0bb883b0f4a126424b813909a2069c42587bf01b20be461dc5730af22c2425b852d18c91e868d1810f0b92171c2a08c73009a15cc2bb85050d3e1a9c25b8c650f4204e40e48c3b239b00ac03f47a18b16163c3cf87a11076205c24c8f010a5214bc59151ab984247b42e38541199e462c41591a3021e1724637858b02e604dc3d087a3102e22348d58c810976484c62e83dea357162c2c7919aa347324c0148f67242530862e485c718de17041098749064a462c4158c2118e6468c0108f971855468e2e485c718de462c4158c2118e6084c3a483250b823e5c8c5882b0b8e17246378c21193a04348cb817d0b8e17242c5858f234604dc90987a3097622348cd8c80984317242c585c10aee15e407484010a8231b4610840b083204340be8f9f2425465e2bb8579185603a4610518b825a324a637c5770af232b40748c6e987715dc2bc8c3aa2c7025414642fd83c60bf2888c5770af24732865c10300f13dfe2ba8579012e113a763c5750af2119c79d4cdd8c1a1f2264ac2450b56462a649cc7518c1324616d8386991714246574c898686432c0c14c7f85f6092a603cc07153d314e01a91768603045c33791aa801331fc00491f718a60a4c1804c7f80120c0425c84bd19d616ac8fb8c7f0526324c64483c709523244452881710de322c3358c94991747dc1848c9698d7322c0748c6a992b1c543454c7f99d612fc8fb8293192e1b547628c86860333ac63383010b5e16b47bf8cc4860333ac0048c67095233dc8fb8c951d8e31fc2ba85790602111c304859b22c633140139197079a09143e4866f2222329a180cc670602009c66e430188a233ac0048c671d8e0c041ee8cdca2c70c141284f7f898633ea180c81710de319c2548cf71efe0c041848cfb1f9319ac3474301897e33ec63e86d5060232da7bfcc6705c231f263fc5770af217242e38c7e9d8f102c8f58cd3081a337625e8cc4980f301c2968c0a999304740a94009801212e46304c7580723b1a17ec3bf05fa0e8a62ec413081a33342a08c3298a308b43b38fc898370efc1634c05805e0b1c1c9824a80130024630482b8aee15e42e485c718a203a462d4713950a14b45f1415b94ee14b45e14009897a339c62e80a519d61d0c39d84a900120f1c2d7802708be056c3898cdb19be19ac78088110f161f24392847519ba1c54470478b8aee15e42e485c718ea03a4664471399d616bc389845f004e458c0c98f008e2712a4671415b8952056c66d860d19ed056e0ad8cd88a8315dc2bc91da82b73174306815b19f50bde06a90fe82b7165462e8ce70012) (ReplayFast.packedGroup 6 0x1d7c9158c3a85231d3c3a6861505224bac04c821883e70c3c0f98374a61f1534392530d836641928d6c22b23594c2e29d895ea35b02b429b9036a25b46b49274129825244b2757ceaf21254c268d69124a60f08b42c252098a6e4bfa845c75f0d664822533ca672116254c1a588eaa1170d0c1a288fa94cf08ec492835111c92996532908b14cd4c1635a833925e54616982918506a20cfc49c530592a623ec19b8942a60708ac93052418ebe4902980c983067225fa97fc1a518d54bf65c292fd168d197e29c865ea5fb055c93652eb813a4baa36dc2270db54bee2968b809ff30e9c7fc5275826249d297cc5d508114bde33b82daa5eb038c24452f38ec248d2978cb77178e0d444fc52ef845a08841138982a5db2bdc578852b15dd4bae30a8290a5d3006416e52b98baa10028e8c59923a148fe4f4821b14d147462cd864e9eef069c0d28b6497fb1aa47a94b918c26112a41ac6771eed120e1f88483106a20cc423885b23a248fa59bcbc317de2ff48458b4c95672acc5bc8b91171a4ae459b52e78126024410c4eff8e9e1d3496b8fd11dfd4a2635983f125121342972c615051943a616590e8a5c7027410c52d19d6e4b4400e52e185e20e1a96fc00d002a03225b9ca6116ea2dc495d8b72a5bb003c14652db8a6a1602757ceaf22b94b6600a84049ff315ac7fc9196a27b14d42958afc9d9f14b40d38ecea06b14e481a913ca5af185414551918d6605648c886dea5ab18943138b04a5a700d404152c58a9e4b12968c13f03414b3e1a1823a9e4b153479252cd864a0c8c0b58268a5971d0439c92c98ac21c92963d2c706510c061238300a58f081c1c3449d893a10e428f4d538d5a354a93ac21b0b02217c42e87ab0f6e49d40c152918b9a17fa86fc64921bd006e11192908027004c00d80c88abb157481652c5893a4842961c555111d48be00680150e53075c06442d585aa0c92370c339245d1b7637087290db94b06422885b0afd4af63ac92bca57f088448352bd8a6a15f295dc221257531ae635857ea2170a0488552bb8afe217405887b718d94ae606d908b82ba422a3dec7bd0399499e0ac92668f831fdc3e043738dea0dca32fc65f22b9422e1f886b721154ac69588504a56f1d647f252b59caa39142068e3aa567129426e52b1893644b2957c5bf0b7a39ea956c87721f14a460339290a27315b489c52ab8ebe1612954c2d11df14a9e70c84131c214a960b78328a547057426752a18e721d1c1b186eea2730ea489c4fbf9f7e160294fc35d0ddd31ae78d8c6aa53b368436a8da4a537341c6d084131b21422e8458482a52305649488f079e0e061a942c157067e4a1491746558eba195270ace15081a3842740ce811ce54a660ab8fe4a52305649485297816214dc949529582ae0c3a949c22120814a461f8928f8d661342946c7630b09353e10d8d4f03054a2e3f78310a51307dc2415279a4f23562943c6b5067e1b7a3d7c7f302ae1eba752c0e31d494a167758186a5071d8c7f24ea58126025c8d192530911360e7528d8b1afe114c6c152818936141293fc4c70a091b6e3af81871dd61b6a3d7c7af030d49f60b7832680f7005c03d527b9ab23a5c2088e7e9d07357c73b840f1d0549e6738840f1cfd49de71d8d39081e3912928ce111c2a103c69450d9824a4942427c84f100906260d390d921f106160c481ed030949d60f981cca4e7496402c864d23b549c63778504a4df141425184dca4db1d84933526b8a4e11da934c35313d5209e17a8826942f285c1f88a0ea4cf08946a35265a0aa1412923c093248d498e17d8f2aa4c31d7c904525f8c4a2e2292ec6250c4e2eb292dc5510e4906f60de8386a4b301641344eed8d6a3bb485552578d122f1a91ac3bb235a1b7a6a9c7410e7248d26a5cd531ac210346a55255837a06cc1d0525380ae1364203525186f60b72927c7550d121b6a926c00f002a01fa7c7c6b502ae3e3a925c75f2493089c2c251f3801a47ca923c1d5018548de1169236a48b024c0ea80c887ef20443c083f6a4870dfc1475241844248227f3cfe70b0948fe1f884d0a47b36a46b582e71af948ee0f380c6a47315842b280c69ccf10442098e66a46f1d9c7d4cfa91e8d48d62ab87249ff31bdc7fc5233859638c2918c123094148269048584a45f1ad436f522d9ffa3bd2915cfb30b09195632a86df112a21fa914c8790ca90ac6158864ea44f025406252258cda04341675223821a304a180c3cd06013dc61748f709feb089c7fa4ff3843a3fca8cdc5ad233544a62959128a27b088489e50ab844642aa7a2c1ff1e89465e110919698db14b463651fb804e47ea547c5af151d478e01391e2a30f0eac8c350838ac6420a45ac75f1169446611a9118887f154c21f5221843e41aa789c2211e2541a62a99068914b0f1c45248a1878e2282447c23d111d487e0178ec2a43b038c7bc521b873a0e8c0d88386a43300dc233903aa42f17342e78750a397174c8e552158b720f3a187c6b5061d484e2a49090a42306cc291520f889e11b2903c057080547fe10381ff03d147ae309844ea3b7175420251ab80a60862732c23101be08626a1cd431cca476c2088e6e9ccb46ac6a24d439cca46ac6a14e65a3b63992740ce81081a3a628edc413081e39f28d5cd57081a35328d2c67b05b9468e2bc80e30431465e2968580a29f)) (q (ReplayFast.packedGroup 6 0xd3c5a440138026487c3a3930505f6004c081810700de3c3c7e0874f01fe1d340c7821900e621d41ca931f25de3d9c127859f035a32042cc85a90b361aac1c88b930a4e065c31684e5094645fc559809f013a2992559c62d051e1134532ce6b24e629943218b8f203a2acc598c33d166129967358b8f165e4c045328da11c930a4c70c4b8f9cd62e3c724501d9f7a4072982c7390e8221d4356872507220e64009933b249a041c3a7874d0a9a06fc7f892eb805e01fa960d2eb25192cbe960833d069e2cba960cb41066a2de2904cbc1177a14b453a487580260bec9a0807100ee0e543a38f0f10ea225c1788322a24739ac6afcd5f267a2e1a6afc34f06a6278243acb9310e92e3e7278d8490eb004c03a824f07221aac2cd85a905f6040c18292ef0846396c20f842508161c345c786510c82190c96b854d0946111c7248d5f0c5621d440c83d91c0335fc1498e009cb7395c6c284611c75393e1498e06971f004c03a824f07220e642cd92ef0a4e0bec03881031e1e1d1c178832308464d0403b839500b60b0432684f30a9a48fc2238d832582393c9048b8f1662448c5c14e4f98a22f8c5a285e9260939267058e491b7e398c72d8e611c82393c12283c90b8e3bd433586111ff94d0e3af85809dfb18ac77e83d8a5834b045f35341884a4c7a99fc45f1b094cf61a68a08a677004400b807ea07711a481d533584f61f3440353338c26111a939c64922fe4bd2815c04d18d53f663a0874709ba081c29148558a7a215440a4f3d813e14740df425f808e097a59bc5b500523f643494013966e40ac0098b370cc20bec79e92ef072a18fc98b9273029a3eea939d31f0e8e49bc282927324fa4cd279ec4fb166e3cf415e87410e8e1d3c3a68f752666190c2eb931f266b225c99253338e8e190c31f931385e24b328f0c34f144d3cf659b82bd1e7a13e41b54f3d8e82004c59b87470e9e1d347ba931723c21d1c25a8f3d26654b7e96f901d866a0d3c5a645d78bae099a7dbcb33067627a259acb35067627aa702c763203a196a158c5d705612cde17d8b370b9a4c7c1ca80130e8e4c4c99a8fb726724cec69c45cd8b9a37de2dd86009abf18343078e049a3734ac1388d1a9a17342c1388cfc966f37dc59b83950e8e4c4c0098d5ea6774cec1498dd504e6382299dcd6d04e636226fbcb37262634e499884f92521357e27c8fb69a4337dc6af82711a4137de13a826f1bed4ce669f93379bd209cc73052918b764a4299ac2a905814cce1758328966f13e400993130e8e2cda26ac4d502552cde98b839505d60b0419480e1166e0daa917c0e102113ede98b82c1064e038444b8b37846e0422535cfb72095299653581ef14ca2cdc1a7922e94cb07bc1168a6494d729ac2f5932126364b7e5cc922f867a2cca535ca6b066a0d3c5a74a658442299452951db9a0a10346854e858826103c74251898bda17ac515502f89c610027dbd02f26513cbe047918897fb3adc7dd4b73821e16d47cf401380262dcc07e810517fa1ab43a087391e5d2ff635687410e8e1d3c3a68f75084e190439c83990e4a0e445fe4b7397262dca79ecf3f084d2dce3a0873916e61ab4797c4b50e4931ae2eb826896e7004c27c8c6b25220e6496f83950026109c160864d16e53c3e2eb8f3c98d7004c1f387390e821aac39283950582193408280fd07220e640098f1f084e2ff65b9874f0e9a005400b805725be08642a881be96eb19b43484b7389c24be25abc66b0d211a6e29b864b844231aa009cb930e9e1d043a687390e8e192c7ba82bd057618f431f86411e1e2d5c1cc92df002609a434d8f6705f61bbc9988f2f1a722eac1a78b708d371aac34d8fb696af192c32087410e8e1d3c3a68f7507324b7c8ed8d43079e12d45fe464b9aa6041407e87410e7218b41ca82c10c96193435683990e4a149c25a922f0a9a2d5c27e86051a862dd47de8b7296af1ce43a087250a4e0e44052874716ae0bec78f86ee96af18b43028d4316ad3cbe7979331a65e09d41378df0a65f39541398de4a65b2dc41a689f0a64b39546f282731a714c561b582eb25493ca671d8d39082639525bacb7517862f0453985e91e514c4e1568395058148be3a7874d24a6476c9178218a60317b42f58be6a54f4a9c69452ff80523d6297ec5b31f3d4b2602180411bdd2e4e3a087390d5a4b225abcb57172548fe989923ea5df1d0439c91dca3c31d0439c91e0a5d71d8c8e9509f84424bfa794c7651e52413241bc837213d4ace9598504a5834bf4503505fa0be4baa81fc763207d4aee3fd87e3213948fe977923ea0bf0d449804b9397262dd45b889df16ee1d7c113903f8c4e417a632c28121392e5e94685e723a52e2e2f3865c96af2e2c40587bb1f7a29cc6328b5697274c945c3862717352e3e5c38b99172a4aec5364b8ba6264c543b08eac94d72ddc5358b8b166a2e4c5cb8b8f0a5a4b0481f532b8eca0eea595c1a7034a2caa994c7650cb50a7e140829ea64f103c6cc532593da2e6c5cc9323844e4c863b1905ea413260c4f089e9139e08840589208a63f1ce43a386a18d421bba98ec43909114c6e3b28657205e412a98cc0b7017a3ae298bc1ff041e042298ad3131636412c6045313a5de089410f898ca6231bcc0d385330a211ef63de871ca5d7296c19b8990a457089410f89908fff3c4c3ff9092861f) (ReplayFast.packedGroup 6 0x1947f2540781561702956c3bb100a18a495654058bce1c12a01c08b00153fd606a8ff4a35f18e48d74f059e0a2212a00c5e91da14ffe3b1863310da218c8cb50b7a16e4cf21dcc75b0771073610f81a703994536887914ca36702ac8d953ef8d7a0c8a8b5d3ef26ad3b3e3ac8ece87e7045c1ed88111d9a20ec3bf843307e645aa81ac75920694ff62078d96a07f18d481f53fb845603da9fcc22b220344042c050118eba035431985e920214fde312915ca7eb02ac88353f38eba17a490253f18c664c829f7c86102da42d29f6c22b01f24fae0b6886126ad3b660768ed8a7d30b449a74fcd8d7a0c8c7e692cca7cf08bc88d53e586a60d3c4f753e395420d4c4c953e1834a14dc0589036a7bf14e4110900ca7bb1da493953db813e113a9ecc5d90d7645fa28dc51b09894f5e0ab833f224d06260588188a7ab1d6429c8eaea7a7114c72553d18132026c30e53a5a74a36829e7c02907b94f3607180dd08954f2e33682ce9e0f0564783928ea793190497c53c781c64e3a9e2c6270a6e38129e1c41f22294f0619e8acaa1fb17ac3b190fca77f08ac95553bd9eba195a9ddc1631dc13f7e7ef8002a54b1b1c9524e0d84724c7a6c6ce631c1a363240fc81f22dd4ee630b851708994ede050861b05190d7e35e835ea5df1acc97741898a660622094c1291df1463614480e723194ed634f872484bb1f9c121866d021a1f243bf825d18254ece2d1859d0c0542862bb90a0a65344343da42df8cf60b7a1b8c1a506e145ce335810f22e506de0db849f0a413a961558268891708fc04b848b0e9e192475240fb8c4e4ca207ac0f503de03ea9a8c75d100e202444a887926a21b7a3dfc3a902ae1efa85ec75b034e14cc8d9442b8a5210ac289c581217a144a3efc7d50fbd4ec60588629053538361498e0ca0b707bc82d887a9e0b1d8c78252e38512026497147f1869e3d1a3e7c7cf0fe14ebe1aa8b30a3a71d8c8e99356a75b16842d282dd25994e9e9d38da4a7570d1c1a9823aa75315648a452cfa7524b3c50453a9868a0d444d8537d822e4df29d3ce7308c23a6a9d2ce6f08c23a5a9d1c74720560c9a750c5b30b5e16d47505269869e49a29d0ca2b069a2e6a9cfc34d145d4e763138629181d4e6e2d0859b0bfd4d3e35e832485a70b4c190441b8b72174420d8602807700ec1f6c5bf07d90ece3a782150e7a080c1d983ad0582199478f934f057d41163739044a7330f647eb919aa72f00e47614245848a02243bf524f85c2094224cd1fb1fae2d5a199c66b093107ce19982cb0d6a1bd40f98891249d07ce3f687f503e53c8638c872f0cad1a8e9ab8f2126551a5e35186970b4d40de1109036a72b174420050e78aa2439a9c8c1bb2721137626e848ca72712bc2365391836e0072776c2311e951c1619f8eec89bb083c26e47018e021c142d3538f8c823b4a8f1c5b523c54e36071848ca717013c97546bf8b9e1afc2d35389854a2aca218c0350185064e013843103260f72420c841111910de2b8856d011e184421b537f85d2466a217c42f26fe14f25fcc04f083e45fc272807e976b15b42b7856b176a13cc5fc44318ae215b421844938cd615b42b78492a29f15b42b7866b0a7a453c249453d8ada15ac29e4ffb8ada15bc3358ffb07c114f638a853c9ff73fec24953878122025c769442f8ae215b4306842e8863022c2185385839214fa9c1c56d0ade043c24a538188624dfe766885283cb079481d537d8cde0b3221ac60d086942fe94690bf09a14dee017804d00f9463696b918d1da51a5634a869d21bd4de61d886bd0ea14816111806524090676050819ca6e301649b853778bee17c42d353758d761bba707c7770c821624100848c9a4b383c70984111a494dce4d78065124d4dc62ee8404a2b701ac03488e4a1f70e0487d50d78b42166c301467d834a424c86b915a8cf319f433c8750a6df0bec772536d84360874477467393e201944aa46718ce619c43a8530984521d8498483baa6d7087405581ce893b1c0424e53698dfe0e1a581c2291605050e0a1814f01c9405e06d9016a6cf202c9b2c86322854d8e39886de9f531d947d45361877607dc40387ab0bf54d7e319865a955708a4555535d8d661b7a1afc35f1f812aae55580f8a51f0564947535b81da19349a28edaa1fb40a479345fb844643f22fac5f50bf54a0e0359282a6b31dbc1b186a0a6af1d8c8a145fb8bf6032a9aac7690e494d4e3ae914310be218444a88790dae4d46398865ca69f487c084534d8c6a034c852534b88024ae49a4c5d90ea14d1e2cd844ea68b3e2415a405380a6100a9a0c63517154cf61148eac97171d745c553058c661d742f3865d10fe22144239304a63f058c0d04dc99b923732982c83925114bbe2f386dea58b01f4024804f09194a56027807ca4fb08740558188a4e71a7c37752598e821cd43324b978eba2e5a8ecc7611f5308b47d4413b8bee17c4065413582c60db2001c13b000604d2854c76323b137266e1840d1b9140761a68335138d3fb63b187591739300e6018c0b0a662a5a76bc5eb0cb1354e35592b485631854158483585f220d216ac6c105a92e4e19f9294971f1c049624b318d8e49f2559c5dd24b110fe382843e899315c426443d187a23b5a532c3b321510f4e1e98fec90eb193432082c08027354c00946ab8d562cc45c346ab866a)))) (q (q (q (ReplayFast.packedGroup 6 0x3dec2968bdb0c6608842ba84fd17ba4a3442f885b108e20cc944886b89f62e920e3c57317c213f45f181c70bd233aa0e3c4fd09f618120c1c30f03822f4c0e3812d2546149c3a1873b0ae621ac5f0818317063f9c8ee8afe83074a8c2b9886b061e07045e68be10c662f4c0e3812d0a4e1d0c39d839523fa060c3ae93b517c5060e2b98a05068e086c2bb857317aa05642ba8bd9034e2f840c18d4f0f5a002443c85df0cb921ae18781c117a6071c09692a30a4e1d0c39d85751ef614b41108bdb14061d8c435928d10ce20348268b81072a47f41a593b517b90c3e0e3812d254615cc2ba830f189244947be8147189a3fb440e8c8902a2518a644d2a317ae05642ba8c89171244be1a192369913089c2958c891701313609685730af22f3c5c18f51140a18cc112931b03c6177c0048c4ca24b071c25f852723d13f9e2b98a05044a15dc5ea81590eca3222624c5731892071c09683971ea2053c0f18c4d1d860022624cc49254615cc2ba83971ef9312662481c7025a4a8c2ba8763072e2f5c40e815128c60d1c4354c49828e071a435c1591fcd207640e8a02861f071c09692a3179a20ac541830f130e13f45428a83260a142e27d8a6e861f4a8c2b98a810ec620ac0ac8fe7061e4094531430fa54615cc5408763044e1614430887906562f343198bd30e761d241ca91fd0696515454285df24e5071e95185270e861cec102820d038e07a45e68bd328ca312454186330ec61c942ba92a314fe3dec5e985690d061ab434f91fd150a1acc1a4912f061e449428581f110d551a6113834b061d31260e38c4918c151966308527041a08140e381e9254615cc5408c49839231225e9d2a30ae615d45e98be517b214cc5404bd397be2a1c2958a7e838f31842938573038e2f4ca328f5119e1519629381c717a651941708f72a8cf329c1738cfaa8cb518c2ba92a317be51942958a7f072640945c05465950e0e4c8128b8897bf14b429c8bdea8c74a8c2b98575281744f45824bd38e861cec57ec4a70e49071e0e385750af23cec66c41c799c64a8c2ba850917b6071c5ef862519e1071e2b9857525462f642bb8bd30a4e1d0c39d87250d061ab434f8afd17ba502c5c0839714fe071c1a4830ea3fb4a8c2b9857523f92f3695185730aea15e45e68bcf0a5a29eaa30c0410086163a8cfc00d233d4a8e9518cf108ae3362951c5750af23cec678846318913dee425882a8a37145c28d45478a8e40b234bc6b725450f4e0d983d307d61a5a352c75922ae3dea34cc6a50d32169aa2fc2bd112d5176174817d22e5516e2da845d0e2a1e1c1f0513da27a2bfc2978b16a20702ac8814135826a0ca2a2cc4071a85496e37e925aa8af02ac84f54558ec6197295dc281257644fa82cc77b20b140062a981b3200146ae02b91aaa4fb14cc93e504f8ec6413aa29c0ad1f61514634f8769261d513e055867ea19f433c0f4544d846202fc2b190ad03d1512e39a8741283e1992800c231200129ae319862714d55126075801ca55b1d6c956544795663b6c9b84821834e088428943f590420fd29e2c22127894d2642d9096a25b1d1c39c86ee8bab17549a446978ac606cc1e98439018211ba1a2c345225a222a2cfc59f0d2d1c062cf87008d7f167c35f53918b3e4e420a1c59f02853cde2cf8f36a15b167c85645f58b3e17d209dc59f027541fe2cf907e8d2b167c34a53778b3e4dda5fec59f17f94c662cf9318a5a3167c96850df8b3e437a640c59f190106b62cf81aca2a3167c8a851378b3e44da878c59f21e13d162cf8f44a19f167c8674f558b3e3d52065c59f01953ae62cf8eb89d6f167c75b41698b3e05a200ec59f0039169e2cf85a6a88b10e4a1d5443883a1802447c545111d510629391fea6a317a49a84e938b663a4a85cc52d217150fe299908ea48317b492052efa87e11c232fc2210cbd40d611090349ffb1ad47fe50fd8eba4bba22ac22721f9064e22a8192a61f1bf498746a3845a1a8a581c0d516053bfe1548efea7d30d649f453078ece4c1a706c35b1c190b4e0b382d29fdb1d9c7f6449d8a961272072c59f01c93e3e1d48f8e9f7f08847df465f8eb2197a1e9c54b07a5417e1da905e9dff185477f512f8ebe44ba855c33f21551b863b086e0a87f11dca1ec553089d3d7e0d48f5ea877038c7694b1b815e189c7c542a396363cd415154398a5a21c29dec757277922d612b85e911694ef69de90f8a86f1d642c254358bd21972a19d36907354cf63ad933ca8631dac332532b84524caaa17c545089d50b610782b4a85708b45354185826201940c254298a6e3ef27f1c7570c4a1c623d4c7a90f5a1edc0b68fe2a7ef1d5c9fb46478c8e0ad280dc2810c6a406c32b54278b3e04ec7ba542583521bdc1bb82990fae1fea9aec0290b6a3dc2374d35d0dd24a3aa11c2a5058150864db862513752eee5e28a730a662eea8eac02923aa0f7aa0fc59f0e061c1c9bb4e8f9d1e19bc71949518442087c10e8950a83b05bc363926ea83716d41ef4e37882238daa0ccd37081a34f2a0bc40f0826391a350c7690d4150562098e16a36b0e940d391b4a8271af4193522d8d0e1a1491651af8ae246baa02c75d28095046112932aa81f155c8a4540d869e4762981c56109893ff62f6833d26053f9e1138fe6951f16bc54785c71ff9502e1168345061d49b61a8926ca813) (ReplayFast.packedGroup 6 0xd84911833f0d1d0c0e2dd84d30952333c33583030662516c669433189a6008c90f8c2a86070b847a742fd805246e4407415386622cca016c02d02a506661cb82c68063174c30040098062002408f83e30aee15e418180e90a4e109c0adcf1f08ed023e8fc844e80630c0c004811f07c6056c35440098606047c2938009006201340cf91cd08ed00261818255068a33ac2c7878b023e149c3a1873b0aea002425e84a51866104404784670e4a33d46718cd919e2142438a8bbe811f149c3a1873b040a08342664009860609541a28ceb0b1e1e2c2938515069616bc0478c39001204b421984c523da3092004c3030f160d1467582550b1e14541a5808f1872047c22885af07b2205c43785730aee31840048199095230742828c350d9619ac17e408f868a1e2c0478c9285fb1a2c38682fc811f008c181825519d6163c021811f08a216bc1ec88110792149c3a1873b0aee08141068575025a131424891ed085a023c304877f0216128433385a5151e120c266c1e90e4a1a9a241cf7f099a183424146098a4e1d0c39d85730aea233c468852b0e4a2352047c0850c121334047808b190630f478e859b023518262ba857923ee113c64184830b360a4c78e8c3c885b04b4675830304aa163c08f84510b5e0f644088781237a008c02183c901ae149c3a687430e7615dc2ba8247021a1dfc219842d0f92199c2508011002e1c94353944d0cca306a216c0850aea15e4304842d089e337a219c11f08a20f6440b886f10361e94173866d10a21a440e0870d0d4d0d2e1a28ceb060609542c785150f1615cc2bb8cc7185216b4021918b192610cc0108c9b048e0b9c086866d0e261e7c444834b026d1c4e1e480d70aea15e43c0877f0f9221940428609085a113c65e451588221034614434586061e2c08f85270aee15d42bc86ed0a2a3ee49d990d70b720d1426246f98a123362354d26b023d1a9e2b9857517762b74296852b14f114560cc85730aee1bb428244d38aee15e420e9394899b15dc2ba8c9f07aa336a241c5770aea329c1ea8cf6869705cc901868e867316f433b916705b50c0e1a5830306710d2e8c5834b04261d24219832905f611ee8b083688867149c2bb857507aa0bb412884c4877316bc0148f0086c33bd401491b88697047c29385730aee0ce41b1830306c214141f1834b006a11da1a5d18b0a4e047c8a283e30aee15d42bc824f0b3616741a2c4a10032483a19cc251023e149c2ba8579049a092c7b99108861f18cc3b18fff0df2196a17fc0d50c6618947c541c7845a1acc1a241838d661d74a00411fa546149c3a1873b0ae6071c08f8aff23ba071c2b992a3023e2bfc0c191ed092215d45ec8579179e15dc5ea856917a62f940a88393071e1bcc5c18b5d0eb606a417f8a0509fa2f8c359830f06720d5c5a283b902ba201c4058803108e209459484d308f6145219cc5731f3a129427d921f0a824ad45d3430f842615cc3a4832b06720c3a17fc3a50ae615d45ec86f30af22f3c2bb8bd5042615a43a48159044a0bfc445832b066e0c3e1928b4485ff201c4058847104a07ec266847d0a29060e0c181c70ae64a8c08f8aff0a4e477a0c1c1c70ae64a8c08f8aff0aea2f640c185270426081410687490af22f4c0a8839303d22e0c79d830f05ea1a9c17f8be3064a2d1419c8c8b19690c3e3a6873b098a45e4332411f85c2149c187811f04a2462c262411f8e761d0c293830f0e4a2f4c1708183040a08341a581e91e9e167408f434b8e9a1cec7b48f6e861f149c170830f05c215cc2ba92a3038e2f642bc8bd315021aa418491f104a60d2c0078011089219d4622850918950d2e0e48c60861f0814106830923e207a20e3d2a30a4e1d0c39d8575038e0c3c5e98f7b0696120c8fe84330e4a1a0c34f946917b910ce2ba92a3061e060c0e3834b090647f489784330a5a1c4a3e0c3a701b61f048464713857a242c0328f2b1865120e18785752546071c1a58bd3072a10cc1a6923688674bec531434ba3ca261a187c1c7254615d4187834b103a0d1ca318393069a212a1a5c30f038e4a8c1cb839908664b3c5c389e106962b8a219c5270e861cec9da430f861e0e649518575072621aa187c5270905071e29381c7086620cc57d83990905071e0e3872b061e060c95185730aea2f3453f84fd0c721c4c51a882b16fa0ae45314b7d9e8e202c43191430576242a415d2a31055120e102820d1ee6462c0f441c7838e20cc21992a30aee15e427d84fd246e2dfc5be8b71170e17b43af86b3211607bc2414afba54615d4435d23710972e042958b88906710cc1df8cb28c23005403e443386560c3c0b992a30a4e084c102820d0aea15e40a3906503423cec01584fb0a82040c0629227010a318466c8c8f199a184441982e10732000c5eb879f1d9a45f4219852b07e22eb2419c83305d247c467a48338aee15e457d8af907e22baa0e3c30f254613f454281c7105720ac1a78a6290572f4c1ca834923f9071e187882b2546060c5e984fd150a1acc3af857514fe20cc531839523fa071c1c68a5d2272295c7958e0c906708b441592a309fa2a14359874d0e7620cc979430fa54615d4296830f1702503427e8bdc9067177c332430f8aea4a8c29681c110962f7c1ca84fd23fa2f743598349248221aa0e3c14b0495060e9518575061e07045e68183038e)) (q (ReplayFast.packedGroup 6 0x324c0998cf9186a228440887e7077e473c63f847b0b3200341858273244631e48dd8ca4860713242c742178d963b2a102c2fb1ee504ce099820526de33aa102c5df02660b843a682170e7608143328c1b1ee6498c0844133842604cc2ba8577060632641ea8cb5023e32e49278cab196e0cc467580d70cd60f341708f6f187e22944088c95190e0de4129800f0022471a198c11f0e921cec377813319720c0c64c8331196e1c342cd8ceb01ae15d42bb83d5196a19ac1e68c930b7e32ac1dc83db08a23bd44088c95190e0de477b8019051d0f6e08785ad01ae19ac1e68c150ae615a42ba8579088e32bc30684531dea204440a883b0f9221cc19988d71182237c46c862b0a1e1b349ff43b980121594673433999ba2042198c59b19d604cc0048ce7192616fc65b8cab0662079c2b18133187e32ac65b811f197233ac2d680d70e921cec37785750aee0c0c64c83d5196a19ac1e68579088e360c65791fb0c1a20643e288e10d12237a198c0d7026615d42bb830319320f5465a811f197219ac1e682e10012339c2b9856708a23bd44088c950b26321a181cc9305ce04cc181811f19710c0e9318c930bc60b9c61c802126de33ac17382c9048e0b842bb85750af209447b98cc7189e519c1e3841308c2473c63f85990b361674006800f0022113c250840919be33e466a808b0c1a0fca17cc00d21c504ce099821385c23b92106c00d04d104ce1708ceb19260ba43c58f2b04ea30e208fc009096e339a004d18b042604cc0b98573041a1d24004873b0f161bbc2bb850518c2047c0be8ceb005209c42164213826605cc2b9820d0e92002439d878b0dde15dc2828303094a318408f817d19d630a41388432823f1e2c08f8451041a31846758009042632ac1dc881710de04cc0b98303197247b464c82e70cda22dc65b4213826605cc1068009023e1cec2b985770e920cc2099c3db041a002408f82130e7615cc2bb82050e9204cc8c582f918520684198c3e3097649c217cc78b041a324c8c5813319d6002429382130e923d9c65584c5198e47b41748325193619b49bf88890fce488c18683f0826704cc0148c9282670cc41068ceb0b5e047c2288f0110361e941eb83db0012149c10987492316324c0998c790f16131417c91ed184a0c947e34133841a324c8c58ceb0b5e047c2288f0110361e941eb80090a4e095409984c523da0be41388c9885f30024086813705c60b9c65c413380121d241098327041a324c67585af023e1144780881b0f4a0f6c09981c905f20ce40868609026e10341718c27222232b219ccc5318790be6004874904260c9c17c8338826704cc001810b021a043c170867525ee3292198c3d707b6462c649842d06621452304c20d192633ac2d7811f08a23c0440d87a5001204347cf813305c607246298c3e8a2b102c1068ceb0b5e002408f8527228a47b41388cb9193213361738fd4885b324c8c58009023e149c3c5858f228a13ec219842d184d10ce10980090e92462c293811f0f1645148f6832507e33f1c63c43db99260834004873b0e9204b41f8843307b6129c3774433825a0fc48f6820d19d6002408f840b07c610cc6558c990b5e04348ea8f9f03920b9c61f8c53197110ce106827519d50f6e09683da87e30814109805b001206843c5830287b70814109805b001206842b985770a090c0e1068009023e149c39d85730aee1d2437791450a09083690f8303097a002410683db099a30da1edc3f1060612f410683db0866182428a8c608c130c0c90f8c2d23ee3b1c611829318391456004817d19651336633817d196d083618184bb0e761d0c2938725041a0f6e1ed871519e10836181811f0a4e083425e82050ae6084c004921f034215d489581e908ce0fc437c8a2287e308141098303097a002490f81a1094a12ec08f83e309a6149c3a1873b0aee15e46678c63196a30d40be84cd0e4a284c50d83f113f9133618184a5097633e438a8cf688670c0c25d873b0e86149c39284bd023e0f8c26980090aee15d42bc850917da2efc5fd83f1195a335462d82e90cd61e8442088b687b70c0c25d8cf486074e5c90f830286973bd440887e7021a0f6a181c34b042600242938331098a47b4181820503420d142198c5718d2315433682e528b6319a219d1ed001210b465c8c990cda0b9ca2d8cb6885b47b421682e905c632a2216d1ed023e11442b985770aea10b4085810d094230946548667081e05f42da8ef51fbe205c0e0886f230244aa216c11f08a210b421987e707b6120e61c8cfb081e05f497e4433823e11443cf8811026e3bd40be8c38885b047c2288c25195205f41b043db8cda488c2da8ef506c2205c19f91688697084c00487490a4e0cc426291ed064a32ac62c8cc719360ba4086866d069610b4614817d026e1e8c44683da885b19b4086800919560ba480a8c71061a304c3f3888907b722dc662434b98b2009478f8c40868b0d140148023183d0d1662c802118510cc608f852718a611da181c4d3001232b465d8303097e129c3738c5b199e00a40878331068a206c3d281330392314c621434589a6316c0148009023e11442b9857707b6102c282921f1f390cc626985730aee05cc0be8505084a30aa181c4d319760024656811f08a2149c66a85b50606131462d91ed1dea0ba464e8811102e043433687e710de) (ReplayFast.packedGroup 6 0xe7a626c323112d1b7e3ae86de98971d7c3aa8c0a8e0f02f405b8bfc8e070e1c38187068d5f16dc25686ae829305249684c4982fa373a3e2c7c5030d301e06e90f097cb18948944a95980e14e42958a9496ff0ebc0c3821917c922de76e88b68c3b1cfc30e44cd96fe1332622ce3b0daa39ca175c2eb070d30f605a8f368e13186461e461d8c3a1b020dec7090379310e26480c8988306d409b8121070d2e0600a8b80987f00242044c3d87020a2a61cc387073d30de21e8ed2890b136c2428136986b02ac526458f8eea163a619c3e3084d30b678e8599259930ae0048406985319ec1324bdd8e422f72613c3590d321bba5fdcbfb23b6104c9934c25872a0e34611c24b049a003c9004c2189b204da60fc0bb11b1306660c8426983b0c9c19482eb06d92e267b992d31e3a0e3c5c44c1989da4be260ac6bd06b21a8246fc24b049a003446f4c11877209aa5fdcd8f1b2610446814bed862e061a0a9cae502a627a25f2c7030b4d1b0e85086c30b4d2f8e29c8a4297c312ec26247078e0e169a5d2c28f0b422e925efce9b0daa3a5a5eec723030d2f6e2b0847497b318a48904bd78ad210125e9cbd31b8a34642078dca97a72f4c209840d1a292f4e68984111b811b0636286c10b4d2f3630b8186974b16943644b898b363e5a5c0c01902e12dfe1bf813689ab082410780e509aa3d025bec3911f112dce8b1859b1e3904fe100820f027e06825aecd011afe103c6c044db80ae136a04cc09901dd2d16598850496673f3c09c4afb9c2a386256ece831cce35242068d509213349448494151a4d2426206840f1a55065605880af121106360c68195026d136626c8426951f069481a4a719dbe39aa532c0930185286e3368a8e91c3005497248df8b3209aa394c0930e51236613590ad1d7204da46bc4e320f5235639f87350ddd23460ef81d7026d233e27090d4918f05c409b450f9d6e143a462c4d9080522860c7819b026d223626480c4911742b409b486b820a03f409b41b1846206c40f448658e0220aa428c6390901212e1d7839107021df42294841813e04da41bc42d05b520ce7e0835f0b9e180a415c617089d209e8c98496901f13f404047c58e0204ca3d1c3af283e061a3d0d151003a128405b879fa72211040514751875a1de4229474d8a7214ac5384749837206d400e44db89b6431a3a1c09f08991cee41b8f128257059c0954713a2a2042237cc20121011b361d88163026d0a7e31a829e87e708c41f9413f827e052407246a9a71a4b12353c4e528391a3e7d384708d17039415a4681854a4eda33dc05500a204da33cc2091e723a9c322848c8cef16d47f0467585ce488a338c8511ed6506a304c169029e47fa2eac0ed1ef1164e3af92871dd64f5a2c7c6bd253d15e606a8633214915de92e8ba90c522f222bacae5071a2b62004c009235515ce00490cc8ad300242ea45418012433a28ac009284d143e00493e689a70024771419180120642266c00925c50b7e00482de899700248d244c980124b9a25dc0090cf112b60048670893300249a5449780123db2241c00926f1062e004818a88f7002473244538012485a219c0091ee910b6004867a87a300241e843f38012446a091c00902450fc60048a6487b700247f843b980123e521a2c0091ea908660048f168233002408c418780121d4209bc009043104ce00486792461047e01590ca821f0e4c12640d7801246ac202400981ae487c09b800918ba33aa022c677104d002609b811f01ae109467585af0a82333460c805b026600246738569097231840148345096e128c1ef8cf519c6204440d88170cd6043c3c0883b0f4a21bc24b833302724dfc5ab84cb034e086c0c387a7109a1e34838804508fa219208fc13707ae035c0048ce70ae615dc08f8505032e12dc25181730771047e08f86cb0012339c25c84a318c204dc0998cf525fe19ac67143d589f208ea1e6c5cb0f910d16099800919ce3f7467184ad23da33d410b8ca2866316742ff42178b6a133206bc0d71966085c08f80d702660024673873b0e9230cc25a84a309720d1419883cd0dde13e426983d5198e33e46348cd5021e120a1eac6cb02660f5462c8c6318b619ac2078f5887ab1b2c09983d5198645cc2d88cc487ab04cc2da935d28ba333c652840f05e226ba1e6c11f0012339c25a84a309720cc42b982170aee141420583b98266318467a8ce316e63302198c00919ce12e4619817d18c10c361788ee4860719b418692231dba4dfa10bc0d70012339c25c8f9c81af035c09bc00919ce12d466040d7840a4dbc67585af192604cc0048ce7096e128c06b8c1d0d02313c62584131f3e05cc17d821681af4dbc675830310361e9409b842923ee4dbc67583c70012339c25b84a30606204406b9461102e21bc40d87a50b5e324c01483310266043c09c82450382308417d8b57077e1c341d140d781ae30e461a8c37184619ac64a43039142229461b4137a6de324c675800919ce12dc198810f05f616bc01483c701ae04cc2bb8579027204dc10d81c3077230e46088c37185a19ac452860d093220443e487110e1e090c463830311890ee617d88a10052043c1e3946110220914099813702e604e40e0800919ce12dc10b8cdf192e022c1df877f23ce091c6544217882604cc335821725fd0cc617d800919ce128c25b936f19d6))) (q (q (ReplayFast.packedGroup 6 0x368468382731ae10ef61498d291c320bae1398dd8832709fc9db8fd1218611c47358109002608fc0c9418b85d613d4175821905760214332863f0e9e1d1c90e82bd19020ef4931818a877b086407f86650c7a1d3c15d84f319110bae10c80850cca0bac177926322590bae7b3821905760af490e80850cca0bac31f92630e9e1d1c64080ff020e0ef40c5cc9b03163caa1decf2b0e9e1d1c13f93b725ca11c4735809d026e064c03b82f1259a13845c04193974e064c5d042eb8432021433280131e55021610c82bd05761cdc3b8808502060bac6ac8f67040a0dee213927b1ee63c742cc8e9718c22cbc13382731bd10bae10c808502061ddc3b8876b0e7a1cdc15e82bb19520bac7b3842706f608141de447d965e099c72382731bc50ef67b384271c8a17bc1de8b2e86f708141bd8d3685d7086415d82bd0e6e1cf43b88085020608141c342a3840e0bac05a80bb05450e1e7b38ca916e6041423e83868b8f0bc461c447d9e3a16647b9842708fa171c9928c6104cd171e7b98c5d165d11f610383bd18524cc21decc2d06364cc21c3cf67070d0dee597837b02c605bc2824387870e109c1e48f731e3a314c17883050b3230b41338b2f1a3a348c69a8d411a5e344412183bc86f721ac19281d506f60e7a1c3cd3d1ece3dcc21382f1185a2cba151ceb91d6e0daa042cf670109071e3a4839e810b086415d82bd243a1cdc39e876b0ee21ddc6408085070e06c6213931708fa3b140d884711cd62ad45b88ba71742036c31c82a304aa095c59d82fb183a13940e3447d884e11f45978e568a0f31741064387990205e42cc83871e560cac0c5d31303150e1e9318e56810b086415d82bd243a1cdc39a873d0ed61dc43bb8c81010a4c5c83a8427070e4edc02185ef0b8e141c6c045c78526141c7014043a0ea0e1c9db8427262e010c2f78507079232646c48d771cb635fc2d585c704e6220c3c58d6d102236341068c9505e219b46bc45ef86562cbc23ec327064a0bc41064043a76e109c078847d0086141e76281b185f631fc8e791d7073a003c2cd81b1287a112a021c2931a46382472d8c9d008616ac4418e93102205cc3c0927f22dd11f6149845a841b093412585990419116e69482751c310e1e21384711cd62eac55a8b71174e2eb45d080db0c72064c13f829305020a8c5aa8257070e2cec168883515d61a246d2408584320aec15e87710e6e02140bc859915d232d46f7827124c63912042c2190ca20aec15e921d0e7a1dac3b887770e6e32043a98084877b183c50d4193956a2dc45d6909d1e6a0ef2042ccb5010a4edc795817924c60bc42cc92cd1936062e5978077112d02161e480ff020e0bbc79581790b32166c57480851b22366c6d28d710c1a090c1388d851d8a0bb46b48a1b1af502162388e6b052602146ec926304e2326a042c02f05de03c41468085002a027409b8155031601dc6af847d08b6009c0c9445ba4c638ea0c9c5c70b560f740c988111036204c40a8ecd0f221e0c43980b30bde070491f845a88fb498c725445b83820f24306845b086a18ac23e8507034e46d42998567119a2e0c74a922d1f7d062e03f8c6318ce062ca204cb59b424e941498f2b02f238642cc93b724c60bc423892cd0d563952659c44f0a3211da657c09f2722113a656ce7f1ce2103474b4c81990232a67b38d4299033d9c07f81790b32166c5748c81195132ae6cc82931c2d3206017840b24c63aac95a88971142063c64093da995300bc79584711cd60bec2058eab1aa53226146809d1911329e010945c994b119c90a4c4f9aaa35225bfc353069a29b210ccf1f04311bb61a9834d16f10d7e2d987151df9086615e86610cc608642f885f7194e3ccc761800f06be1b9426988651dda313a1afcca51ece3b0c00682bb20ee08642fe8ca9194e4c5c2fb85f10cc6198415e84711cd60d7c55a86e50dda2dfc1938b5516760a0412b8dd49953329c7998ca5043217dc2fe86630cc20af47b38ec3001a1b946278eed239249e492882931b224ff468346178c2e1c2a1afc4711cd60d7a653c2190bee05e2652c2190cc6198415d921f1e6617dc2f886e509a62dfc651c61905150d7e5b8932d066a0d7c59d421985763b94761800d001e41dc651821926de487c98b8ee505e20c82651d21f262e4dbc0a442198432327e15e945f06d6326a64ece011c81326e7038d850526395a64ccd231a7e0a4c6804c978046454c0364c938762169c360842d2599086615d91750cc63b0c007828d04321694772921f262e00348e58c971926435a64bc2d107220e3c8eb8320992713842e74c8f8c32061a645d1e113d13226450924c990f2bc47de8ae0918b00244628136990723549ba849898f31b1c0b7832705da4a925fdc40108062b762cc919492132fec484829315b931c617881bc98d308ec1a793c098cf2e9c5d68a6f0a72318e5d38fbd16e1316e62d837f01ad3186102931298bb0bc417d83248d93003483b45cf8b9e1b220a4c23702923eea62dc28b0512168496c41c797462eb45758b711756071c5d349f593fa277c4c290bd13e93166111891098af315c17282e91b69315e6e88be185c638ca3a8c39f25c20e8a38fc779075a4114357871f0ea12a3e04e9242895b02ac5474211895a2f82101c20304220682175c3a305d60e7a62ac09d051d313e2f887a3068a) (ReplayFast.packedGroup 6 0xafa678cf891db533ae7158e27081a38ba347c68f184d20ae23b84710a2e20aa673cb790bd22dda671cba718a22dc266fc6b31401191e323844699b3336416342c180860b0266ec55508ed336e32692f8833b067476d4cd9a0fa0afa14cc0b1053133561fc843b0b4d334e76d80e88c8b12249c686451fb52f360ee81d5026d04965e6823a824304840924cbb86762d4239ec74b0e7a1bba5e6c35319752b8e5e68ae2999f184c2234ccd95e248dc5704ae393620d345714cc7847617b42f48af299174c046454cc58c2611324e5c32f139526fe2f48a0886830d1c1a0832f137d32ae3b486ee979b0d1c1a089e08c27184c5e64b91972232aa241c82b23d6120a661d02b2719330686f938c997b120c608469d8d3a0d12148c489090e4454100820f052132ee19e89a8985b30b49db4cb98a6e29e265bc5ed0bd62e6a65ac34d066a2732659d11514e132ae42c818699532e449dc81868d1f16842cd85a50d1d329693493a0993f16842cd860099334934906907e992b4e7c5cf4c2da22a3b7a2d1cc2d08ed0cc62d18330992317ac2f68a9c937b0cf41a9897f138e26f432f89cc99172eac2f48ba899132a0c2f48a8499033d941dc4c7f8bd2258a54ac57b15291e8e3b887a286070ba4181434b85ce0d2a410c52d104114be29792ac98c7087c6314671805219c233ec53b0cf9312e3ae8c4a8a8f1db42a34c7985e20de42ce859b25d20a3a1dcc255077131a610e90b698cf16d49cc4c638ada46d2630c75d2041316e1a98952987f003c7ad40efa2aa03ba538c45114e130e69e98e56985b50bc238435786ae3f02615ccb308e1309e238844f180f152c23b4611801e18425b9cf1116e52fee5fd89e9068e2b925fdc341069a26d25fcceb906492e1e5fc88e106922e1a5fcc8e115c52f5621084c4977f168400a826897770d3c1a68a109733322c1a6835317312e0e5ea8b8324ce2812196d23706590d0e72b8e3b08ba394a196cfe513c1054e0a98343136a0cb44e34343866e0d0c5674125824a04da5b9c9e1066a270a5aac0190372324259cc7710ddd2b76536833d14a5141e28389ee83e72bac5d58b55175a07cc59d4ab98a6a2b7212bcab904ae2d0256ec75920164af2361c6c3030d2ad665284690989099e0d291ae84cb099c56e82649437027c22449df8cf609a21f9c0b5017600721cec3a307e60e72470c341069e08ea466c1591a8d231e11880bf021118fe9e486648b3f199431e863f0b3d220e1bd8fc090e74b2ca184835a8660e8a40ad12d0cc9071e85681c68d331dc4332863d0c7e1a64896478384aa099c1dccc7707711d3e0ea886a8ad315a4615474d830e12ec28d86168ddb1bb44ef834f13f51d265dd874d14f214b45df4743847e0422328c20701463ae223ec019013e11f22f7c0b5017617ba315d387081117be1d88eb9003a04dc09283288baf4e443a14531a62e3eea283c33b167111ee05f82311e664c5c83a810908f6301a277d0751e663d2c61f447d87b6231a201c4e508050ef6298852d174d0e1e98c931685af05bc77c85a705aa0b5c1ce436b9b0e4df46bc42bba7560aec1a0834913d90aee15d823a857b415c28242bb86a60d3c4d642a3a67e394a10cc15924d905967548c68810b3a5c2098e708087086404287710cca18fc7a1804309f240ba0a4c69f26a9021604281050206010c0a48f731e3a166401a8205060a06845fe8165012e4f1a0c5c4fb165d05a639e874f0cc9059602b81650811052610c82bd02d20db41b58149010a0dec15d804315664c5460e80572792199439a876b054505a610c808502060dec15d804315663c7401a859902d2517c992416996620c9c83f8057012e4f1c2044149810a041407e82bb008645c40a480570999052610c82bb010a45c408180950292458c2d080fd2192010c2048169020a13320b4c169006e13620a4c0850576458c8b885a101fa0254864810518b6010a027c04f083e4baa042c21906f6010c0a480850ee23d0c332863d0c7e167c377818b09f22fea0c5c4ed080a003463f41498316010c7a6814909f62fea0a4c23703164c5c02190751e66002408480dd02923d3427784050b32473a0a4cfbb029231f2042c18b262e08641bd82bb00862acc15e8c1d01090dee39b91c2810b327c02182bb276e4f1c0c981b1010a10220d8c00d002a3bec12741938b32168496e824e810b13847b3821905764edc7358471278e430c8ba818b1e66010c55982bd010a2fec11b8c7903261dc4a25866511c22f5a0c9cd5f06d64c920c5c04302f200bc2cc8bf8810b41d408480d70b423f4a021c2190086040c0c580850cca0aec15e8f671e3a16f46ac82050e8e44b41bd418b8432021433282bb0086040c31f82bd1ece3dcc78e8d43084e16f40c981b10e8e062a0d8c747040a318469b912d165d064e10c82bb057a0214332804302063c742de874f0e8e0814896838683170814630912d08f9010e10c80850cca18fc31e921d057a0aec0c5804324f63d9c83a874f0e8e064c2eb8c6b041a19ec0098c27047e06c20c9ce971ab209cc6f9404384320aec15e921d010a199431e863f03163d9c65493170e8e109c0c9804319560ef428385d6877b0ef46b782731a090ef61498d2704e6375a021cca9084e41d43a787410e8e0ef42eb8c6b041a309c33d8013047e010a1dec193077a)) (q (ReplayFast.packedGroup 6 0x19842ef83b31d861b0c00784dd0b2618fe72b8b5d052643ec70345938ce62cec5d589f10b262e9a26ec477184e128c26e45f3a4b2350c7a18bd689ab135403289c11f5513564ac835311d90f8625c8d9e86f3158c8ff41d5841e19420a1cd1b04ea09bc6ed410f8402050c0f440ef89aa03bc1f0810f008617cc21340ef87c203bc0ea810f06f2396a30ec0af01622444812890686f30dec1bc8e6a87c303bc0ea810f075a0f0c1e0845106f622cc7358f43199e32a428c83e089b331c41d140ef81de043c021842709b213542f9ccd9057e225c39c8d7289b3043c1bd80ef03aa13546af847106f33e241bc8c4c89ab043c99240ef87820f0c15c83ad03aa043c021837b1e8603bc26a84d90b8e0e4c2d2c3950b49171e9d589b1069228222d2cab927560e241788323138a07bc2e344d98cca18f45478eff09b20ce226acdef1935127e3af82f687c30ce404d8c2081df199431e847101de027c61540ef884e05a4021833900121364077813683ab043c02181d50e721de415f84271e3a3dcc182803517120bc42cc84d50569099e24f921083ab043c2708267076607540ee83398cca109c00493c884cf010c06391f30c7e30ca087c5f9049a0bc478f8339083a1984133810f204e272c2d242678bf209341788339083a198413389cb07c2169644b8e65057d0f8620e83390bf209344e582f10f163b0c0078f1f0be6010c15c839507120f847bc80cd041e0c842d285c786a60cec2e3894314b62d448828b488b4b385c6bf833d19f226f21f0c3b300860f841a985c7044e18742d2852721ea22cc5f545a586a6010c2d2896c8c3b198c0218323172239ac4e245c7958a3e945b38f85050233fa2d2c043044e1d6484b885d0faa1694214885127622f4439d8abc8b4b19840218e6b0c3a27121f0cab9133e22cc9d385270da60f844d08a2913ae263433e88f687c3224c9a1885d07c24f8c9f089dc87c321dc3ea8629276245744c0426789c217e41268f1f083a17cc33186610816010c23b84711596301c2938429176a099c2ea843b057e324c1c483e106a60cec5a68a5b16a221c478943e187c20cf47c189db13222694510910b144d0f864e6897f11ce271c59580ab2069099e78f8471085211dc2938c07159617e412682f10f163b0c00783b30be6198c33085df00861a3c4158c2707c210cc2d282b907121ac4570832102aa099c1a9896d0b8e089c10d8a9892db4f8c4bc8b6f28ae30322e3d0db12da2b1454c8b670b8e2fba4b6c759212e21c4428ca391516214448a487190ba1edc42d884d21b63ddc438936b12d9099e4cf8267112626344eac21d11ed224e115822111c5099e1338892933f3e0c4c88a2f11f6397c51342678da6099c4d388fd1452214450942679316216c9a189a113ae263450686f504cd262e426899f130240c44c5499f909a1fd4838899f227e2752449c8931f063692449c89327c623f451494071445224e3aa86d71136224c431887726861c6c3798a1c9573261c50588ef140a4fd44ff49cb9e3e30b47358d871abd04964e581248f8318a437a8ab88b8f3ddc3e043398bf20934761801f001e3c7c20e878b05e2399c15f85d50672326a1f0d0271056171a19cce5b0d1e3b7c72b8e3b1bca3d247228e591c42392c1f083c70486172c33683389ccf17e41268f1f1b0e326a6dec67526fa36f2732d42d0641099e1d582669cbf441c50848738d5a21ca62dce5f069a316a72fc8eb069e23ea723cbbb13c535b602c907e987330e471d462b9d66098c0b7862b1d71340600b8d6c996b3e1c6804507996a141a715ce6b16e5385e5048e15867a270a701d1750712430a700c6190e1537be15c8d872185378e15f8dd781c21d0a2ecd3710bb1372e3bb907c9a0319cc6804dc58c6a18949de4dc184c20afa6dac3c30e12061a570c5a70b9e184a470c8e116f20d24570464f830e114c3274d9b8c9a3b6407693449b33123407590768bb32cc420092070bb20c9a6c7c64d1b011aee35d84069b0f0ae41c491749a5734ac5a0c33b06a62d025dfcd8306a62efa6b9cd730569360e5d88bcb178625648838a769b0303b415a4d739662083c7a086c5064d34ae4e08f829a1734ac685827504de35ca6bfc8fb134a276c4c88a2f0cfb0a0433e49c5938a0d4c69fc33b169127164e28a08977f23b44c289f713e6441c4fe4289854a0afc1c4828b177e0a224e0c33d1381271619e89c711ce27144e68d3f12fd35be4e0833d13f535b600a81bf0cf535564c0905d12f5354e2dd82f11aa31b041914005800a0bf26a7c2bf058e038415a4d47a22a0b0a036c02300d934fe06a91029a7b16bc2d98e609a6f27e42f489fa9a5f281c3128a0a9a57362468082731ad9349e4fc862513f9349611982c6970b497c5c245c78b8e0afc10482b49097019411190108d271d2472f468d8712212a2c6c6930b1a1a32232c42908c9348e2dd8fae9a3b18943ab927c9a33202443c90789a2b0ae45594d1185722672565c3e3216526b615492e493533c1432c434186822b2c4d6833513512b2e1a6833b15952b3633d90768f9f1f3c188432f959a0cbc1a389c09a0b4eac4fd8349135d33ee3128fe31eba196267bc77519ed18062e8860099f318a44e64acd959a0cec4d74cf78ee20b1a67ac12105b9272e9d5834913950a8e1518e3a858330ac1ed42bf8582) (ReplayFast.packedGroup 6 0x4f47c9840b040605843bc85f2828b03bc019822f02be04f47c98fa3028a07a40b081f2828b00cc09e815f09420e3c16f81d31f124a9c9d28f232536104c0a241d3806603bc09e822f02be074a16fc03301de08bc1c9818b05be4c7c35541f3806a4b4404b81d38406102c19c8d428317167c09ec03301de051c09e80ef006608bc7d181e91ee6062c2c980ef006608bc98f8393165d062e09e859303a603bc0198f93045e3e8c0f480c1263e0d0c0c5838b03e5074e2c98033027a0e4c0c5c04301de00cc7c9822f1f4607a406082030df23b240af909106862e8c4aa8bad16e22eac67193090e2a4ce20a2c2931ce104f62e7846901de00cc11782bf076604f498f818a827b04f40a281d301ca06322e7c5cf094211a4293815f01de010c66c8e5b0eee13ec67145cf81de0b7c01944a183ce00ca234c03303ce057c23484a08ad3082410a85688b3f057c7944567857e1dac0af907c89bb2b741a7833514b50ce67d186f9271e2312019c15f01de159c01984eb0eee0ce2019c59f09ba1284019815f01de010c2e7861d1a15173e44186aa8b3f159c205803302be03bc3bc8f430b3d168e4af80ab1501137601984dd08ed167e11c83ad1bde31d44848fa30df2231226ec4a10066057c07784dd0a02168c2348b2f11c20bc47da44dd82be12840198d0b0766149c077804306f63f042b384dd25be3ef456e80ab12720cf44a944dd88161de426e456781de057c1bd8fc1006612840c584699bde159a201c305074500ce02180c7006611b40b4c097086100ce077840302be05a4019804314ca434c048818c8807010c91d80ef0df211a49c784fb0942167c021815f23e603bc1bd8fc108062cba2cfc4a101de057c101804323e611a437c938f09f60dec7e080a50ef217cc27b85610a96360c19e8a55167e170459e44a182be4c92201c4031a850e063af86d685bf08bc31f428b8d823f020afc6630cc203bc0af85930b763b0c772800f057e0ecc86b8603027e114c1c0828e827f04fc15a415f81de164c2cf8ee50b264ecc86b84a101de08e415c83ad0cc619841ca838905163c7c272814d0b9e0684219815f0e160b7c3c5851b1cd61a3c328826f1b56377c9ae8dea8183030405c8eb68ca319441378d631a1e0a4c69646519bba37e41498d74894303bc2c984a10b3f16ec41944a18942164c9d980ef05720eb4330804309ca173c6da8ee50726031c64d44a18b264ecc07786630cc2010c2cf8395072e1c7c92d856109ca42cc23680970186434c00884a11569167e2cf8ee48c7f051c7a281a08b4b1324869459f8b26435c077838927660eb427285cf08661c2c78f8c068b2713ec0774195832a3e1a19cc40b24b23d0c0b484991a8503be2d280ef0b26167c19c840b0c7e1ddc33281690be600544d685668b47102c3bb84711e860dec0b485f30c2600542d143398c7e164c077877700860dec66c82410ca20c8c193820706720bc4682465181de1ddc2c9804319b219946e5859f0c7e04941c492d70acd18f632894172831167e077863d0b3d0ce63bb84e702d20ce231fc593264918f607785931b96415415f45938b26169627a80ee8b3f010c59280c68b2703bc59285a50b3e03bc3bb84f321ae164c02183b3057e16ec7618603001e17442299115089639ac6af863f196916962cf8043018d167e0778f1f19b9164e77280ef09ea03bc1c48777072a09042c483ad09e6137c2a190d727661c2c2198d530b9d159e6908d0b0526050a0b8c6b90d7503be07781710ee2205407781710ee2167a1c2c0670456401c9244211870a38020b8c0ef0dca19843b883b3030e05c415f821127de504c216820703fe083c9bb861907e108460778171057e19843b886e50766061c2fb85f11e3e0844761800f21f6360441588651c55084678f87710cc21b941d981871d86003c87d8c9a82e303bc2fb85f10cc21dc437287a30dce0ae42d28ee50b2603bc33086e50f461dc41d98187057217dc2f88701068a1b9c1c98f1f07823b0c9cb82f1001a003c00881bf02e2159c10841718dce17f4021845108ee11c4293842909c605c409b80cd0c7a19f4034868f9a2e35146ad834b1a6119f633e88f70676250233ec67d0676246c4a28903127a24fc1d581591d9d19f647e889313164d2231ec0430c7a19f434786bf13ee0cec59f46bf8456425a347c85b10c2262c0b6833b00ca22c452a467d91da0cec49d463d93fa0cec5a145a59f9a504c649816705e24eb2108c4e3042243522c9c2b901de19843b886e50766061c78f8709193513565388d5e84af45c46478f96832702ac82f8a5313060cfc53640ef8326164c0778b45112d064e07785930cfa095c15c8505166213540c98779024a0e4c1d6804306f617cc3328f43002a06c431e844b1cd616920c9d0d7276616ec2d385d1032649e492882931ae209bc68344d581de14143bc83ad04ae19f426a84dd8be611c43328f43180e00548f544d58cc2435c9d985bb1d861afc2d3800f0ba2137212bc0ef0b2619f43768043057234142828393166213546958cfd04ae0d4c4e0467d8cfa3c7c2c980ef00863dcc1d985051662225c3bc839323e617ca33ecf1f014a164c07780431ee61bb43bc8393018e010c7a18873177d194671f8e371a69164e99280ef0a0a2cc486b85bb00864ecc2d385d10a0a1afc78f8e5b0cc6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22cc6598e6b0a92191a59ec4f317310a1e15f8b3d050e0b443a38741258d228e37a875d165221ec45186570daa1c6226ac06f09f20aec00980431a9e01bc27c82bb002601d4195889705a601c400e80a12876040c7b384d49693089c9f844d588e213525a2c761069e48d21ddc06b044a1d942f5933507752cfe069875f00d2408a08ec11d00de1c4c0ed8cc8967b006400782870d15163677a82e90b1a205a189cf6700650bb6176831311bd18063028fb90065125e174836086b31af4655407f86b24d3a03ec07d00de01fa080c5bb0c0100160028c96805700ac92386110202125a09ac7370ef204d2599c0431f722cae04080328d871b0c8d082dc961b3e5c54781e895ff08740568f8095cf08740559002837f0e240df4ae18c6618d4560417b8b3a16640bd4add805e4a5234ec25518ee1a7255cc06f058d2ad62f49352955701941a992b694ef19b40868b3294e344740fb90fe87770d341dd40678446019c3b0835126c22aaa1fcc763205231821f2c43908de43741fc83e50e01135e11e84d709dd29b631a8f2701b6429a327c6130c9d0ec61d683b1112d20ce87d883294c336bc6df82931acd296e1a3912694ab45349104a538d5a4c3a511c75b0e3928760818e5a93ab0b9c91249cb854a0a2486149c58022005c03e49c1a15643dc5c9493b970a18a449d49bd8c4628ba4d6c4bd08ed186630c828c933f34c471784131c4d262e3989260928b10142738408927f2ddc53a8bbd217a2f2249dc627173922869ce8beb0c4a2f9a216c06f00862f6403780431a5d08462168211030d20b630993cc8f1f1cb436c4041808201b2383cfb30dbd1b766488a770bd229d2347c5e70db9175e31a8ff883a733c40e945ad8b362a3a298c05900390e0e72b82af9ab209d474b42378c4a08da129d025178108de5e281ada04a2dea0a6ca73204a29820a5c2ad17d9027604e8383238a33d2039cae71f7a2c7a037c073076603fc03781ad114101ce0378073016a02ec0a3820517f901be037810300de052c0a68f72829701bc0a582371daa3dca0c6cea1031a39e42d88e76831b16ac2d68e7a82c30584157894482c32c145f18afe829731d40378103029613f427d8fbb1f4608dc0b083ad00de3d9c021818d072a0adc01a87070c0a30a4127859924a6350c2bb8d211cad06367b9806e82c301bc081818d029601bc11b80431f763e8c0b0803525a20254129824f0b323b846a742538e82004c3a8418d80de040c0a5806f07360e8c37f803504a62ff42ce893a80db01b4011878e82970814037c07300de03fc0a0c3b3114101ce03783b300e6052c0a0915103190c0e2cc824c824f24fc5e1407785d2463a039c1270a6101be093898b029a1394021907500ee13f430282f1060e01cc0378f6702e6093c2cc859b22fe2a3c18185d71cd6322c4cf882d135a38ba181c12709ca01dc039824f0b3245fc2cd80430c0a01bc7b3817308a211c43478f0f133e0c0c7178e6f135b3a641a58dcc860709c41818ddf1bea36ac10b8dea905b3afc41682931c250c0e6e48ceb1d020c0c1a58dea933f39646dd92b51c76085c710498b9e5641d2093c19f024d25fe28c8a1a8f0f41ec15a8d8f257114762da8786824f08dc9178836811f049c04f851d011d25b60a3896d096a47fa4b6c4bd0341257e1d9813692ab0ecc5e6494594a214dc59149418766310a3d2c7a5246e24e249ec93d021124e665b8ce68f4b24fc49c87a4927f17b42f48bc0927b038415f42998c520a6249dc09516a919160718644927317ac5e1491b84362752484c203037e14642624837877e0afa0efc0c703be223216cc2d9106d14a637a900c867314a419c48c5a1ea23145f549078a7214dc4b249039222242c29a891684db0ee413647178eaa1c5a294d40b227a14a458e48e79bbe34c41398e2e918b43d4550853718190abe29a853b14950266157809891271d743ab8aa0910740747db4873884e2acc01940858b76021217fc75705fd21c605c90628b2715ec2c946158a9e099a159c615056521961188c1e84bb0b9c12e45ef846217ba0c1c56f03051d2e10e8b0c87eb0f241fa473d8e7a320a1afc45d06bd12163a584848cfb19341fdc3fb0ca11636437858c87f70fec33e48518156292a419c9ad030d06760ce8d8e903f089c4494815815e2402159c2b31fa11e96604923717351e8e2948a228e7708ac95f471f988a39ba32ac34f067a24e2324c5e90ca915a6100856887f30fe43248486835f06bc051470b9da6122432484068df3240429b893081d73b6c55980ea8dcf039c86f8ed28d8743640f446c1821a34c235dc1db03a20f6a03dc01100f51a3e104848d195d19f6073848c85b30ebc16c4651803a039c61b463f9b8637342098d1680071e94001461d8d6619522f9c51b1ec9173e669842681d7122424380eb18d5167e31a886c8b27312c3ac8763181d039e07394488acf3a6473984131ab504d609a83688943506c2da911288d319ac40f4411990209a21a1c5e90cb10ce689e8b2285bf06cc2904203824e3cf20f9d0191dad074e88a8eb31b1d062e6c78eb31db105960a38f9282bf0d3c4c8414597762e341a98e4681df0ba46a58e851cd2104473c4033806613f4077413d8cc21e8a019c033027a0e5c2b3413d81de00cc0a380ef006608bc98f818b028a0594077803302be) (ReplayFast.packedGroup 6 0x514a1180fb02ee1cdc083915f159613cc39186ad226e00643a982bf04c6036c07f805b026e028c0aa816f036a3c9422285a707ce28741968b82836b01d412785bf18ea167486a417789e61df207dc145061601c478780db00ea102c0bb870d0d5a294c17080432846457c081810701fe093c2df82f118ea287407d85a90266363464e83d91022205c3f3886f1b7a2d5c711417785c2051415f804328460c2c0818071020e3c3c8af80db01fe01d420581c7026e0fc40ea831f02de061c177824f0b7e31d450e85a90a3604cc5308d8d193a0f6440887e706d619d40b3cdfb052638920a2c075056e3f1457440fb85e23be47e340db89f2036c07d812b872a3caa07dc0fb01b604ac037804314560adc4d28a2f0232276c1c48f2a82331d5c08c412b80de03ec08180db056e0eb4195810701fe01c403a804306920cf40958a2d139a26ec1c481670726264c0a284f3145105164ee875d04424f841fc8a0b050e284a095c755069201bc07d80db056e010c0958389071626544db942112fa18d42f48657110a218c2798f13136904ae07d80db056e487c0a28393067a01bc08180db056e0eb4195810701fe01c403a80430256268c4c789d913920a0489f92bb02ce1fec50787d7050e0a64503412b8eaa01bc06d82b70c4a17a40958997130218d432b888510c613cc78989d68257487c674862500de036c15b812b12f613cc32f89a0828b0d240378043132a26dc4d585e919d204ae312875d0c6a1bd445186d1203503ee1a993ab0656036c1ca80fb02560dbc10d8103056e0eb408380ff00e201d4021833b02ee05145a88ac902ce0a0431a84f3181a4f145f5828717ee42743f2886325190516021807500e203fc08381030656036c1d682b701f604ac1ca833b02ee0cec10d832b0c4a05140da8aad050241549ea8b4c836b05141b783ad02ce06d20a2c6250eae07040fc8145115e02c455e41f98a4e452446241b58c4a0dbc1438ae1036a4aec82a8289158906d6560828120aa4f545f7417786de2b1c6078b4f227e0a040b387fb0fae1f8c14c909d17ce0a1c5f9412b81b6010c0bb812b275505de9d5833b01b605dc1c48b2c82ef036c1ca81f901f6040c0388075071218940bb8b5f0162368a0bbc0ff020e0cac1d682b7072a0e240b381f9020618943ab821f0c6a086c1438b6302ee223c0da82898a7238120bbc21b16ca436c7bb853321f21ef44568177230d0a1e8c6828682cf0064169816718e644dc39b8410850f0074328843d03aa4e8a095c38916d503ee06d812b27560e2407d8a5e843f0e2455741f987122dba0dac38916cd04ae06d93ab072a0adc1c9812a828b18d431281f8825701bc0218a9d14724f8c449811985021bd4312901b04e20a5c3ef829e81f70e4c06dc0fb09f204ac5bf821b00de01d403880ff020e040c143811906a6010c0da814501b632942798b990ec64f849f88d5f0c4a2b2c5cf412b80de13e40da814501f60d4c06d84f300de0aec0218ca51732089c9f8862507322e7a07dc07101fe0a1c787812b050e01bc02184f9194a036c4f6825500b605142f48c6110fe1f3413c40db80de01d403880ff020e040c27c82870576010c652889707620d3c1a680db132242b409b8eb90512028c214821f14421e7c2218d5f028a18cc53580fb03de429a10fc06f09f201d408380ff00e20d3c1a680db1322010c6528103050e04640da814509e61bdc0d48765173244cc21590271abd06d607f8071050e3c3c095c41f0919036e1a7806f09f20d3403a807101fe041c19583b1112e010c65282bb02060a1c08c812b143215bc3b283a7209a200c06d801d1d7244dc63986b10d8a288457486f710d218cc9e18a1081b7010c03784f9194a01d403880ff020e040c1438119209a202443c880b104a200c10f81a5069e0d3419583b1112e0aec0958a190ade1d941b783a7036a2884453815503f60b44152938901420a444d280db02890b469c8834d008601bc6528765069e1e7c0518d5f088650a40a28b990c66196c2a389bc836b1fd42b783a7112e1bdc78c8ad1059209fc0da81d5085250e459e41b5912e0ec41958137064a027c35880eb10d218cc0a2412b80de1b1c77c816f226e0b2409b88a7034642b451089910dee41348878374823301bc15d8897076218b416884d5003a046409181b50255135603782bb112e0b440218ca50372508c1c880a3037a10a41c7864709aa0d3c9158a2f13222884312943e89ab27b44f7898313ce1d7426a4647869a0d4c5bf8b9f172a1d5c26ac6250a6641b2143c06f09f20aec44b832b00e201d4169801d050e1354316c62d069a0d4c5a9462d93b60d3c4e744d580ea0cac03784f9112e0aec1698071003a13545988043194a487c1d386470eba17a41a9834f27ca33a44f286f50d6618b4434887b0c4a195a316c34f06a618b43198635028a266476d83fb08860672323c4d509f201bc64a806f09f2225c15d807506560b4c038801d050e135437a82bf16aa19f46af839f0c8e2e6489989b88cfb2d5427c806f057e010c652862500ea0cac44b82bb05a619f40a28b3d0c6650aa5aac04300de13e465282bf0c4a0cac44b82bb05a601d44f68b550cfa051431984f326462e625aac4f9065601bc44b82bf057601d41698071003a0a1c26a8d5f0f822e641cf8647820603fc20f8423222a)) (q (ReplayFast.packedGroup 6 0x20ca04ec3b3013908461d9821082970ecc0a547338766277a394c3b311a11c8e1d9888c8e230ecc680470f87663312090c3b302410fc61d983f08c270ecc30946eb8766333a368c3b319791abe1d9874c8d570ecc3a7469187662f7233ec3b30d5d19ee1d987c48ce70ecc432466f8766304232dc3b31851194e1d9867a8ca30ecc46c464f876621aa06bc3b301ad00261d980088ae70ecc2b945418766150228ac3b30a2906461d9819089970ecc26544c98766132224cc3b3093119261d991a288a70ecc2294433876610ca1e8c3b307a10d161d98344830f0ecc0c34647855a40aa24fc90b150a29ec24f8a808c7700b47f58071267518b60d390b8850b3fdc128800d050918860558a748c33088c84443579abe0d5c355460f87661bac32744d38766134a306c22704362a02305cb970bce262a117c3b3045e222a2e4d0090e3100ae1d9802a8b87102ca2c4123a22a4edc09145a98c8244546cc459f80de010c0da88968a3b13840744487855a41da1e6c5330de6201443b862514450f2e2f68b4486c30efc6c24317890e1c62188c3530c910a761d5859e84bb104c74b42478daa37420fdc3cb01161e12099c209036604ca0e1d183159905ee5598cc282731dc483e40d981b2498c6a440d9a6de39dc06c82051b2a04e40e083b305f63b148eb883711be371c156831703922f7473a413982723b146e34139a4c6352409c8e29040a3654012936f1cee0bec8e792af05ce19b41398ded11be0c2c7ab4139a6de39dc17d9263049a35240bd80d984e637b2046c67300d201ac477403f88260232010c5b10cda008428e867725fe1c443878811007e204a043c029078e19b40868461079a22941b081390e221c3c40888170436070c3f3886f0cea27548b2815721261ad43fc87fd0fee1fbc0fd87330622021c305825c811b00a428e403f8ce2085c10d87e713aa069433a866d021a091c01483c701b20ddc30787c9007e16a42e18f8e807f00fc046877e81b31ad41d48157021a091c01483c70ff21ff43fb87ef112a07ec3998c17250e03642e186530c160a7431d4245834a45744578eaf115a091401f81fa8b8b19b47ab45ab804a00840148d028b531efc44e92868b4f31fc4b0407980e201e228ec51d2835077e394886b03bd0f362d886911fae22921e4c3c907991696038807c87b70f6c975458b806a03222a3d28b0fc113561a99130899b266c4f989fd130a4aec4e844bb844e18949f8449b9dca4f72244c75d2869121e393878e812b025478642bd80de0af2089c20902250ebe1d78c40842b085441640858b7e0212222c619164101460288ea48823088448d409980a20262116c22d0af648fc037873a875b0eb46da43f1846230f20c2c34703090f4e1d985a4840306cc2a7908720d210e429283d317921d043a282df036e2f043ac94450922126c0738957176e123c11583ef040208bc86089f88403420c1e880b90952162a073c2012106039a1f3c42920e10f660fa91ac87631d743ab8bca865b01bc1b343218f4a3952180cae31abe30545b942f3896a45220dfc393037d0b0611e83ad00e201bc0bc92eb249a3d9c2cd82c085a71e649fd42d1924e02ac52042cf84760cf456742b3845e25b2018c5bb00610a7e14f853b0a6a29ca14fccb917890a662a18504852f15542824291841208040f442899b0a07246dd4053a0f6363c0298786850f1d0490891ea850b41dc0194277952a300a12dc77905721042105c20b21a612e425e809708da031a12cc2ff17dd087e0bc8032841705447b9416b82d60c820fcc59904d1075640e85350f4506d67d7939b1aa105fe0bf8cbb145d05fe1a9833d139905de34582c2828b0b1c15f8643056904e601481391ed63c0209ec06f0086349a091c4870566122208ec6e50279044e103820b099903fe1c3832481b70bcc08e40b38cd60fd2051c3b30975022609187a080e3498c21180db020601c46c24075a22a309a038c10301b6396c09b80a3243e102c0388c9d1e560bbc63a83c71a7a009c1708d8d07ba204440b87e710de01d47058e251bd236fc04489d5050a097203ac3c7052638246ea8dfb0486172433681770f9101c608180db1cb604dc90f840b04fe01c471d8d3d004e0f7440888170fce21bc03a86251e560bbc1708e2116ea396203ad21f1a7a389414b8f2b05de31d43e982e11cc636fc3fa866d13aa19c4849869080e3036c72b807105c23caa038c2ef0086487c03a807101fe041c08180db014604dc1d98145081634f472d802707ba20443f380b308e202847c4801d06de042c0918e21059e4f2c088c66f1cb902ce20581370146036c90f805b1c42010c46d806f140e03c472c802707ba206c3c888110fce0f1c336945b01660b3c16681b506de379c7c4825928063932059c007021a044408980b304363a8c0bf41b58cda1f9c1668157036a096c2e287cf04ed06d63f3866d059e0dbc7c483c70f92183472541459cb6390470f8e3f1bc216ac2e48f2b05de31d41708e431b72009408681b508e238e40458144836b36e40868e430cda02847c4801d06de048c9e58e3d0fce0c0444481778c421a420a2c2e111ba051430686211c722df45f441458cda091c3c487c70fd6304a09bc2f11e5503ee090831b10820072051cfc71e5603ec39b80a3040e3172051c06f0206010c03a807109f2) (ReplayFast.packedGroup 6 0x11ac4c384ef0a7a2a0c54284f1056e115451a44f1921613bc29e8a8308d6261c2618a5702ae1d8c19d940889872a1428386bd09e20c9c0aa84ef0a7a2a0c2bd846b130e1834946885f0f5614fc51a82b7121601942618a5b150e0e54521453f89de14f45418a8508ab115426044f189de14f4541857b08d6261c306928d10c221e442d87dd0a0e1d8c542825509e2242c15b8a3515663c9c80b88b90bbe29ec543858f0d2a4e32278c4ef0a7a2a0c2bd846b130e1834946886102da217c3d58507150a1af43b18065212a42ec7988a3503ee29ec326826314b6290c2618a8726b216ec1a2446b88d614f455c446b950a140c54282390eea13bc037890b045614f4541876314de4d342bc8a3514f64454278846a8a7b2a14283853f09de010c485822b0a7a1614a1b872b150e0ae451a80d31d6a1e4c1c687dd2072297229ec53f0086242c430816d0a7a03e229fc043121601a40328a6f0a06261a29ec0d3057228d2283ca63204a13ba280c13b09a513be54284f51501135e2ab8a86862f1d5c26b8895062e1b6445587312451135e3ab887f11523c821adc50106b50d96195836506ba261c52b80652531130e5418a8126ae218443c9079191217ac260c4f914dd12be25784b59502183430544b386a60d6c4c344ab86a6261a1adca6f06b6124e24984f715010d6e5378a830bce1b2c2558a6f1506179c037890b06b6295c0348ffd150212bc44e87d104f912be87e84df14f912ae3028e54892701bc48584951506124c1a48a42892b08ac15c8b3f1469124e1ca8a870ebe01bc485914310c221e42f39078890b13ac8128a8088d73b6c02980a10e763e241bf848484bf172c12f446990b621843fa816d22b20dda233c0151ad9118e09984c488bf1bbc46a86bd0f050f3e0c387010e1d0ace394903a82cb2c9428282b302ca03041e7445d9206241c985897488b30c7c4af43b98ebe01941a98a708737366c16142f5856e0e6a14ec2f521890a261448e5284d30ee4134400180020a72010c001004109160008244810f0004043444b80023b4221bc001165110be00087c2883300043d943f180021e3211ac00110d908be000886883cb194c135409582c608ba045c8d50da1011639a876b24350096a2781f52365000600085bd1e3a33bc0458c5f000200942598ce0804b009462388a5102220ec000856d0ade12548d8810b194201141498c8c8117000404584a719c1022e6238025270620fc40b88a519dd009665f8c470002130400084c318be339467781c908c615b42b5853f0002009442940378a9206cc11a81e8804b20ec9c184af19c100060458025188e33cc0008cbf006e11ac0f28ce1092620f4414809503ce323421b921919ad07960458001095632fa000c08b004a311c6778cf30ada00d42518ce109260fc40008c5f03ca335a1f8c029006a15b42498ffb0002114466b80971e19022e6798cef0b6200946238ce5011632fc22e853d10ae205c7808ef50046317c61881030415022e6728cef19e60094623808b0b7e0fc2045c45108ce022a1f8c3cf22f2108c67483cf0ada15bc61884a5083233842348cca811710bc66b402599e633bc22c8ce108be339438a844b197e0fc438a844b197e493c0458cd70e2a0a4c64680a10c36072401285b114ee4704650445f99e633bc22c84a319c1116622c8cbf08be12d4672445f88c6453a22cc02708c23fea045c08b0ae215b422c93810ada15ac22c9384889715b42b591e308be21521f8c4b118bd0cbe01385b3236d070e07183f11dd9037e2a3889e81bb1d146f540bb81760d4c70a40bb9a7e282205ac0b501760e4c79540bb81ba02d4038803b01be037405d80b500e2040c118806f06564bac02783db009619e4a09912281bf02d4038806f009a4baa06ec0bb016a01c4037832b01be070c598850500e201bc2ae873701b9070e05a807100de445c90640df817601bc05a807106561af406ed117193102ee05a82310f0e01bc0388f910bd6487c0818da11d2e0a4c0bc83db0b5a386205ac0bb016a01bc06e81c31a42037c1a087870c4a0e6428340df9ece08c4037832b0212037c1c98125218a09343ba93750b3213bc2e18427065d070e05d80b5046224f415b90750cb5037605a8231127a0e4c77240bb816a08c40378043065602ec15b81091e964c5c83a80dd09ae070ca09917b27364bbc1c9844b1cd6171a26bc0b501760adc118810901be4c5c195806f1ece1e245989413064e1b1426b83930b86109c682478987260832339d1ff18b9078e7a89025127503f670982931ced02ee05a8231127902d6339832b016a02ec07e823100de010c4aa8eb90f123b0c0f1478fa5aa2c043148b2683c7314c0f381e3225a3dcc1278393071e166c5868d4e8f13225c1c981248ce702d405d80bf01fa08c492286530ce6166478e478780de010c59a806f00860d3419a89c88f0b4964785477d974a1cea3a7cd1926790f2e11483ca8e9b18947024193832646121bac1a506e915ce1cd86ff0e490fb6228926301260fb472d845107da024c2b993a504e21d166b884611be515ce22883ed012615ca1f6c02f08460fb22b9cdeb04e24e92049c1031e0602440498141187d0ece103818f831e15ca099c3b302650f6e1d983da83bf0ecc0ef40898766022207dc3b301f511f61d9847c8d770ecc35d473b8766))) (q (q (ReplayFast.packedGroup 6 0x9562ef804311de27841148a0904aa139c66f8b4484ab27846af8255008623bc1148a092352177c1ad82be84ab010c4778229141246a4405879b100e22543e685df0eee13cc4f8808d160609ec4ff82550c82484c00d8b450dc21ac435989c3030e3c5450092a50dfa274c1648a5514150d6e405879b100e1f3402188ef13e20234581827b13fe09540ce435793e2010c0408d43011a0d5c504877124b23d0c271849886af17b46ab435186ae2e1a1a7c69d19550aee756904b05750d062cc85a104c63542199c05906650cfe25b912c80bf1f743fa805e866f41dc6358664866b16ec22985fe866710142768408848b1af483f402185ce00820e2c2931bf616d41738332807f19b401383c705ce2204086803f0cee19c40948217102207143aa81750fce09144ea4333852632140438dfa8637084c037937a862b16ec809407980f201f2109c02f1f4201342d2420f89a64e6a0edcd911b424a6c20693d91b2d059e40a801a822308b44a88a68819303245c0894081974e5c1098055062a083c0ff82070ba6076c83b826b0c860ae4185816f063e0c6c2dd8ee51d863c7c00f91cb0cc610cc381867b01960c1c6dd839f038204440b38d7882233d5c2e2811083b700c42dd84f91f5d07460e881db12bd0bce42c8a1b08924ccc9e8895e80d71b2c9d5821b00d63bba16bc4530c050aee3b0875b181d037e06f82ba8543061c1be84ca84fb1aac0ee87228423035421741658caa05920f0c59101061a2a0ecc2931d3506ae388826a821f082408741a3936e188c4dd416592a60cd44a1415d9ad2370c2308dce82af11c4735801a82a3380c15f41338ba2510a094c66d05ce4bfa08ac1870a2e3d8a079d4370eb21722029c32b00a603cc1c98897022a2cc4094921f006610840b24129808617e42dc8b2a822b174c0298663065603cc1c988970cc202cc08a86030b6e16e409486c72552061c7b191192562054428d944682532c94282411589c217e4029866301e619842108393022a07840ee84771166357a08ac4210f1605441c985d300a2225c08a895f063e061c78f824f0ce6409c00793b9224504560ec846281e7014c330866301660cac15d867d024a08cc1c582b901e634542e98733025207640e8813321222f5428240f380a60aec1958125166203cc90f8421006503ce021850501020bcc01940539dca04541c985f10bee198433180f3030e1c04059832b057e014c9f79413042250b2029c5fd0656010c08a83930be217dc330866301e6061c38080b31396014c2ec8f1f060a093c62e8f67001e0de42418e6b265a020492892790526023468340539396014415f8663271e16a430982d700a504567e18043065617f4040831281e7198439f84d281670e64772839901661a7c195839701bf0d641a040b387320e5c15d40a780e21c4a033c00d002a370483f405f834a0a043ed401b814e0cdc0ab81a30086242c02f89870446019c53e80651e0e0fbc0ac8a6f06ca006c2f68a8114f64814707875509ad029e02f8987066e019c53e81a30086242c0328157044641cc3d38845227612443d5885f0f5a05b478383ef02b21acc36588c1118613cc540849f26863de42ea8527019a082451a80f30756029c20c875f0db60454902850d0cd60ccc2f085e514fe210c41f8ee70356165c5438637086d017e0d1833700ce29f435980431216017c53183cb0a15017e0d1804309ee0cdc365877904fa177c02f8f43093d017e19b827d0bca17842f681a3057228d402184f71502242c0ab806714fa1acc460805f04e60a8452b815d2282037c3f987ed0c7218dc42488910d2e40f40598c3a8543016c63a8e0c84fb068c021890b09ee2a04115833702ae019c8458a7c83470cdc3658c891506055c0338a7d0d661b7c44d889d10c620340d18a6304fa242c9f99357130e0d6c540427d9506055c19b806714fa1acc3658c890dbe226c431806f130e09f4279924b150109f65418157066e019c53e86b30d96322436f806f130e22743e8827d14dd068e0ab932b282211ac485415782ae068c27d898683470d4c19b4157866e12ac537815714c6124c19b4157869e0cda033c3370346298c0338351090a261a033c33700ce2a040d191d914c5019e19b81a314c6138453784eb130e055c02180671215055e275833709c229bc54181a314c6261c1a8815714ae1b1c0b786cb0776095460e41a389c229bc19b81a31216010c0378a830966261c2f384af113a1f4413ec06b04f9068e19b81a305422a0427584aa8543138419b81a30966125453741a389c229bc19b84df150208ac30584951505055e2708a6f066e055c4c3806f12163ff42758a8082af0cdc35a8a6f067e055c54185e7280a1b7c485889d101a5044531845514de0cdc19f815715061ad42f386df11221fb43ee8e6c82af0cdc0ab83a90086242c855822313821e9c16487dd096a1cac3b0875514c62a1c15c8a3501a60a841f8827f0502068c9b48a5c896b0cdc021890b0bda1c121b2c3370af61d7c84284b51216010c541433786ca242c19b846b80de261a19bc337065613bc29e8a8308d63ea4531446b8a7a2a0c2778337150a0d7452b815706564a0c2604455856e28d21b2c337065613bc29e8a830ec62a14351836514c50cde277853d08aa298c23589870986295c19b8a832822202c431930688ab) (ReplayFast.packedGroup 6 0x1bc6a1840b042601ec975813702d501ee02592b51a86102c11f806f2676493444b812507b645241ca81bf0a8a0a2c13e404b80de4ad46a1840b0a0a084c9758b31112e012c14a839500f649bc3a3938d0582099c656407b808622cc23b8c8b04f900b603d90f30d7600b21d4c77526e90be6147868a83a3074417c429580de049213dc53b28a5059e0b3827b05290b161e082c4814f0064007823d014d0e967b383b30065096e02184f7074a090415c839907260e541c482f109ee3d9c3c5877b0066099412d8fcd1df20ea41d9c8730d923b0a1d4c2410ef60a642c443a589e6020212dc71104b50e661288f2b041a00ca1bcc3e306e10dce910884f20e10dc62a58af486cb1d641ec910483fb01bc0fe820707a63e8a1adc69f1e1604ec3c2428b80860d6c645828b02063d9c05a8275189e025c2c5428b80760a2a1adc5770bda2282145c043191601bc14588a1016a09d413886dd01ba02c41098d0c851722cc36a84b7274d09f613380430c0a3a5a133c04300de498c3028577114210b41a9803b27164ad20fcd0d71f722cbc14586ec83bb09cc6fa40c388ae10d2048c0cd03ea3ba415a4083808600d406180c50122025c913919f1e3e3dcc17d869901060e4c0ee877723323c7415f81450b3209ac04a8c3f03ce05bc13e41e78b9e14120eec0431ee6020c78f839319b1019e0339136818746647b9808305e20e3c0ee81e7006a010c92380b905f60e4c78f8f1d057e16642cd8643051e030c34582bf06f649642368bf903a6099c22740c38556194c32840839ee60bec01a804323e6030c532809101060ae478e8f6703f200cc0a0835a81073c7c01a804314ca020c1b287510e6a33621b2c0431e3e1dac66c435f86be1654a2d41ff83fe0eca121c24307910d6e0818f6086af0034233411383fa044a04ec20901390c7618283071ba1015e02b862a85b32ccc302409b813611f2015c103005502760fe809c85430b6418e82a0868b10e407542e39da61d0458a42d3815624744a389652576257215dc0ab12c218944b24295815624a213dc0b102cd095e05780b1122907560558fff1aba42d20d7d2971e36413a0c3c0ab22d5053e11589b882870aa414786fb030d043e3ac92da811b462469b405fa2b64dca004c05f13c200240a1405f8012281402f8a0b011a281c13d88ef208e006c1c98f730012281402f8a0b011a281c13d88ef208e006c11986250576274c37a858303aa2e3c29381b307260d5c4d88295133a07a4087814f12be06bc75c9233138506be0048a0504f623bc0468a0700be282c15d89d30c4a1bd42c18527208e006c14a899d021e095c0ea81af0852110c18789fe84af0024502805f14160234503827b11de411c00d86250576274c37a85830a4e07540d982331f122c5416f873f0e6a1d0412b84a903d10aee0048a0500be282c0468a0704f623bc823838b00350a560048a0500be282c0468a0704f623bc8238295003509ee15b827b0036017c505808d140e267414ad05d0716274a13dc05f141602345038009140a095611085390c4a1d3439793de833b150c6d34009801213cc4f8400980be282c0468a07001223bc0ce89e10bd61d3a0cec00911de0234503805f1416067400d936d0c4a02ac7c0419d80be282c0468a0709ea0e2c1c98a0913a626c42f386f50d1233ea004c05f1416023450384f51412179c12a89e10012006c68c92208013102c0468a0709ea28242f3825513c208fc2ac84df205a280439a8739260a27fc071848d07de41ec0ce81b324221854324800909520fcc8ff419d94121acc1d2808d140e017c505875714060674379899d000218d4424822f09a2200c0f682ba84ab017c505808d140e45242938543056e280c6e2899c80bf017c4f0808d140e09542af801b209a201c44a827b13e213d426f8a091402357c87e427b89e60956502805f204a278202fc395011a017c4f082c7057e3dcc7958dd702874094502405f811a1dbc1c68397077e0f044e9801b00be02ac47782b7133a0a04052878b1dca3cac1289175041a31f4125824d1e96050c00891d11b5e363464e8e0b0996071202fc39700360e341df876f13620234503805f056e031c3c58ee51e5631f41258d0b00220ab446f84cb06b226fc91e405f93a606944d8899d05020a543ec87d30f761f743fa805f18ca0dc40f789ff039646341718f731aed023602188ef04aa02341c6839713a6006c05582b9133a034c140805f0fa60a52046c2d3140a13d4505827b13622824344835b13e20d140218081011a171c2f68d4126de35821adc2d309e628121a2c27b21890b4e505827b04aa0b4c119838b13a60d1429381d503663dcc63e81e886af334436143458dea010c477822b04f626c412a877921da1a0c3448a09068a0b2416589c306ba0ae47e64345808623bc11587590b02216c3fa825506e60a0468842d39416006c88f8f1310ba1edc3ac804311de02ac9b581f505a509ee12a804311de09ec502839507260e24505801b095a274a13dc4f3008623bc12a82b9133a034c046839300360e244e988b100be1e4a12ac25504f613e46af427b84f6281491b89e084ab09547b3835684f7010c3bb8cd904ab09ec27a825484f727845028661068a1b9413d434593c228143b3804311de28249b387f084f717c42fb8771068a061c38081d51f79)) (q (ReplayFast.packedGroup 6 0x35a42dd8287049e0934006916d1b2e103c171c21705e235ea148cd85272e35a4174818f0b6a0a1c6538fdd0d96102c171428785223b14143825a85c70c549fe42919ad20b8c6c2817d0522341a171c25b0d9605cc19582fb06c20db216fc18f0cee09cc4088d710fce0bb433a8d7a8523487c14892631b090a4612d82ef25390a1e1a98d8484b7096c90f825b24c6368412d81731b0a084c1388d7084cf102c9c5802a84b7063c683802307ae096c6d282671b460a1c6d0929b052235a42548d9d0cd6128438a83e08523063c0948d7b04e60bb46b84287a6de099e6838d8502fa35a49cb80da84b7341c2f18d8502fa12fc6b440378aa600dc12d8b8f261a10fc148844105be4844143873f0e6a409c1718665180e4ddc20d826725650b8e0d9855305c611dc25e8d2503d10b8e2a989ad20010b7e2a984a508ed0a462a982df094a11ba01bd119006e1cd4254921084b7154c21c82df05c611bc258829083131c341da842f12ae01bc1df92c313f213d42bb8ba90436096c0c4442f8a66069c0e0821d26d618843da87b9109a05b48378429213203dc55b80d51db62eba12dc3b1085e1d545bc825b178d10be5bd825b179110660fc92f0881b1bb403782c703f32cbc376816311c20cac62e837b0b7607e2204c2f71761067629d819c81b7036c6d043f38a3a4dc21f8c2f123dd0f4e26f8bb8879730d4499438f926e24c4295892e86ff38641498e9686df0f5c3c58f4884bb09746ac42a98a6e189c4d4429d8cbe3c4c42e87b70a724a4c14987fe851b0024098801a84cf1824282420f9aae1b5469c41938796341a0c7cf670031050668b8dcd04ea36ea06dcd8504ea341a06cc45b1c0d01fe161828d22c6029a03bd331264a347c1388d5680eb1b3c36986d5089500660c98e3b003237ac1378d45243e09c4737401980ea063c00c806f0282084c6a2931700ee0364691807f1f85036600c806f0426099c6a24077832638ec77282751cdd01d600c818f032604dc17893171dca39bc03b8dc300ea036410688df05561e2c15b83590739036609b8d45032638ec1378dea80ef00e406d407585e2064c71d8077053a39ca00cc18f1b22050416382c300323b0c772800f071239c41498e1105520a3c87d820e8033064c71d8e6f06fe1e2c0c9871f02820b1c1e082c3031e36440bc8f2b005e39c42cd8389072a07fc06c80191f322714281841f00ea228206cc0e512be315406c418f8326050478f803506de491c7b982c707260f0421884c9031e39bc71d837f84ea35121b7c1031a8a3c7c133ce6f032609d471d419385f63dcc0c98d908283020c6c88141032739c414981dd1c2105063c58083028239ac2388e711c7636441498e11139600cc90f815106f62ce415c8350828339c471d80831b22010c13382b9052638447c480a113960a9c1bf8313243e3cac017837b16720e3c03381410325099e73880831b224edc06cc2931c2100fe67680d91d2e373c74d808504e637cc176803f1c61077617d824b001e09342cd8f67218a3b149b783cb139631e4147836f03ba0f641e9826719da036474b8085007d0f666e682731b55099e02d83d305ce099a1e9c05b11cd07760ee8e9884cf04349e587e91032099c2308ef487970cac9318f6705f63b146a28c2f1ab243141268d170b660a4c6ad8d2918f234c4043c2e7010d0c8e038810707b50c6618c8322879301bc0218bc713f62ec45e184bb1795068e0d18008878f1bf48734079802a003c03c43bb9872025c72d43b38ec618d432e905b25810dce4f7825513050d6e17d836c827721e4319813a868b31246ac42d7826236ea09dc75d0cb900ee01d813b0cc2134a01dc03b081616ec7dc40cb8ba64eec02980ca80773c7c33085010b761dac20582d70e4200ec192cf6708ed00ee9b7803b243e00ca01dc40b00750c660658324861f019452d42f388520c3a169c7590a6a440214cc28127c24a5c0d2872726510a56052847285171c9c397865c84fb0dcc9888509211d099e7378deb04e635120edc4651db506c6208881f18b106160cc856506b505ee7958d3882d70aac36681e482bf13641cf414582be260a04fd0af20dd026e032818502621ea203dc1730d96010c5e4807b22920adc55d83530bd218d404d8297177215dc30e409b89be01ee36581730a0a0d4c5e2822700862f241df86050bd20fe45d982b7157640fc45a8bad16862cc41a2817b156611ec3538692809318cc3b184808057350c205804b0102065c6e4804b1a86102c017831b24c64ad404082ef026e066c0bc8f2b0c222714015807d104e3a046758cad0b3601245478145072a0f0c1c4839300f641f47a18c2b047e006c1a582d31b2101ee161839b0d1630ac950823f11420d2c38f404b9a86040c025847708e2102c021926300f6041c037821307b60b0404f851923ea47ac6a7404b9a86102c931807b013632b4081804b256a041c037816b042600bc1ed92eb048a08fc5b982b70eea0bbc0d886ef15f60a4c0ed423f916625fc735416b9a86102c037924c8137350c931807b09ea026a03dcd4302064e346a1807b05de44b204dcd430206012c7cd8cdd0136010c4508cac8137337411f806f1a86026c004926306a64ad204dccdd09be350c20588b3274a39ac2c38299096e1bac22384491d0216842cd809b0daa0bcc18c8e5a80f7) (ReplayFast.packedGroup 6 0x4e3406d821302f200bc1ed82450b362a3c613800916760cec04e4087a43e3d9c0158103010e00fc038806f00860bbc89688d5271a008423b814911662e9c2bb8ba116920022043c4f5007f01c401f80cb0176103409b80a7010d032e037921f1ece099a05dc10300de3d9c038921f0086396c5d480091756135408d8576814f01bc03880bb014d00fe08180cb007d046e7cd803f807e046c038921f008900fe095803e823700fc7b38071023604de037840d072a341208dc06f243e099a053cb411add00fe053803f017701c4037802f009e32643a3938c814f00fc038810700de01e499d80a71e56013c1ed938d25ea081c3a38393037e0e24101850524de3f62053c071243e01bc02180ba807f00fc0218071243e01bc05380bb912e0c82053cf67243e01bc133808780e2040c0838f67243e01bc02183db058215dc11f8c8b1d2d00fe03880211ece487c03785d900560f242f48e55081a02d41a98d05056e0e242664021807e029c15b818f00421b2c05d878b0236040c78f8c7505e2050409480b50f0e0d64043412987ae396479481291c41046e02180a7007e1e2c070818f07ae0084037811b243e041c0bc821300f2013c03883db04ce44b42cd82b5222a32cc6158ba88237029c01f878b01760adc0109317127a08c404387690026046c15280771d86134c372800f0dfe050a08dc0db00420274178934f0f0d021e01f8043014e0adc070818f07ae008404380a5020a040c78e80351e3e166c46a807702360e7c3a8815f075e06e42988427005624fa043c0db0176063c1b7803f014e0adc0108c7505e20e7c06c87871962395c6dd8e211cb20a4c04340d980de4fa49f78213262d02ee01f80a7056e0084772824d1ee6092c8628f2b11aa166449e800d00ee41d4118826b054a0d643a8403f814e0adc070818f07ae0084931936f040a178c10b8ec505f64c5c83a8193127a0cb41268231073a077417a8769106a00fc1be814b05260bac1bf40a7906e008402182bf0eea08f40c783d700de380c3c580a701b602ec90f830d1d8604247a586e51f9a003c04e80d9042a3a24004833b168d0366372804308e220ac30740bb814e010c15f80210f161dd40c783d700de44b422f8077005e013c038826707da1aa41608ba8814f0afc010878b0eea040c78f845f00ed0086010813701b201fe0218605056e20dc90f841d273601fc19883c3031e0f5c11e806f0b763c7c14882f1066a33040538109013a06d441593cd1d1202ea06cc021026e0e2402182b7106e063c1eb8e03027201dc06c8ab3084e00ac5ac8281156d04e6021818f07ae01bc081807104ce036c4fc8bc706a6027209bc021056e20dc06ecee5041a3cac03b40218042010c0378ca500de03741ad8135813a3c7406d40dd857e038402182a501423c740bc824d049e1d0c992800f273617fc346828e814301bc1ad4021808601bc652802101b6166c03785bb06b602744e58077151e0c8a04ece4f1cad0086021806f194a063c1eb8103040a3dcc2de85bb1cb2395c7948d3905c2008c1af8e530972050417880211c410256828844519464392041c17d092d015669e93ce80a738740ec8da8809b36cc6b582931ba5011619080338106011406d804d012a00cc7b3801908c20a4c0a88e0705de04dc63a8e1b1bfa0d2c6d84033809a01141cc804d00a601141bd8f67057e00cc3bc8265066e015462e4095809a014c0228e571d2e0afc3bc86650706191c09a404d906e011615c805320fa013417d809505da272c022409581b6014c7b3809d009a498c76285e305f6093404a82b902720db41b481630c8650c41bd8329014209cc0c940a185260fc46ec4095807e3562026c0531ece006406d80a11166118472d804d096e2f7a026c0531ece028472d80db0032118404e81390086095c13882af01ba00bc7e3804d04260aac04a40a180a6036c1bd80a113960594149814501b105960508e5700a60dec15781459e563f1c109816318b9028604e80a11cae04d61388df28143014c7b380331e56087c2de801906de036c04e813906f60ae40218293026a0d4423880a104e23762050cf2b005e0a9c7c480a100ce059444b80ab0a1e137209accb11cb20bc41828e21010e36ea04ec0531ece006409c82b90086036c74b93a5013a04d472a81f900562b7418989cb1c9104d617d8ec50bc609341b48dcd1d320c2c77a88110fce0a4c33a8e1918f238ba04ece971ece006483e87531b9604e415c840b065e20443c082931c32272c153814505f604d41b6809d032105166f8840b06f6010c0198e55266200bc20f81ff1cfa0c9c905816505ee4b7a065c18f07ae3372029c0530196487c9b782850b761e2c1788f67006618047c687711f99032e9b78053243e0e92029c2b926de032c2fe85bb1ece087c4e580db193613ec021805318b602ac08ecb7f0289032e9b785bb1ece087c2e98fc31dca180c08e86e50a2a3174065839e81b70a440c783d701b6102c94d802b05b601bc9c540db85be36941488217050e063c06d8f2b18ea0b8c6b442df831e0a446d085af050e0c248628d6905c23f742538d9c85b70a440c783d708164a6c56e802a842f0bec1488da1050e063c1eb8ec5218a498c126824b1ad23694683929b0b3a004416f821706160b6c6bd4291a6de487c683878b1b4a0a446ce818f272e)))) (q (q (q (ReplayFast.packedGroup 6 0x1e2c011800502fa356c78f8f6700323c8c1a5830d1a61004e0028f670032008c010803f0086012c00980510bbe3b942dd82e1272e3c7c76181330f16011498b80db08e20034197842910221e043e5806700fe05f46a68d5b1a3e0d4c19d8b372416097c3ab8a6c80ff008c01f80719a2e09bc6d540678b763b9402185d31f86348c24384d305aa4fa4380861680a30014011803f00a205f463a814080a300fc0108d570bd231d401f8d17000a008c0258347007e35647b3801900421e2c6ad8625166d004e0338ee500263d9c178805109a61c840ad405180ce16ec7b380510b3e008a033cf6700a2008c037878b01be0bc4033803f00de1cdc3b480ff112d019e03780231ece01443c580df05e20e440098c75057e0384059925b00ce041405e8f1d0b32166c2ce8f97056a06ac3888ef901124c0a033cf672165014601f823d072a1dbc3c5824b1ee609340078f4b08e2496c9a3404b80963d9c02884510e1a00147b38019004600fc63a878b0c7e159c0be820f0b19012e0118f670032102c028804b08a2019c042807f24a601c407180b5073901fe0428f67004600642058051009600fc0339253004201bc11e82b71e9619245598f7318a602dc03f80bb080e005c05f92a1288a06fa05fc06f24c902ee9d780ba810b102c7b3802300320144025806700e21144010806f0bb21004202800d010a45dc03f80bb875218940bf40b5807e02d2038c03f046202fc637907501ad019e7b38051007e012c2ee807680a3102c03780431d863c7c2dd82d90b9a134c0078133271a20aa002cf670032008c01f800500ce01c41da82bf01c202ec22888c700a2021205dc40b003200fc021842d24f2040403f4085807e100c1d182f1010902d61788403010b0c1c4cf863f0696159a03fc03f04b901c603380051ece006401f804300e210b493c8d59082602140998e9680e300fc23d8067000a01c496182b700ce0014010806f00fe17ac06e8389010e269c4ee82810765021e12a8d5480ff0adc0338023004201bc51489a1023203741c489d680e3008401f806f06e627bc4f486250bd6378c78f8e9680cf00147b38023004201bc059806700fe021c1ca82bf0bd601c42ad923f13d24b043b1872f0c66278c76d9061085220844f340719ece0014011806f016601fc0438395001201c4058889701b6138c08280350191021e0378f7301b602c4859800880ff019c011806f0166260c15b807b872a0372033d02500ce008c0378f9b076a00fc4418bfb17320e1c35e8c5c80cf01bc01180b3076a3d9c0028f9b247e00843b2800900e2189c7e580b11a1100167b3801906de3d9c011803f016a001403380771396116c03d839f0746057c178807f084e0abc7598059085a0a4c1c380db0c9e02f40e3407f816a01bc3768f9113ea029406c407b807e019c03b80051ece008c010806f056e08345598389084e27f44e881191335019e002803f004602d40378f1f1dca014411e82b707123d2c26684f900fd014601f8f1f262e0c342dd8ee50046008403782bf073e167c6eb93e9110640941b9400580de01440048f67216631d47b38019007e03c478f8f7302820b8417882fd000a1b02028c023004200fc0288f1f0c4e0aba028c78b18ea008c7b38019007e036c0138461070605749d3830d1ee238c2022c03f0689008e0288023007e011403b4051807e34e401080431cae18947b3804500a200646f282731caa1e2c30293971dca39643658dbb05c22cda028c03f00863d9c794810124ed008e01f8d3908420064011841d1c8a1e2c7a48e570816396465880210c4a187c31383dd10221e0402293971dca37946dd82e10486482c7788b370cd218cc0c14045939601140438f1f193501167b38019007e00840218d231caa019c15b80511d66237c2138939008a375c629904326a202ea033c03f1ece010c6918f2900420afc559820d084e0e5472b8625027a01ec5e5405180a200fc7b380431a4639544e582b7055a032c0228dd7006a3dcc03380b70776322a065c0431a4600fc213809d01b600d47b9805718b901460218d2313961cdc39f85db01960144363810301f616f409a41038086348c7b3803f057e2acc1068269047a109c1c9801502120af42c540fb8086348c065831f0d8e176c0288737007e3d9c4e582b704c203ec2e7809d01b600d432782b31f5a071a07dc03f00de141415e8dd7205a00d40ef40cb8bb61cfc39b80871ece00fc75982650cde3b8421382b7001a01146eb902d0aaa077a043cf6700321b2c05380870d7a1b8c46f80bb807e31d417881291b75029e15f82650f16163a043c0a7056e0ab4043834f0d420c0a053c9cb0bba01647598f3f15660ccc0288edb1936041401a938701f62fe2043c03f1ece109c79489cb0042326c62986ef1cae1dcc11b40718086102c038860500e23c7c038803f262e504c021840b006101c6205804b00e2235c038840b007e012c35e83570bb2038c59894130e164c5c04b85ef0b1501c6205804b0bb200fc794806f00e2141459883ff038601bc0218ab3056e357c652923f023a2e642f582a880e3102c02585d901c600fc3a1848b1e5202d42c5403fa4c600fa027cfc91d1900fe037804f1ece01bc083810300e2021c01f83db08a2191411f403f810e00fc90f833f243e3d9c015806f020e01e4081803f00e2) (ReplayFast.packedGroup 6 0xafc32182068413019405f42078a0250c201ec2e7007901662da8b56804701640114139806604e20d8c173036101ae2f6806a80af015c55941b5816206d2073c20901cd010e019804284034fac9fd41ff872a010a0a4c1a70a5a192a088c149022107662968ec0822308b40ec811083f70f0c0fcc2ad0541059e06381668373364c6be8d89069636a2025c1730095059e0b380da819706e400d80ab019507d62959048812b4edc04a41e39b9a091c6dd41e192aa056a0efc9fd03bb019406f41d98452022209ec033027900160029238839b00141c741c7800a203a0e1c005079505a6002816880bf001402f41b1800a06c20ccc005033106160028184805b001401641bf800a0b420ddc005058906e60028256836b001415d4111800a04420b3c00502cd06ae00281e0833f00141cd419b800a07fa0cbc00519ed065600285a6832700141054191800a10420c4c00508b9026600280988307001437c417f800a06520bec0050b2105de002881e82cb00142d1415f800a3e120adc00523e505460028f98829b0014218414b800a29920a4c00512a105160028a668287001491d4141800a301209ec0051835031600280c4818f00140634139800a0b0a09bc00511f104d600288ba82670014491412f800a24da095c005124904a60028926824f0014490411d800a24b208dc0051261046600288e4821300144a64107800a253a082c00511d1040e00288fe8203001448c40ff800a247a07dc005129103e6002896681e3001447840e3800a23f2070c00512e5037e002895a81bb001447640d9800a25a206bc00512e1032e00289628193001449540c3800a24ca05fc005125102f600289008177001447b40b7800a23ca05ac00511f502b600289788153001448940a7800a2412050c00511c5023e0028914811300144884085800a25da040c00511d501fe002890e80fb0014486407b800a245a038c005128d01be002897480db00144b54067800a259202ec00512dd0146002892e808b001447a403f800a252a01ec66d116e19d201bc5bb0bfd008e074937107fa2512003c04b005e092c019803705c200bc03e803d033600fc4138add243e065c0b9831b00460e5427b83ed1ece00ac01083b100a200641b7805d008a3a5c6e684c7279e3f74408881b1d163b34001808f09460bf47438e9108da001c1de80c280bb008401f805b024e17a4204895880a300fc56e8d46808b006473e8dcd1be20dbc9e785cb07ed00de0cd803f005e209c4e2921f033e0c6c0199177049e44b42cd8a8f02ed008e01f82c68043008c01b8bbd008a29d40108bc1014a31b43db885d044248242bf404b800a0202011c00512ae00dc02280212412008c3108d9e808b010c0108bc1006e2ef40228ba9009601bc4ab838b04562d6437b839713722f22025c021178227e41138045008600dc5de8397179215dc8944045808601141cb8bc8808b00845e0805112ae08ac0218045009600845e08037177a14ac37984fd24ae43b2028c03f08f50116021804500970e4c5794045808600845e089f9006e2ef4295895700460efc0408065068e34ea021c005058d008e0028037177a008c5e486f300422f043ac852712ae08ac0218ba9009610ac2898baf08523b6c55b80d30089012e0108bc1045607d4022c0af05a5010e01b8bbd0ac629d40d380211782255c0118bc90c4240d2011c5611752159453a852700422f040118957015a031c06d40239f7a2ddc15b8ab7071a0a645ac402180422f242ab802117921db4816802312ad00860218b77008a00dc5de802109ee27e2022c02312ae00fc23d80451751008e27a8bc700862ddc27b89f90096008a022c04316ee13dc4fc8225006e2ef42af8bc909ea10642974043a75200dc5de8a750312503c5e440218042010c5d74037808a00dc26f8bb70a8613dc27a9149178e27e45bb804b80ca086201bc037178201445e4875904a62ddc022822b1752043c29a836510ba29d443b838b16b215dc8ae4037978201445e48759008a08ac0258baf20ce01145e08051179224d453a80a5006d012e0288bc9008a2f04100804a80a3094c5bb804501e20e5c3108051037610c406d40518a9a3b9c1298b770ede1bf457e404b926a29d2022c00512ad008653a821b0a66069c3ad92210042202c4ab879b01aa31a4798817518c5010e0108957044a1d6c756880b0f3629d441288631e262f0413d8ba9008a03e402e804301521eec46984790a4a2ef4838827d0a66073409781fa808b03540698baf156e149476d83e71779010e53a82250eb63ab4405802112ae09ec5d4867f008603545d74043844a1d6c38683b51d5a202c3dd8a75127e14945e085392082152c8298b588047137c5db401387c6309a002c03f00de03c4002832b031e0f5c1b7820505f64dbc76285e30496093400685990046004c15f893d06ce375c11886bd23ae0bd43b485730dfe1a440a58875183210140158ccd029a064c1ec8131259201b2011c3bf0009004e0508005800a008c021801318ea019c02580510089012e63a800500460114025802300de019c00983010c4e0082033c2b700f631d4025803f002600140118043008a0d4c03b80a7114101461a6893a8097004c002802300864e5c761800d009600c46919077090e134c15b84ff008a17d40f1404b807e4e5c0118071007e)) (q (ReplayFast.packedGroup 6 0x32e31980030ec61ff444290e126be2b7c568829301bd024e0018043045601d41df83a104da29145248a3d0ec618cc37b83a70126221411a865d18c21ac42ef93dd0475024e13680798ec64d9203ac38b071a09b45248be514a100f608c84e5023900de0e1826d18da0572001c043048600f459186250eae024c46488cb00f208ec01b81c107162b641d386f5059e4eac2f48343136a21f40a388771c1a1c6400980750d0e1a1413786310c5e1f1c0018dd2806f01e41e08243007a2c8c31287570126046c5258037043a347484d82ff162e2aa4584925501da257c16793ab02c626d203cc079048600f459180cb0c4a3562065c11b00d201945788503136900f601283b50aea0f0408d809306560e5c525821d006e090c11d82cf27560cf44da803d01ee03d4066805b0d9a07f406d403d8bd21d740d287970f261e543cd88950fea1edc4429041039612241a1828b0e620dd401e86d6812704f40498d390236019403489b509f62bc2049c079002608ec0498af10486046c02389b4812708ec121801315e2179c02d84e5162243f444d8899100221e420a901f26820fbc5849115155101e600981c680b3004c69c404fa0ba04ca003c013000d00be2ab8027a292010a009c027083e04e488a81790b3600bc27d8012805f00bc0cd84fb0272054408f80e503c1009e931804300f20e5c38684230032024c06d8027084a102c27d84f906de0f7c40b886f009e002408684b9096e128c06581e306a60a3472c80591ca104361cb801b021a0e542e3410d872e0a241ca863a809f036c00c88b308c2396c25c84b70946054c9d38bdf009d01e627d80930846107c2128139222a050445984f901b606ac8a4800902a201e411985410366072472a8e571ca60654154810d04e1050627d80930846109427c84b7028206b20e4c3930b8d06b606d8019019606ac2308bdf1cb506ae065800900360d4c0da8e5682e7056c66d81aa81bf08dc0978b2322d62c3a039c0a90c4a01ea025c0e30c4a04da01dc02d0c4a008201bc851023500b601b8bc5005a13dc4fe402d805a0d4c5e5803709ea2f12016c0df044600dc5e2802103ba00ec0ee80731a72012c5ad817307160e240168a7905ae2bda039c3bf00e5012e0ee804b00e607240108363076206b20e4c04b00e6077406f822303be2d0c3d781c883bf00dc5e280df00420d745e593f307a5072657b8037178a2d0c16590e917262ee42748bca835b037c111802106c60d545e58b430bd24a12039c1dd01be088c01b8bc500760082025c1dd009634e201dcb7b0eca23341e940378076077c01d89fd0042037c115928d27da217c0fb87ab006e0c3c57b403781be0084115928d10c205b407a93ed03ee00ec4fe885f0f5606040d6839314f2072401b403b89fa037c0108bcb045600ec2f480728077037c5e593bf10ce20341a483b90fe22bdc4fe8b7b007600dc1c98a7880770e4c06f822b0af6008453c8749053e02ac5d684e5177200ec10083ef019a035498e8bb2806f037c7608020806700cc01b4021806600820e1c0330385068e01981a2833300cc0cc41bb806606ea046c033011906d601981b4855300cc450419f8066067a153c0330f1d0a660198d22832b00cc0ca4291806637da018c033006109de0198276850f00cc2c942858066322a141c033198d0a060198c9e84fb00cc158427b8066173213cc033252109ce0198a16828300cc0a0427180663df2137c0330c0904de019813684db00cc526410980660422134c03315b5099e01989d884cb00cc4d1426180662c2a12fc033141d09760198a2a84af00cc54b42538066289206bc03301ad030e01980c2815300cc0544247806626da122c0331625090e0198b1e847f00cc4e4423d8066263a042c033010908de0198b26846300cc50f422d806622f2112c033117d087e0198c08843700cc4f5421980662a4a10bc033153d08560198a9c842700cc580420f806628b2105c0331801081e0198be883ff00cc60541cf80662fd20dfc03316d905760198b1882a74e9c0ae82e91cb5004e03c80128257071471240998132194c22c826c8223031c06d817f031e0f5c015410d8772212c5e74073a3a64a343988706808f179c3ae8047110e22749b18b8a808f1e743d8861903ee17ea01dc6b3217e07dc1004029818e036a012c4f9030a07fc0148025147e409452540258ed2081c34f81850ae6149c088802500e600ec023811b15ca02ac7d8880b076e0cac1ac84fd02a5011e2bf8fbd10c204ac0b680ab1e5a192a012c0251f7a3b04095402582362b943b28024805307fc27c8029071a061434f876915a604a40df8a4115e2069434d814915d6496c577402983fe13e4019838d030a082c525811b1196232456c8b1f043a02ac0d280690bd63e0457380f50f2e1e4c3ca879b10461f343fa87b7110a105c20a81cf051600a48d3837706ea2044141810d04f2011c3bf420b830a1a7c3b4820b018602f409987630bd608840d293e10b0a4b0405f885b10c21cbc92d87f510f20ddc0288ed7052644d2105c1850456082c51e8a4d041b01a494685eb10c2474c0b688790e5e03d476b829308d1082e11581490156082c430816d01ea13f402f420b8d3e1da4946857f1632149c7844207830a1a7c3b48c8714822bc4293852d0e4a1bf45774149815605220ffc1ff072a) (ReplayFast.packedGroup 6 0x2ec01680a1026e002406380b10c4e14dc6d34037805a028405d8255026d00b601684f9007900b609b803701761d8c0168003016a06640718689008e002431185350092011437991570e2d012601b80bb0332038c02380090a6a04dc311802d000602d43448b8f0a9e3a7c7f485e91d39011e0cc80e3006e02ec05a803d026e1d8c2b18047016e1acc024804503660de4078804b0c664fc487081ed03e221fc43d822f108e1bc426784910a45012605a8037005a000c0cc80e30d1202ec09b86f30a561a92023c4e1007b00f4023839701c5011e023803701ba02ec0168003026e21fc44a8049016a1a242f383810e5a33ea024c8851072218c02881ef007a08cc01b80dd026e02ec3b192bd0afa0024293852b008a06cc27180b7206603c4027843901720122028c037017650dc4308879008f1c3406e813700963b5a01ec081006e409405d4037a75200bc071802d000604dc04084f5016a05143449043100e2254279868f01b900b61c980428007010c00191490ab200dc0218003229200b401784f30aaa13dc0d18009135e25f457f8246806f000c27a823b005a00dc13684df27e6291a01bc00309ea08ec017803709be00f411b8021048a1d54035403d800613d411d802d27564fcc0238aec805b00b427a8002805b00b42938027000500b611d80c30bd2000c017812f0eae00b43129079023221f443b871d0e5a1cbc188403789e6000a016c4f70007000c01681c1006e095401e812f07423b0429381610a5a2c748299051161e10a40ea403d80860f0c01e805100b6017c05f843924b615449c991be80bf010c1c6805b026600dc01681c10006060c0d7405b80b6014601e8043071a000c01b8763005a0144760852d27d602ac07a8ff300d226cc27d8aee80a304cc02881a50dee465c410885b08521fd48468edb020100f601b802d0006017c03a8633030e014429690a90bd200f203ac0c903b22c1a02fc05b0192010c1e18003005a00dc31993c5017e024c11d822107f1016e37e8003006e00b402183c31d82149c39294510d062ad411d4037800600b40e080c30386016c1308935216a08dc3ca816d0f6e218401b800304425144955823a80b700b40e081c3000601d402f815d034e170481a805a80eb00b40e081c30186010c0018213126a1a6c11b81a5071a09a202fd0610271016e11b803d804a08ea016c043000600f401680c304da0e5c1c5823704d21bd40a782130272418409c802d0186000c021826d072e08dc1c58269007a057429581a90d7e216c426809e809f41a43a085530366293c21c9083036e01e2016c043009e00b405e8397025d012606581e8805b013c021805f07160e5c56f8003009200b402d807513760ee41ea4075808600f409c838b078201d202dc00300860124027805f072e0e2c56f81390ec600f458e81a90dee024458282a7067202bca128ebd1d76144c13f89bb00b610a40c581471c1902467b98090805b0834016405f9ee6010c024805f009e29441c68a3d14923d7c51881670dee06a40018763007a024676d818f085210f421d83d70a26149c7f7405f809e29440b386fd008600f41e1843924b615449c9851e809f012401e80030e1a1894894804f2092149c02f8a490742414c0b0405f8006013c82480490c4a1c3401e804307820efc1c5805f028e04e403a83391e8a0684009928d03e64bb203ac0ed03661b340e9405f80860e2c001804f209214d429380490c4a44a401e83c100be01d482e8aa5154e41a421c81b3012a1d0429081b7210621c403cc0e707a2123a03ac76315aa2b5c4d58aa320d210e40d980d30e8206dc841838507f62b4a02fc0430716000c02790490a6a01243129129007a1934076805f15aa3ac456b405f8092013c01e864d00be03b40218003209214d4312870d07824a3442f885d0f561f5403a80a5053501d62938075204e0ce203ac1b307ca257c0f4800902aa04b4104818080bf1bd402186250006017c94680f327da216c43086830fea21e404890790bbe0a0c2c788de809f01240018625225200f402180bd00a20e2c027813302021bd432680ed13723ac405f4049807a010c00182270456046406180bd072e0e2c097804f0266189408080ed00924fdc455887906863b5c11d85030251012609780030a4e073429a930d017e03044aa403d80860efc00180490186032405e87630c660e5c1c5812f026643841d386f5110a21ec11788630fea1ac494681eb044e452c08c803d0592401435b81268093000c1158075009209b452287630c66035458d801b00f2149c2a8874d14a101e6001826d0c6608ac3b180d51636006c02183c300f2024c52883a10c4a0bcc82840938d3e496a03cc26d00060fe411d40498006010c1e0839700f2012458790490a6a2be40d9908304950126001807900860e5c11586330126029402482a72641012600181b300860f042a981e9019610a402440cb8a4212c423a409380f2010c1cb800304560bfc06f407980860e5c001822b04c208dc06a875900f2029483340798006010c1cb8237071609a437a822b1372084c2a981b30eb241941238385204e008203ac0030456010c03a8093072e01e4134826102ba08dc37a81a901aa1d648a3852b2252216c9fc8293221901e60018079161e07d458340798c6601e444280cb21c22c7203cc0790005))) (q (q (ReplayFast.packedGroup 6 0xc249cb86ef11aa0ea4015817109b615a427e81d0802f12f4006cf670f160efc00f801d0032003400b8389000e3b0c78f827b052204e4140800f09a617446cd828f105604fc004927924a20a4c12d40179dca003200ac2e917c10036003801f077e1dd437786b9075244b400e8139001a0e242e18015002e465400c859b04920be2006c0070006092c0068407007a18f2011c26f0032001c03b401d803e00740c2804307263b94011401d803e00640218139032e007434f8395077e309424d8ee51b1e3eb439e85610221007602180191ece04f400e8ee51d863c7c13d829109a6003c2e88389033e20ac0bf80da804704f400e401f84de001c00c813d00ed0076003803b0705006601884f505323d9c4e58007003e00643c5801d0046014a00ecf67003200c400f813d1cd6010c27a82990f161dec09c8241003a31d44e58037009a013c0dc8045038a3982022c34b1c6a0a4c6ff4037806213d414c8f67000e007c00c80239cd611c407582850046109a018c01f003200c47b38470806300c49c48036806300c401bc01f0032036c7b3878b027a31d404e8043027239ac1e183c1003a315c001839507260e240ab8165015606d4033865f00e100c615281230e12044c15f81bb04fa0f0c04c83ac803f00640038f671e3a081478f8c53008604e42cc82ad0556007c119824104720f140ad808b04d600c476981e709c20fcc35340318086007c11980c71ece0064236401f800e3c742cc81390086314c7b98f1f006a3d9c00c801f028600c40eb814a80630aac156895f02d6079402b816f0b1e109c14b401f88da0e4c0634019808a006200ec2ab05e204840fc4019808604f41e18f6702720ab43408019000643141258c7d00220a8400e8dbb193a3634173812b1af1007662b80028033010c1c980371ece11dc1e083890032194c28c87108033010c1ca838905e231d43c58007006e3d9c23b8139094601241858e0d04c63be400c84f90062163a00cc2f118ea1e2c1708007006e3d9c23b84510d020a6414b8c33031a170c074843d008e007c00e810b0096374471985ab1d1e0b343f4919d0031012e178804b0cd619b4716404b85e20b84003804b0032319c1a580831a65007e22882e10f1631d41788047031a007c1248cd50cce012c00c8f011022205c3f3886f18f638cc8cd8e2e809f03f40dc404b98ea0b84003831d009a319c13a8d12808f36ec64e8d8d00aa20443f3836b1b7a04aa01cc4fb001500de3c5803702720aac15680431ece011c01c824b049e16642cd83c118ea0f0c1ca8389009613147ed895f03ca0c7c08a404b84061abc4af831f03c900e601b804700860f0c1df83c10022003c09c82ab055a3d9c3408039049a07ec2cd844d037a4c3c1d0403980720044007800d072a0e24178824900920d041e7831f1212257a024c26b0be619ba01bc097006d011e021823318ea0e4c126824b0b36003c753844d0a9e07a2022c1690053010c1c98f72801300a4004403d81de2f4a017c3891ee5008651d8a9b2146085a005c029004200bc118800b047a009c129822b007a083c3ac852b228e216c42e88670fea21dc406933d04361bcc1c583bf07261c6c13380030d061a240d4914b21de097416482e5047e1af418c858e807b00a4010802f0462002c0cc823c8017094c01380ab034e14b4005825f01aa1d2a005c25308f2009c055862d043614b40d3822b045a089449a820f071a31b43a58fb1201e099c3da80cf01a2018c3fe86f71e322b4442694391e5e14444178117001500be0108253009200840148009005e00f40be8045093a0dc421c83e907d61b9a022c02900120084017803d047a0294129802704be441c10783c7029900f6052802704a608ac05c83970466083c027875920ce097a017c0290012152c19240218052002401e80290012011429284df004e08a4017820f20d6202c41c875b04be03542aa84f3004209cc23f82950cfd011601480090462011411e905900850116017820f004e02ac85e803da0aa086a014c029008a083c01e8253008e14dc11e83970093409410d404780520114107803d04a6011c0598c51072e086a023c029047a00a4013803d04a63ef410d8045041e02bc1c6909f04cd01160138029007a094c11580af021e14d431482d310ba034c06a883104ca076c12f403d804e00a40578451005e083c31484f504ba1d5401e823d018e14ec93e8da70a8608c201ed3a9008500a60148627004e02bc1a1887d0faa0a6a014c029007a289c3138027015e0a6c3ea887d0cb213cc046403d8052189c01380af09ea0a6c3ea887d1dae13e44fb402d945e00bc5134029804e02bc09c8027005a00a401e80270c4e42c450980b3027a395a01ec4510c9a036c9c38037806a0312016c535209100a60138451015e00a2013c02d0142009c00480c70162036a013c037004e038c01780bb006e020401e8fbc804f04dc040802d004e011405083cd244100f60138045005a02842968533017600bc0714037805a02840138045026e415405d81910ec614b48cb825510b62174071884d0f6e0e340829031208210a40528f6717b5009e01b803d0a8a009a01ec037005e012c071802d0142002406380b1033900de09b80bb005a02840c8803701c6514405a803d07f203c201ec03701c6153401e94511de610e494091be807b) (ReplayFast.packedGroup 5 0x1ab48624001800e138400884fb09f2003c000800b002a24d414e8108802b0854054821902b22aaa000c00f000e004427d817709f2138431293f10002411c00a898915124fcc5454015801e001c000935710c221e483c85df10be211c82390a309f213ec27080110026008c0438a39146628dc94787c107de30cc00d4001800e004427d8177001e18949f884f9050e15ec2708013004e00540118021014e023c03f81030dea14a400081888043189432f8607225201c41bc803e802b03ec32f807c801f001c27c8287002213ec0bb84e10042005400780ad00da1acc01283f901f1009627c8287020e4f84033802306f203fc2eb805c801f001c27c801109c213ec1438021002a4d5c85180ab10b608043ee80d5004a008c5588023050e4f840a4800f06f22b0a012cbf70772284a010c57b042e0214105800b037e02ac1d381a527c240dc103827706f23fd40e740158af6004403d8aa1002a08ac01183f915190056010807a801f2d8455f806721d6081a000c6b30c6a0eac000822f109221ec947865707de177c619400789e6001c00784f9043d003e01284f3000e005409c80110026003c312813d0706107488a84f901c2057c12c4015843a064428180e0801f001c00784f909f600b2007c007004a13cc09c84e1002a026c00183890046003a00ac4f901c1003e055809b00060e545ff8b6917e205641d381a50421001e0158025005213cc27080130062000c01c86cb0272006431285e91ece001c17d801507060cf4761827900660f0c1c482f1001e0d043be813f138d005631280190816005418b86871b1639046f480ab008100c61a48689007218942f48316805700a401c802909e604e427085e909f6285451486b3072a000c1c6834900461b7c506813b113100a601284f309c2004401480310eba06c42f48353006a03640379191026200aa01ac3530bd21d7404d806527e6000c02c928506aa2d2a018c1ff01ae026c015c395000500a601480d700ca0d4c00a40298eaa102c31285e906a6005418b806500c21a1c342813501b21ba430e86330c5e18c41fa402589e6004401284fb13190096008808904ae1384548801300ca4fcc54c80150022095c00c832b068e0cec0128a5915364fbc312830d070500561df805880230e4c1c58c230726000c1c583bf005200ac63a824d0496167400882dd193600546e882e51aca36b41498db680570e4c8624029800e04e2011c01926b500760058ec1004d001e01a8029001a3d9c78f8007084e138400e401f80324cba00ec01902e5005e006805900324cda006c043077e00343658022801b010c00f801d0eea0efc0068017060a)) (q (ReplayFast.packedGroup 2 0xa1c0bb858110be1eac0028027001600748248992800b0a1c00193ab1a7236ec93a801702ea0c3c039400189f2003c000876f00224c3c00a8f67032605f400284c5119e3d4c051401580020e541df84fb0002003c09c80150ac200249d58ee5003e05ea00acfad1ea6309400c8c9b056a4344092400f8002) (ReplayFast.packedGroup 1 0x86003427d8c7500020e24001838d077e001c27c802f0022004c7728251000a149c00493ab1b760a8c09884770035002623b8008800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28625 : (runProg 6 (evenMask 217) (s28625,get4 s28625 0) p28625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h40 h82 h84 h86 h88 h94 h104 h106 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s28625 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),Z5023,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1812,Z5861,Z1812,Z1812⟩,⟨(R Z2696 u84 84),Z7424,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R Z192 u84 84),Z3829,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u22 Z1025 22),Z5161,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2001 u40 40),Z6292,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),(R (R Z7781 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z390,Z4754,Z390,Z390⟩,⟨(R u82 Z1328 82),Z5556,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u108 Z2286 108),Z6719,(R u108 Z2286 108),(R u108 Z2286 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z587 u44 44),Z4909,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 Z1482 94),Z5720,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2477 u44 44),Z6973,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z762 15),Z5049,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 Z1858 108),Z5968,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u22 Z2762 22),(R (R Z7571 u40 40) u104 104),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),Z5192,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,(R (R Z6423 u40 40) u104 104),Z2135,Z2135⟩,⟨Z3004,(R Z7852 u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z446 65),Z4813,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z5582,Z1388,Z1388⟩,⟨Z2343,(R Z6777 u118 118),Z2343,Z2343⟩,(R u94 Z3213 94)⟩,⟨⟨Z612,Z4962,Z612,Z612⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5753,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2530 113),(R (R Z7019 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z794 79),Z5105,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1906,Z6064,Z1906,Z1906⟩,⟨(R u127 Z2840 127),(R Z7650 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z291,Z4153,Z291,Z291⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5486,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u106 Z2179 106),(R (R Z6544 u40 40) u104 104),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u106 Z489 106),Z4834,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u20 Z1405 20),Z5615,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2373 u42 42),Z6828,(R Z2373 u42 42),(R Z2373 u42 42)⟩,(R u127 Z3254 127)⟩,⟨⟨Z671,Z4981,Z671,Z671⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5783,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2594,Z7128,Z2594,Z2594⟩,Z3462⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3761,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z960,Z5138,Z960,Z960⟩,⟨Z1943,(R (R Z6144 u40 40) u104 104),Z1943,Z1943⟩,⟨(R u88 Z2892 88),(R Z7685 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z334 79),Z4617,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1288,Z5532,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z6631 u40 40) u104 104),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,(R Z3097 u44 44)⟩,⟨⟨(R u79 Z543 79),Z4873,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1432,Z5679,Z1432,Z1432⟩,⟨(R u106 Z2391 106),Z6882,(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u94 Z713 94),Z5003,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1737 u42 42),Z5811,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u20 Z2656 20),Z7333,(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z748 79),Z5027,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z5869,Z1817,Z1817⟩,⟨Z2700,Z7431,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z3842,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5166,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2025 u104 104),Z6312,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2978,(R (R (R Z7801 u40 40) u104 104) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R Z401 u104 104),Z4758,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u82 Z1334 82),Z5562,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2300,Z6727,Z2300,Z2300⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z591 u44 44),Z4913,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u94 Z1527 94),Z5724,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R Z2504 u104 104),Z6979,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z766 15),Z5053,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,Z5992,Z1871,Z1871⟩,⟨(R u22 Z2773 22),(R Z7595 u118 118),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z258,Z3876,Z258,Z258⟩,⟨(R u88 Z1159 88),Z5427,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6448,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u106 Z3008 106)⟩,⟨⟨(R u65 Z452 65),Z4817,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,Z5586,Z1393,Z1393⟩,⟨Z2350,(R (R Z6786 u40 40) u104 104),Z2350,Z2350⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z634 15),Z4966,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5758,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,Z7035,Z2541,Z2541⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z910 82),Z5110,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1919,(R (R Z6076 u40 40) u104 104),Z1919,Z1919⟩,⟨(R u127 Z2849 127),(R Z7658 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4405,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1235,Z5508,Z1235,Z1235⟩,⟨Z2203,Z6572,Z2203,Z2203⟩,Z3068⟩,⟨⟨Z499,Z4841,Z499,Z499⟩,⟨(R u20 Z1409 20),Z5623,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2378,(R Z6846 u118 118),Z2378,Z2378⟩,(R u127 Z3258 127)⟩,⟨⟨Z689,Z4988,Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5787,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),(R (R Z7138 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3765,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z966 u81 81) u84 84),Z5144,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1959,Z6168,Z1959,Z1959⟩,⟨(R u49 Z2917 49),Z7740,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4739,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1304,Z5540,Z1304,Z1304⟩,⟨(R u108 Z2274 108),(R (R Z6643 u40 40) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u108 Z3113 108)⟩,⟨⟨(R u79 Z551 79),Z4890,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1442 u84 84),Z5704,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2401,(R (R Z6894 u40 40) u104 104),Z2401,Z2401⟩,(R u127 Z3291 127)⟩,⟨⟨Z719,Z5008,Z719,Z719⟩,⟨(R u106 Z1755 106),Z5815,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u20 Z2665 20),(R Z7341 u118 118),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),Z5034,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1828,Z5874,Z1828,Z1828⟩,⟨(R u49 Z2719 49),(R (R Z7446 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3858,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1075 u81 81),Z5179,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2083,Z6328,Z2083,Z2083⟩,⟨(R Z2990 u42 42),(R (R Z7827 u40 40) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z420 1),Z4764,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1366,Z5573,Z1366,Z1366⟩,⟨Z2318,Z6736,Z2318,Z2318⟩,Z3188⟩,⟨⟨(R u108 Z601 108),Z4919,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u94 Z1533 94),Z5741,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2516 49),(R (R Z6994 u40 40) u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z786 79),Z5088,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1893,(R (R Z6003 u40 40) u104 104),Z1893,Z1893⟩,⟨(R u63 Z2811 63),(R (R (R Z7616 u40 40) u104 104) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u22 Z267 22),Z3880,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1168,Z5453,Z1168,Z1168⟩,⟨(R u106 Z2171 106),(R (R Z6465 u40 40) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3018⟩,⟨⟨Z471,Z4822,Z471,Z471⟩,⟨Z1397,Z5599,Z1397,Z1397⟩,⟨Z2357,(R (R Z6811 u40 40) u104 104),Z2357,Z2357⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z647 79),Z4970,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5766,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z7075 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5114,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1924,Z6108,Z1924,Z1924⟩,⟨Z2859,(R (R Z7667 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z305 15),Z4573,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1262,Z5519,Z1262,Z1262⟩,⟨(R Z2214 u44 44),Z6588,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3080⟩,⟨⟨(R u106 Z504 106),Z4855,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1413,Z5652,Z1413,Z1413⟩,⟨Z2382,(R Z6854 u118 118),Z2382,Z2382⟩,(R u127 Z3263 127)⟩,⟨⟨(R u94 Z703 94),Z4992,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5794,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),(R (R Z7157 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3515⟩⟩,⟨⟨⟨Z174,Z3794,Z174,Z174⟩,⟨(R u20 Z979 20),Z5152,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6256,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2940 113),(R (R (R Z7752 u40 40) u104 104) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,Z4743,Z353,Z353⟩,⟨(R u94 (R u82 Z1319 82) 94),Z5547,(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩,⟨(R u108 Z2278 108),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3124⟩,⟨⟨Z562,Z4898,Z562,Z562⟩,⟨(R Z1468 u30 30),Z5708,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6925 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z729 15),Z5012,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1770,Z5834,Z1770,Z1770⟩,⟨Z2678,(R (R Z7380 u40 40) u104 104),Z2678,Z2678⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z757 79),Z5045,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 Z1846 108),(R (R Z5926 u40 40) u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2744 113),(R (R Z7471 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z5188,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R Z2108 u42 42),Z6404,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2995,(R (R Z7831 u40 40) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z434 65),Z4799,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1377,Z5578,Z1377,Z1377⟩,⟨Z2330,Z6745,Z2330,Z2330⟩,(R Z3199 u30 30)⟩,⟨⟨(R u108 Z607 108),Z4955,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 Z1545 94),Z5748,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2525 113),Z7006,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3686,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z790 79),Z5100,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1899,Z6028,Z1899,Z1899⟩,⟨(R u63 Z2826 63),Z7644,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z282,Z3885,Z282,Z282⟩,⟨(R u88 Z1217 88),Z5471,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6492,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R u127 Z3049 127)⟩,⟨⟨(R Z484 u42 42),Z4827,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1401,Z5607,Z1401,Z1401⟩,⟨Z2364,(R (R Z6822 u40 40) u104 104),Z2364,Z2364⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z658 79),Z4977,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5778,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2570 113),Z7108,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z925 20),Z5123,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1933,Z6132,Z1933,Z1933⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7672 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z318 15),Z4605,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1282 u81 81),Z5528,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u108 Z2224 108),(R (R Z6604 u40 40) u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3093⟩,⟨⟨(R u15 Z519 15),Z4866,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1424,Z5669,Z1424,Z1424⟩,⟨(R u106 Z2387 106),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u94 Z707 94),Z4999,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1733 u42 42),Z5807,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2634 113),(R (R Z7300 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3533⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3823,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R u20 (R Z993 u18 18) 20) u24 24),Z5156,(R (R u20 (R Z993 u18 18) 20) u24 24),(R (R u20 (R Z993 u18 18) 20) u24 24)⟩,⟨Z1977,(R (R Z6268 u40 40) u104 104),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z7767,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4748,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u82 Z1323 82),Z5551,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6672,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,(R u127 Z3151 127)⟩,⟨⟨Z576,Z4903,Z576,Z576⟩,⟨(R u94 Z1478 94),Z5715,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6959,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z738 15),Z5018,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1797,Z5853,Z1797,Z1797⟩,⟨Z2685,(R Z7397 u118 118),Z2685,Z2685⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),Z5024,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1813,Z5863,Z1813,Z1813⟩,⟨(R Z2697 u84 84),Z7425,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R Z193 u84 84),Z3830,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u22 Z1031 22),Z5162,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R Z2002 u40 40),Z6300,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2965,(R Z7794 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z391 88),Z4755,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u82 Z1329 82),Z5557,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u108 Z2288 108),Z6721,(R u108 Z2288 108),(R u108 Z2288 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z588 u44 44),Z4910,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1490,Z5721,Z1490,Z1490⟩,⟨(R Z2478 u40 40),Z6974,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z763 15),Z5050,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z1859 108),Z5972,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2767,Z7572,Z2767,Z2767⟩⟩,⟨⟨Z244,Z3873,Z244,Z244⟩,⟨(R Z1154 u24 24),Z5419,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z6424 u40 40) u104 104),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u106 Z3005 106)⟩,⟨⟨(R u65 Z447 65),Z4814,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,Z5583,Z1389,Z1389⟩,⟨Z2344,Z6781,Z2344,Z2344⟩,(R u94 Z3219 94)⟩,⟨⟨Z618,Z4963,Z618,Z618⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5755,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u113 Z2531 113),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5106,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,Z6068,Z1912,Z1912⟩,⟨(R u127 Z2841 127),Z7651,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4155,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5502,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2182 106),Z6548,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u106 Z492 106),Z4836,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1406,Z5616,Z1406,Z1406⟩,⟨(R u106 Z2375 106),Z6839,(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u127 Z3255 127)⟩,⟨⟨Z676,Z4982,Z676,Z676⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5784,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2595 49),(R (R Z7130 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3762,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z961,Z5139,Z961,Z961⟩,⟨Z1944,Z6148,Z1944,Z1944⟩,⟨(R u88 Z2903 88),(R Z7687 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z335 79),Z4733,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1291,Z5533,Z1291,Z1291⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z6632 u40 40) u104 104),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R u108 Z3100 108)⟩,⟨⟨(R u79 Z544 79),Z4874,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1433,Z5685,Z1433,Z1433⟩,⟨(R u106 Z2392 106),(R Z6883 u118 118),(R u106 Z2392 106),(R u106 Z2392 106)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u94 Z714 94),Z5004,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u106 Z1749 106),Z5812,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u20 Z2657 20),Z7334,(R u20 Z2657 20),(R u20 Z2657 20)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),Z5028,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1818,Z5870,Z1818,Z1818⟩,⟨(R u49 Z2701 49),(R Z7432 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3847,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5170,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2027 u104 104),Z6316,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2986 u42 42),(R (R Z7820 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z406,Z4759,Z406,Z406⟩,⟨Z1341,Z5563,Z1341,Z1341⟩,⟨Z2301,Z6728,Z2301,Z2301⟩,Z3175⟩,⟨⟨Z593,Z4916,Z593,Z593⟩,⟨(R u94 Z1529 94),Z5729,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2509 49),(R Z6980 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z767 15),Z5054,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1873,Z5996,Z1873,Z1873⟩,⟨Z2774,(R (R Z7598 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u22 Z261 22),Z3877,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u88 Z1161 88),Z5429,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2167 106),Z6456,(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3009⟩,⟨⟨Z455,Z4818,Z455,Z455⟩,⟨Z1394,Z5593,Z1394,Z1394⟩,⟨Z2351,Z6790,Z2351,Z2351⟩,(R u63 Z3234 63)⟩,⟨⟨Z643,Z4967,Z643,Z643⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5759,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z7061 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),Z5111,(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1920,Z6080,Z1920,Z1920⟩,⟨(R u127 Z2850 127),(R (R Z7660 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z299 u86 86),Z4407,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1236,Z5510,Z1236,Z1236⟩,⟨Z2204,(R (R Z6575 u40 40) u104 104),Z2204,Z2204⟩,Z3071⟩,⟨⟨(R u106 Z500 106),Z4844,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1410,Z5639,Z1410,Z1410⟩,⟨(R u106 Z2379 106),Z6847,(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z692 u30 30),Z4989,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5788,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z7142,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3771,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R Z967 u81 81) u84 84),Z5145,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1968,Z6236,Z1968,Z1968⟩,⟨(R u49 Z2920 49),(R (R Z7741 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4740,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1315 94),Z5542,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u108 Z2275 108),(R (R Z6644 u40 40) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u79 Z555 79),Z4893,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1445 u84 84),Z5705,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6898,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z726 15),Z5009,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 Z1756 106),Z5816,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u20 Z2666 20),(R (R Z7355 u40 40) u104 104),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),Z5035,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1834,Z5890,Z1834,Z1834⟩,⟨(R u113 Z2738 113),Z7450,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3859,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1086 22),Z5180,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2104 u42 42),Z6336,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2991 u42 42),(R (R (R Z7828 u40 40) u104 104) u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z423 1),Z4765,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1369,Z5574,Z1369,Z1369⟩,⟨Z2319,Z6738,Z2319,Z2319⟩,Z3189⟩,⟨⟨Z602,Z4920,Z602,Z602⟩,⟨(R u94 Z1538 94),Z5744,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 Z2517 49),Z6998,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z787 79),Z5090,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1894,(R (R Z6004 u40 40) u104 104),Z1894,Z1894⟩,⟨(R u63 Z2814 63),(R (R Z7617 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z269,Z3881,Z269,Z269⟩,⟨Z1171,Z5462,Z1171,Z1171⟩,⟨(R u106 Z2172 106),(R (R Z6468 u40 40) u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u63 Z3024 63)⟩,⟨⟨(R Z481 u42 42),Z4823,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1398,Z5604,Z1398,Z1398⟩,⟨Z2358,Z6815,Z2358,Z2358⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z648 79),Z4974,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5767,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z7079,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z5116,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1930,Z6112,Z1930,Z1930⟩,⟨Z2860,(R (R Z7669 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z308 15),Z4577,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1264,Z5522,Z1264,Z1264⟩,⟨Z2215,(R Z6596 u118 118),Z2215,Z2215⟩,Z3084⟩,⟨⟨Z506,Z4857,Z506,Z506⟩,⟨(R u20 Z1414 20),Z5661,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2383,Z6855,Z2383,Z2383⟩,Z3264⟩,⟨⟨Z704,Z4993,Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5802,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),(R Z7170 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3527⟩⟩,⟨⟨⟨Z178,Z3813,Z178,Z178⟩,⟨(R u20 Z980 20),Z5153,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6260,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2943 113),(R (R Z7753 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4745,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u94 Z1320 94),Z5548,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z6651 u40 40) u104 104),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,(R u63 Z3127 63)⟩,⟨⟨Z565,Z4899,Z565,Z565⟩,⟨(R Z1469 u30 30),Z5712,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6929,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z731 15),Z5013,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1783,Z5835,Z1783,Z1783⟩,⟨Z2679,(R (R (R Z7381 u40 40) u104 104) u118 118),Z2679,Z2679⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z759 15),Z5046,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1847,(R Z5946 u118 118),Z1847,Z1847⟩,⟨(R u113 Z2745 113),(R (R Z7473 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R u22 (R Z1102 u18 18) 22) u24 24) u30 30),Z5189,(R (R (R u22 (R Z1102 u18 18) 22) u24 24) u30 30),(R (R (R u22 (R Z1102 u18 18) 22) u24 24) u30 30)⟩,⟨(R u106 Z2110 106),Z6412,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2998,(R (R (R Z7832 u40 40) u104 104) u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z437 65),Z4800,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,Z5579,Z1381,Z1381⟩,⟨Z2338,Z6764,Z2338,Z2338⟩,(R Z3200 u30 30)⟩,⟨⟨(R u108 Z609 108),Z4956,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5750,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u113 Z2526 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3697,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u79 Z791 79),Z5101,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1900,Z6040,Z1900,Z1900⟩,⟨Z2829,(R (R Z7645 u40 40) u104 104),Z2829,Z2829⟩⟩,⟨⟨Z284,Z4033,Z284,Z284⟩,⟨(R u88 Z1218 88),Z5472,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6536,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R u127 Z3050 127)⟩,⟨⟨(R Z485 u42 42),Z4828,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u20 Z1402 20),Z5608,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2368,Z6825,Z2368,Z2368⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z659 79),Z4978,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1629 u30 30),Z5779,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7111 u40 40) u104 104),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3456⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,⟨(R u20 Z926 20),Z5125,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1934,Z6136,Z1934,Z1934⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7676 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z4609,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1285 u81 81),Z5529,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2235,Z6608,Z2235,Z2235⟩,(R Z3094 u44 44)⟩,⟨⟨(R u15 Z525 15),Z4867,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1426,Z5671,Z1426,Z1426⟩,⟨Z2388,(R (R Z6868 u40 40) u104 104),Z2388,Z2388⟩,(R u63 Z3268 63)⟩,⟨⟨(R u94 Z709 94),Z5000,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1734 u42 42),Z5808,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2635 113),Z7304,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3534⟩⟩,⟨⟨⟨Z189,Z3826,Z189,Z189⟩,⟨(R (R u20 Z995 20) u24 24),Z5157,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1989,Z6272,Z1989,Z1989⟩,⟨(R u113 Z2953 113),(R Z7768 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4749,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 (R u82 Z1325 82) 94),Z5553,(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6712 u118 118),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,(R u127 Z3152 127)⟩,⟨⟨Z577,Z4906,Z577,Z577⟩,⟨(R u94 Z1479 94),Z5716,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2454,(R (R Z6964 u40 40) u104 104),Z2454,Z2454⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z741 15),Z5019,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1798,Z5856,Z1798,Z1798⟩,⟨Z2687,Z7411,Z2687,Z2687⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z746 79),Z5025,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1814,Z5864,Z1814,Z1814⟩,⟨(R Z2698 u84 84),Z7426,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z194,Z3831,Z194,Z194⟩,⟨(R u22 Z1032 22),Z5163,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2016,Z6301,Z2016,Z2016⟩,⟨Z2966,Z7795,Z2966,Z2966⟩⟩,⟨⟨(R u88 Z393 88),Z4756,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u94 (R u82 Z1331 82) 94),Z5558,(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩,⟨(R u108 Z2293 108),Z6722,(R u108 Z2293 108),(R u108 Z2293 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z589 u44 44),Z4911,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1491,Z5722,Z1491,Z1491⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6975 u40 40) u104 104),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3658,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z764 15),Z5051,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 Z1864 108),Z5980,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u22 Z2768 22),(R Z7576 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨(R u88 Z1156 88),Z5422,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6428,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3006⟩,⟨⟨(R u65 Z449 65),Z4815,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,Z5584,Z1390,Z1390⟩,⟨Z2345,Z6783,Z2345,Z2345⟩,(R Z3224 u118 118)⟩,⟨⟨(R u15 Z621 15),Z4964,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5756,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5107,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1917,Z6072,Z1917,Z1917⟩,⟨(R u127 Z2846 127),(R (R Z7653 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4389,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5504,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2187 106),(R Z6564 u118 118),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u127 Z3062 127)⟩,⟨⟨Z496,Z4837,Z496,Z496⟩,⟨Z1407,Z5621,Z1407,Z1407⟩,⟨Z2376,(R (R Z6841 u40 40) u104 104),Z2376,Z2376⟩,(R u127 Z3256 127)⟩,⟨⟨Z682,Z4983,Z682,Z682⟩,⟨(R u88 Z1652 88),Z5785,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2596 49),Z7134,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3763,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R Z964 u81 81) u84 84),Z5140,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1948 u40 40),Z6156,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7734 u40 40) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z4737,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1292,Z5538,Z1292,Z1292⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z6639 u40 40) u104 104),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u79 Z545 79),Z4875,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1439,Z5700,Z1439,Z1439⟩,⟨(R u106 Z2393 106),Z6888,(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u63 Z3273 63)⟩,⟨⟨Z715,Z5006,Z715,Z715⟩,⟨Z1750,Z5813,Z1750,Z1750⟩,⟨(R u20 Z2662 20),(R (R Z7336 u40 40) u104 104),(R u20 Z2662 20),(R u20 Z2662 20)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),Z5032,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1821,Z5871,Z1821,Z1821⟩,⟨(R u49 Z2706 49),Z7433,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3848,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5171,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2028 u104 104),(R (R Z6323 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2988 u42 42),(R (R (R Z7821 u40 40) u104 104) u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z4760,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z5564,Z1343,Z1343⟩,⟨Z2302,(R Z6729 u118 118),Z2302,Z2302⟩,Z3177⟩,⟨⟨(R u108 Z595 108),Z4917,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u94 Z1530 94),Z5730,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2511 49),Z6981,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z768 15),Z5055,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1887,Z6000,Z1887,Z1887⟩,⟨Z2806,(R (R Z7612 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z262,Z3878,Z262,Z262⟩,⟨(R u88 Z1162 88),Z5441,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2168 106),Z6460,(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u106 Z3010 106)⟩,⟨⟨Z459,Z4820,Z459,Z459⟩,⟨Z1395,Z5596,Z1395,Z1395⟩,⟨Z2352,Z6792,Z2352,Z2352⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z645 79),Z4968,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5760,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),Z7069,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),Z5112,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1922,(R Z6096 u118 118),Z1922,Z1922⟩,⟨(R u127 Z2852 127),Z7664,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,Z4517,Z300,Z300⟩,⟨Z1259,Z5511,Z1259,Z1259⟩,⟨(R Z2211 u44 44),(R (R Z6576 u40 40) u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3073⟩,⟨⟨(R u106 Z501 106),Z4846,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u20 Z1411 20),Z5648,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u106 Z2380 106),(R (R Z6849 u40 40) u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z694 u30 30),Z4990,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5791,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z7155 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3510⟩⟩,⟨⟨⟨Z163,Z3773,Z163,Z163⟩,⟨(R Z969 u81 81),Z5146,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6244,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2921 49),(R (R Z7750 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4741,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u82 Z1316 82),Z5545,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u108 Z2276 108),(R (R (R Z6645 u40 40) u104 104) u118 118),(R u108 Z2276 108),(R u108 Z2276 108)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u79 Z556 79),Z4896,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1446 u84 84),Z5706,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6920,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z727 15),Z5010,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1761,Z5831,Z1761,Z1761⟩,⟨(R u20 Z2667 20),(R Z7360 u118 118),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),Z5043,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5906,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2739 113),(R (R Z7454 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3860,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R u22 (R Z1097 u18 18) 22) u24 24) u30 30),Z5184,(R (R (R u22 (R Z1097 u18 18) 22) u24 24) u30 30),(R (R (R u22 (R Z1097 u18 18) 22) u24 24) u30 30)⟩,⟨(R Z2105 u42 42),(R Z6344 u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2992,(R (R Z7829 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z424 1),Z4766,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1375,Z5575,Z1375,Z1375⟩,⟨Z2321,Z6739,Z2321,Z2321⟩,Z3194⟩,⟨⟨(R u108 Z604 108),Z4952,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 Z1539 94),Z5745,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 Z2518 49),(R Z6999 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3683,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z788 79),Z5093,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1896,Z6008,Z1896,Z1896⟩,⟨(R u63 Z2815 63),(R Z7630 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z275,Z3882,Z275,Z275⟩,⟨Z1181,Z5464,Z1181,Z1181⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6472,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R u63 Z3025 63)⟩,⟨⟨(R Z482 u42 42),Z4824,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u20 Z1399 20),Z5605,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2362,Z6819,Z2362,Z2362⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z656 79),Z4975,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,Z5774,Z1606,Z1606⟩,⟨(R u49 Z2549 49),(R (R Z7100 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z917,Z5117,Z917,Z917⟩,⟨Z1931,Z6120,Z1931,Z1931⟩,⟨(R Z2880 u40 40),(R (R Z7670 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z4585,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1265,Z5523,Z1265,Z1265⟩,⟨(R u108 Z2217 108),Z6600,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3086⟩,⟨⟨Z512,Z4859,Z512,Z512⟩,⟨Z1421,Z5663,Z1421,Z1421⟩,⟨(R u106 Z2385 106),(R (R Z6856 u40 40) u104 104),(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u94 Z705 94),Z4997,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5803,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z7295,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3528⟩⟩,⟨⟨⟨Z180,Z3816,Z180,Z180⟩,⟨(R u20 Z990 20),Z5154,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1975 u118 118),Z6264,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2946 113),(R Z7764 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4746,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u94 Z1321 94),Z5549,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z6652 u40 40) u104 104),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R u63 Z3128 63)⟩,⟨⟨Z567,Z4900,Z567,Z567⟩,⟨(R Z1470 u30 30),Z5713,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6931,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z732 15),Z5016,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1788,Z5836,Z1788,Z1788⟩,⟨Z2681,(R (R Z7382 u40 40) u104 104),Z2681,Z2681⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3642,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z760 15),Z5047,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z1852 108),Z5956,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2750 u118 118),Z7487,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1148,Z5190,Z1148,Z1148⟩,⟨(R u106 Z2115 106),Z6416,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3002,(R Z7849 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z440 65),Z4804,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,Z5580,Z1382,Z1382⟩,⟨Z2339,Z6767,Z2339,Z2339⟩,(R Z3201 u30 30)⟩,⟨⟨(R u108 Z610 108),Z4957,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z5751,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u113 Z2527 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3399⟩⟩,⟨⟨⟨Z88,Z3701,Z88,Z88⟩,⟨(R u79 Z792 79),Z5103,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1901,Z6052,Z1901,Z1901⟩,⟨(R u127 Z2834 127),Z7646,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z286,Z4109,Z286,Z286⟩,⟨(R u88 Z1228 88),Z5479,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6540,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u127 Z3051 127)⟩,⟨⟨Z486,Z4832,Z486,Z486⟩,⟨(R u20 Z1403 20),Z5612,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2369 u42 42),Z6826,(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z660 79),Z4979,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5780,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7112,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3458⟩⟩,⟨⟨⟨Z146,Z3759,Z146,Z146⟩,⟨Z937,Z5129,Z937,Z937⟩,⟨Z1941,Z6140,Z1941,Z1941⟩,⟨(R (R Z2884 u24 24) u40 40),Z7677,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z4611,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1286 u81 81),Z5530,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2241,(R Z6624 u118 118),Z2241,Z2241⟩,(R Z3095 u44 44)⟩,⟨⟨(R u15 Z531 15),Z4868,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1427,Z5676,Z1427,Z1427⟩,⟨Z2389,Z6878,Z2389,Z2389⟩,(R u63 Z3269 63)⟩,⟨⟨(R u94 Z711 94),Z5001,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1735,Z5809,Z1735,Z1735⟩,⟨(R u113 Z2636 113),Z7306,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3536⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3827,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z5159,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z1990,Z6280,Z1990,Z1990⟩,⟨(R u113 Z2955 113),(R (R Z7779 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4750,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1326 94),Z5554,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6715,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,(R u127 Z3153 127)⟩,⟨⟨Z579,Z4907,Z579,Z579⟩,⟨(R u94 Z1480 94),Z5717,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6968,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3316⟩,⟨⟨(R u79 Z742 79),Z5020,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1799,Z5858,Z1799,Z1799⟩,⟨Z2690,(R (R Z7416 u40 40) u104 104),Z2690,Z2690⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),Z5026,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1815,Z5867,Z1815,Z1815⟩,⟨(R Z2699 u84 84),(R (R Z7427 u40 40) u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u1 Z195 1),Z3832,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1063,Z5164,Z1063,Z1063⟩,⟨(R Z2024 u104 104),Z6304,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2976,(R (R Z7800 u40 40) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u88 Z396 88),Z4757,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u94 (R u82 Z1332 82) 94),Z5561,(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩,⟨Z2295,(R (R Z6724 u40 40) u104 104),Z2295,Z2295⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z590 u44 44),Z4912,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1499,Z5723,Z1499,Z1499⟩,⟨(R u108 Z2492 108),Z6976,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z765 15),Z5052,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1867 u104 104),Z5984,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u22 Z2769 22),(R (R Z7590 u40 40) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u22 Z250 22),Z3875,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u88 Z1158 88),Z5426,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6444 u118 118),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R u106 Z3007 106)⟩,⟨⟨(R u65 Z450 65),Z4816,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,Z5585,Z1392,Z1392⟩,⟨Z2348,Z6784,Z2348,Z2348⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z622 15),Z4965,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5757,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7032 u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5109,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1918,(R (R Z6075 u40 40) u104 104),Z1918,Z1918⟩,⟨(R u127 Z2847 127),Z7657,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4397,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5506,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2189,Z6568,Z2189,Z2189⟩,(R u127 Z3063 127)⟩,⟨⟨(R u106 Z498 106),Z4840,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u20 Z1408 20),Z5622,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2377,Z6844,Z2377,Z2377⟩,(R u127 Z3257 127)⟩,⟨⟨Z684,Z4987,Z684,Z684⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5786,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),(R Z7135 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3465⟩⟩,⟨⟨⟨Z159,Z3764,Z159,Z159⟩,⟨(R (R Z965 u81 81) u84 84),Z5142,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1957,(R Z6164 u118 118),Z1957,Z1957⟩,⟨Z2912,(R Z7739 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z4738,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1298,Z5539,Z1298,Z1298⟩,⟨(R u108 Z2273 108),(R (R Z6640 u40 40) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u108 Z3111 108)⟩,⟨⟨(R u79 Z550 79),Z4882,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1441 u84 84),Z5703,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨Z2398,Z6889,Z2398,Z2398⟩,(R u63 Z3274 63)⟩,⟨⟨(R u94 Z717 94),Z5007,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u106 Z1752 106),Z5814,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2664,Z7340,Z2664,Z2664⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),Z5033,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1822,Z5872,Z1822,Z1822⟩,⟨(R u49 Z2707 49),Z7444,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3854,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5178,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2029,(R (R Z6324 u40 40) u104 104),Z2029,Z2029⟩,⟨(R Z2989 u42 42),(R (R Z7822 u40 40) u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z4762,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,Z5565,Z1364,Z1364⟩,⟨Z2312,Z6730,Z2312,Z2312⟩,Z3182⟩,⟨⟨(R u108 Z600 108),Z4918,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u94 Z1532 94),Z5740,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2515 49),Z6992,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3670,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z785 79),Z5056,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1892,(R (R Z6001 u40 40) u104 104),Z1892,Z1892⟩,⟨(R u63 Z2808 63),(R (R Z7615 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u22 Z263 22),Z3879,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1167,Z5452,Z1167,Z1167⟩,⟨(R u106 Z2170 106),Z6464,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3013⟩,⟨⟨Z460,Z4821,Z460,Z460⟩,⟨(R u20 Z1396 20),Z5598,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2356,Z6806,Z2356,Z2356⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z646 79),Z4969,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5765,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),Z7070,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),Z5113,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1923,Z6100,Z1923,Z1923⟩,⟨Z2855,(R Z7665 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z302 15),Z4569,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1260,Z5517,Z1260,Z1260⟩,⟨(R Z2212 u44 44),Z6580,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3075⟩,⟨⟨(R u106 Z503 106),Z4848,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u20 Z1412 20),Z5650,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u106 Z2381 106),Z6852,(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z695 u30 30),Z4991,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5792,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3512⟩⟩,⟨⟨⟨Z172,Z3774,Z172,Z172⟩,⟨(R u20 Z978 20),Z5148,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1972 u104 104),Z6248,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z7751 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,Z4742,Z349,Z349⟩,⟨Z1318,Z5546,Z1318,Z1318⟩,⟨(R u108 Z2277 108),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3119⟩,⟨⟨(R u79 Z557 79),Z4897,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,Z5707,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6923,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z728 15),Z5011,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z5833,Z1765,Z1765⟩,⟨Z2668,(R (R Z7363 u40 40) u104 104),Z2668,Z2668⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z755 79),Z5044,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5918,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2743 113),Z7458,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R u22 (R Z1098 u18 18) 22) u24 24) u30 30),Z5187,(R (R (R u22 (R Z1098 u18 18) 22) u24 24) u30 30),(R (R (R u22 (R Z1098 u18 18) 22) u24 24) u30 30)⟩,⟨(R Z2107 u42 42),Z6348,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z2994 106),(R (R (R Z7830 u40 40) u104 104) u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4767,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1376,Z5577,Z1376,Z1376⟩,⟨Z2329,(R (R Z6741 u40 40) u104 104),Z2329,Z2329⟩,Z3198⟩,⟨⟨(R u108 Z606 108),Z4954,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u94 Z1542 94),Z5747,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2524 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z789 79),Z5096,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1897,(R Z6024 u118 118),Z1897,Z1897⟩,⟨(R u63 Z2821 63),Z7643,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z277,Z3883,Z277,Z277⟩,⟨(R u88 Z1216 88),Z5470,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6488 u118 118),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z483 u42 42),Z4825,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1400,Z5606,Z1400,Z1400⟩,⟨Z2363,Z6820,Z2363,Z2363⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z657 79),Z4976,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5776,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2569 113),(R Z7105 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z922 20),Z5118,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1932,Z6124,Z1932,Z1932⟩,⟨(R Z2881 u24 24),(R (R (R Z7671 u40 40) u104 104) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z315 15),Z4589,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1274,Z5527,Z1274,Z1274⟩,⟨(R u108 Z2223 108),(R (R Z6603 u40 40) u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R Z3092 u44 44)⟩,⟨⟨(R u15 Z518 15),Z4865,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1423,Z5668,Z1423,Z1423⟩,⟨(R u106 Z2386 106),(R (R Z6866 u40 40) u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u63 Z3266 63)⟩,⟨⟨Z706,Z4998,Z706,Z706⟩,⟨Z1712,Z5806,Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z7298,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3531⟩⟩,⟨⟨⟨Z185,Z3820,Z185,Z185⟩,⟨(R (R u20 (R Z991 u18 18) 20) u24 24),Z5155,(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z6266 u40 40) u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2947 113),(R Z7766 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4747,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u82 Z1322 82),Z5550,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6668 u118 118),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R u63 Z3140 63)⟩,⟨⟨Z568,Z4902,Z568,Z568⟩,⟨(R Z1471 u30 30),Z5714,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6934,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z735 15),Z5017,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1789,Z5837,Z1789,Z1789⟩,⟨Z2684,(R Z7395 u118 118),Z2684,Z2684⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨(R u15 Z761 15),Z5048,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 Z1853 108),Z5960,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u22 Z2757 22),Z7568,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3866,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1151 u24 24),Z5191,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2116 106),Z6420,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3003 106),(R Z7851 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4812,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1387,Z5581,Z1387,Z1387⟩,⟨Z2342,(R (R Z6772 u40 40) u104 104),Z2342,Z2342⟩,(R u94 Z3210 94)⟩,⟨⟨(R u108 Z611 108),Z4961,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5752,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2528 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z793 79),Z5104,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1905,Z6056,Z1905,Z1905⟩,⟨(R u127 Z2837 127),Z7649,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z288,Z4111,Z288,Z288⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5480,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z6543 u40 40) u104 104),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u127 Z3056 127)⟩,⟨⟨Z488,Z4833,Z488,Z488⟩,⟨Z1404,Z5613,Z1404,Z1404⟩,⟨(R Z2370 u42 42),(R Z6827 u118 118),(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u127 Z3253 127)⟩,⟨⟨Z669,Z4980,Z669,Z669⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5782,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7116 u118 118),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3760,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z943,Z5136,Z943,Z943⟩,⟨Z1942,(R (R Z6143 u40 40) u104 104),Z1942,Z1942⟩,⟨(R (R Z2885 u24 24) u40 40),Z7682,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z4613,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1287 u81 81),Z5531,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6628,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u79 Z539 79),Z4872,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1430,Z5678,Z1430,Z1430⟩,⟨Z2390,(R Z6881 u118 118),Z2390,Z2390⟩,(R u63 Z3270 63)⟩,⟨⟨Z712,Z5002,Z712,Z712⟩,⟨(R Z1736 u42 42),Z5810,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2647,(R (R Z7325 u40 40) u104 104),Z2647,Z2647⟩,Z3538⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3828,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1023,Z5160,Z1023,Z1023⟩,⟨(R Z1999 u40 40),(R Z6288 u118 118),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2956 113),(R (R (R Z7780 u40 40) u104 104) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4753,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 Z1327 94),Z5555,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u108 Z2285 108),Z6716,(R u108 Z2285 108),(R u108 Z2285 108)⟩,(R u127 Z3154 127)⟩,⟨⟨Z586,Z4908,Z586,Z586⟩,⟨(R u94 Z1481 94),Z5719,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6972,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3317⟩,⟨⟨(R u79 Z743 79),Z5021,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,Z5859,Z1809,Z1809⟩,⟨(R Z2695 u84 84),Z7420,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28625 ok28625)
