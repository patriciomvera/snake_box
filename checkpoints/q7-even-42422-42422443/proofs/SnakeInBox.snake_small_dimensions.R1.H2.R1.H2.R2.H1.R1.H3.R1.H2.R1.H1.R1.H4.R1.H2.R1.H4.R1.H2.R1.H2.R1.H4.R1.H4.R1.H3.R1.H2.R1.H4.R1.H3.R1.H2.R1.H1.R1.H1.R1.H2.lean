import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29142 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260709) (lf 801734196187250730) (lf 90117)) (node (lf 6509830173) (lf 6862891436130552741904) (lf 6509830173) (lf 6509830173)) (node (lf 1581121) (lf 123157382692916) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314408036) (lf 990907373118521426) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 79790579942186610048679940) (lf 3440975) (lf 9003074058645175894072) (lf 79790579942186610048679940)) (node (lf 10994520702000933650442) (lf 819754091852234776) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893165199) (lf 136353804124246) (lf 13893165199) (lf 13893165199)) (node (lf 68727329415221) (lf 9002758780282980319240) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10805715085) (lf 3375485) (lf 10805715085) (lf 10805715085)) (node (lf 64325255864371) (lf 8043591149838238384156) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029675210) (lf 105012756250636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 8560027917512914272268) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378259) (lf 548904) (lf 1946378259) (lf 1946378259)) (node (lf 66524279136281) (lf 963875879145439272) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315726437) (lf 105014769516586) (lf 7315726437) (lf 7315726437)) (node (lf 8658067553) (lf 8707610890496253411364) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597579) (lf 3326251) (lf 1062942977796276266) (lf 1597579)) (node (lf 352291) (lf 98965710602256) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 117659958689846) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 1099008064269221996) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 3391835) (lf 1062977062656868412) (lf 13624254603)) (node (lf 1433647) (lf 864793387331960856) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 9150666047623862812768) (lf 14698602707) (lf 14698602707)) (node (lf 16712114357) (lf 8560090965708674318344) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161191059) (lf 810737552788455440) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 8855301932278463594524) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101305051) (lf 860288693830090772) (lf 15101305051) (lf 15101305051)) (node (lf 68727732019293) (lf 76971720081420) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15944730714125) (lf 12215148598) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565532897460) (lf 1080987063388209192) (lf 105565532897460) (lf 105565532897460)) (node (lf 7047274535) (lf 909828286174543928) (lf 7047274535) (lf 7047274535)) (node (lf 17248821441) (lf 9002839860469435924516) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074084997) (lf 3277113) (lf 1062947375842623538) (lf 11074084997)) (node (lf 1026919682161262724) (lf 136349106503696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047012421) (lf 131953878499386) (lf 7047012421) (lf 7047012421)) (node (lf 1657395039200723048) (lf 6051198663690790535176) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10537246859) (lf 3228003) (lf 1098987168514900038) (lf 10537246859)) (node (lf 12953444497) (lf 16643981336) (lf 12953444497) (lf 12953444497)) (node (lf 118211661586583) (lf 860280996443275272) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 1044909887320457224) (lf 16577880279) (lf 16577880279))) (node (node (lf 12147925139) (lf 105564055535640) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 9298275991627431346204) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 105014366797860) (lf 1827035) (lf 1827035)) (node (lf 139104664527069) (lf 8560036929110215540756) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506840682637) (lf 1080969474624847936) (lf 121506840682637) (lf 121506840682637)) (node (lf 102816351084699) (lf 105564793733166) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642281) (lf 108864469516356) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326221) (lf 8560280132286187012132) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 101160975892536) (lf 11208417415)) (node (lf 31338833174565) (lf 1134992876326060056) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328519691862294538) (lf 8855401031261475225664) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679251) (lf 738665110243147784) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706443) (lf 3539313) (lf 13892706443) (lf 13892706443)) (node (lf 92487031319405306755432466) (lf 963856087935942684) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526963769369) (lf 1044940126038065160) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955257345633878072) (lf 8560199052099731406856) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429642887) (lf 864780749122306076) (lf 14429642887) (lf 14429642887)) (node (lf 135801968418983) (lf 1135006070465789992) (lf 135801968418983) (lf 135801968418983)) (node (lf 942187) (lf 1098983323445657636) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 1044916484390289428) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778255) (lf 1080983768276009050) (lf 778255) (lf 778255)) (node (lf 68723839311925) (lf 8043600170231632674868) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449960491) (lf 945864779774967878) (lf 7449960491) (lf 7449960491)) (node (lf 3490073) (lf 8560118003799113007142) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 8560118005998136262698) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 9297861653864642740240) (lf 4362346513) (lf 4362346513)) (node (lf 11806492703664705601592) (lf 9298122882434240004148) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1639378441600868452) (lf 120959097602136) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9664798854) (lf 3195219) (lf 127550328700988) (lf 9664798854)) (node (lf 11745452171) (lf 963869282075574296) (lf 11745452171) (lf 11745452171)) (node (lf 15101190289) (lf 138553095848026) (lf 15101190289) (lf 15101190289)) (node (lf 13724936103172250681396) (lf 765686708007419912) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1319057) (lf 3539325) (lf 1319057) (lf 1319057)) (node (lf 29140480991253) (lf 6863008536317934354460) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 945860934504169484) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 765688906493804556) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127827) (lf 131952334995496) (lf 6107127827) (lf 6107127827)) (node (lf 31339638497305) (lf 1135012667535654952) (lf 31339638497305) (lf 31339638497305)) (node (lf 7852630117) (lf 1044940128319766570) (lf 7852630117) (lf 7852630117)) (node (lf 8658034753) (lf 6789203550022498926628) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3457327) (lf 828760192534904882) (lf 872488965)) (node (lf 1400995) (lf 100065222246416) (lf 1400995) (lf 1400995)) (node (lf 5839118407) (lf 138550679928886) (lf 5839118407) (lf 5839118407)) (node (lf 16175194319) (lf 6567671468958578475016) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 3244381) (lf 1062958370958917700) (lf 13624369291)) (node (lf 11142328850567594852390) (lf 1135009369000722456) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14832787605) (lf 105012488036360) (lf 14832787605) (lf 14832787605)) (node (lf 2023543) (lf 828737102790721544) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 10939924496) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 117658213859356) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853149) (lf 891794096455729172) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 8560181039900245147660) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 1135007172595253302) (lf 51129237020685) (lf 51129237020685)) (node (lf 136352328261814) (lf 1135039055815114792) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040927463) (lf 101161445818424) (lf 16040927463) (lf 16040927463)) (node (lf 3219847) (lf 1044925280483246116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 738671712145571973) (lf 3506491) (lf 8560199075189475590194) (lf 738671712145571973)) (node (lf 56628003266567) (lf 9298239956233342550032) (lf 56628003266567) (lf 56628003266567)) (node (lf 7047012361) (lf 9298167921729048674362) (lf 7047012361) (lf 7047012361)) (node (lf 16175194345) (lf 666607515668217864) (lf 16175194345) (lf 16175194345))) (node (node (lf 702640716170477700) (lf 3211625) (lf 1098999263142838360) (lf 702640716170477700)) (node (lf 1974417) (lf 1135024762163740696) (lf 1974417) (lf 1974417)) (node (lf 999917328870719638) (lf 105012487749640) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577650871) (lf 909801896486141960) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147925125) (lf 1597464) (lf 12147925125) (lf 12147925125)) (node (lf 65424633258023) (lf 864786790262095912) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450695256) (lf 891817740586237988) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1153060609606910172) (lf 801722103438393364) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 990879889489084564) (lf 15033720928) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 855786745484361882) (lf 113261375242286) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136905372803303) (lf 115461539381316) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457297) (lf 9003074047650059616292) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3162439) (lf 8560181064089500958776) (lf 1122313)) (node (lf 57728185999399) (lf 105557411561496) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053962173398212802) (lf 9298167925027583557696) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7718199347) (lf 8560027915313891016712) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 3277173) (lf 1187857) (lf 1187857)) (node (lf 102816485367955) (lf 1116978477548240924) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133398278219) (lf 1098983321566609416) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 1062924286098604040) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31338296188949) (lf 963859940924637212) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653869361651826838) (lf 927841584031383592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 860288695038050342) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 1062930883168370708) (lf 2105535) (lf 2105535))) (node (node (lf 1319055) (lf 1135030262339436640) (lf 1319055) (lf 1319055)) (node (lf 11658900736126696767540) (lf 102266661453876) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16846266603) (lf 1044943978019749958) (lf 16846266603) (lf 16846266603)) (node (lf 3440925) (lf 891803990382575654) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 891806189405896746) (lf 1335429)) (node (lf 12953329821) (lf 864770297587630096) (lf 12953329821) (lf 12953329821)) (node (lf 12953526433) (lf 102266795671606) (lf 12953526433) (lf 12953526433)) (node (lf 139104396091621) (lf 129755190755416) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1812045835) (lf 3342675) (lf 990900775847247932) (lf 1812045835)) (node (lf 1400997) (lf 1135006070465789976) (lf 1400997) (lf 1400997)) (node (lf 131956429406352) (lf 136355548954736) (lf 131956429406352) (lf 131956429406352)) (node (lf 139104933028083) (lf 8560054936911655288840) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422740499) (lf 3441023) (lf 3422740499) (lf 3422740499)) (node (lf 33538930286613) (lf 7084387479601361141788) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605853) (lf 1044912086343999500) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 828739303156154380) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 837768497676632116) (lf 10537361547) (lf 10537361547)) (node (lf 66524816023593) (lf 15033172008) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852564517) (lf 105015306387506) (lf 7852564517) (lf 7852564517)) (node (lf 17249050873) (lf 8560090981101837107236) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3227955) (lf 97861098766386) (lf 1409392645)) (node (lf 55528894308389) (lf 105562780467216) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 9298276005921082507318) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911023) (lf 7305541231908302716936) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944059559947) (lf 3375457) (lf 127550328864836) (lf 15944059559947)) (node (lf 16040452267) (lf 1080969471201902616) (lf 16040452267) (lf 16040452267)) (node (lf 14765670548) (lf 127556167467103) (lf 14765670548) (lf 14765670548)) (node (lf 8121147447) (lf 8117396129536604045320) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 1080953530431176720) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 136349911810076) (lf 134702591025317) (lf 134702591025317)) (node (lf 139103322218653) (lf 990873288258060308) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419804) (lf 8707908114877520871436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127537679366701088780) (lf 1008908582051905594) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 67624059232307) (lf 7600869301964008489006) (lf 67624059232307) (lf 67624059232307)) (node (lf 16040911047) (lf 1044936275599810616) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 90165859614756) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 8707908135768241799218) (lf 2617368583)) (node (lf 100617059360903) (lf 819740897712504856) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047159817) (lf 113262583201856) (lf 7047159817) (lf 7047159817)) (node (lf 17248952557) (lf 8559955857719852957704) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154255887) (lf 3309933) (lf 9003056064037875679324) (lf 3154255887)) (node (lf 30240126951443) (lf 1135030259721961496) (lf 30240126951443) (lf 30240126951443)) (node (lf 6510288983) (lf 891817738707189768) (lf 6510288983) (lf 6510288983)) (node (lf 66528306077753) (lf 1044909887320522760) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910023) (lf 123156241842200) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730989123407855638) (lf 1008901980485435432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450662432) (lf 945860936114782244) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056879) (lf 828743699860488212) (lf 1056879) (lf 1056879))) (node (node (lf 270359) (lf 16912769148) (lf 270359) (lf 270359)) (node (lf 9224227823600260169882) (lf 136351119769646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131957033582820) (lf 120952655151172) (lf 131957033582820) (lf 131957033582820)) (node (lf 3178773) (lf 801731997163995174) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1677795335) (lf 3539273) (lf 990893079266000952) (lf 1677795335)) (node (lf 57727112224777) (lf 131948911853592) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058124478159274122) (lf 117661569302606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 6567788562548890320904) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971784716) (lf 3375481) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8929061901273753084066) (lf 7084333436405832597532) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357895706) (lf 738667311078342668) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284712) (lf 8707908112678497615880) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 48932092846089) (lf 98959536488483) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772813353) (lf 1135007169977434152) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990887) (lf 945860936248999974) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 9003056024455457079316) (lf 2023663) (lf 2023663))) (node (node (lf 1564827) (lf 810727101253746704) (lf 1564827) (lf 1564827)) (node (lf 532543) (lf 105565196386356) (lf 532543) (lf 532543)) (node (lf 16040943787) (lf 111063492919370) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 1098969576328626214) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 1098971775351947306) (lf 1335431)) (node (lf 15101075617) (lf 95667175669776) (lf 15101075617) (lf 15101075617)) (node (lf 581699) (lf 8265006136212335362102) (lf 581699) (lf 581699)) (node (lf 1135039063399416036) (lf 1062970465587028060) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033287691) (lf 3277145) (lf 129749620555836) (lf 5033287691)) (node (lf 1351821) (lf 1008906378532012056) (lf 1351821) (lf 1351821)) (node (lf 12470512453668972421186) (lf 9298167937122211463254) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104933028069) (lf 801715504489578504) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 82814444134824463330082835) (lf 1335363) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325255864341) (lf 9150422815860589019164) (lf 64325255864341) (lf 64325255864341)) (node (lf 12839492374438441861148) (lf 860277698713649172) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9298289549712696230074) (lf 76971720015884) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 1008905283517022260) (lf 12550627467) (lf 12550627467)) (node (lf 106115288719541) (lf 1080977167783411752) (lf 106115288719541) (lf 106115288719541)) (node (lf 15638241445) (lf 105015708975160) (lf 15638241445) (lf 15638241445)) (node (lf 17249018097) (lf 828752497295687716) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 891810587452407858) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 117657408552976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 963883583311200390) (lf 9150449853951027707962) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13577380161132323242088) (lf 8117197971152999383048) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1206980094371930122) (lf 3490145) (lf 1099005860212703300) (lf 1206980094371930122)) (node (lf 8781505959233624260750) (lf 14362001432) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 666607518017028104) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 74771354583048) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182836931262867980292) (lf 10939072536) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098979476296319140) (lf 8855401011470265925660) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 778331) (lf 860280998322323492) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 738671707312914452) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572230805) (lf 12886237248) (lf 121506572230805) (lf 121506572230805)) (node (lf 67623924949035) (lf 100067235512366) (lf 67623924949035) (lf 67623924949035)) (node (lf 15503777959) (lf 111057050353724) (lf 15503777959) (lf 15503777959)) (node (lf 3293449) (lf 891802892078989348) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 990893079265771576) (lf 11208302727)) (node (lf 1035927981531652258) (lf 963856087935844376) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 131954281152576) (lf 1663051) (lf 1663051)) (node (lf 1974505) (lf 6272631650169745866760) (lf 1974505) (lf 1974505))) (node (node (lf 9731956875) (lf 3441009) (lf 9731956875) (lf 9731956875)) (node (lf 63225878437907) (lf 810733698323644444) (lf 63225878437907) (lf 63225878437907)) (node (lf 5973401625) (lf 945830694914506760) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445950943288) (lf 8560181037701221892104) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3691175943) (lf 89620666974236) (lf 3691175943) (lf 3691175943)) (node (lf 135802102669491) (lf 864790088797028392) (lf 135802102669491) (lf 135802102669491)) (node (lf 876645) (lf 990882084351082532) (lf 876645) (lf 876645)) (node (lf 1007711) (lf 81369766526996) (lf 1007711) (lf 1007711))) (node (node (lf 221199) (lf 1117010366271782998) (lf 221199) (lf 221199)) (node (lf 33539064504349) (lf 9298276001523035996206) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925227) (lf 129749620613188) (lf 1925227) (lf 1925227)) (node (lf 3375385) (lf 9002812839971183280166) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541666230281) (lf 3260747) (lf 8560280143281303289912) (lf 22541666230281)) (node (lf 10920940896786378424328) (lf 864786790262095896) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 13893198023) (lf 136353267253326) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 747672310840082440) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187983) (lf 3506553) (lf 1187983) (lf 1187983)) (node (lf 1482805) (lf 6862999529118679597084) (lf 1482805) (lf 1482805)) (node (lf 138003542139083) (lf 860288693293219852) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315186360) (lf 6272559594774731063308) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 84628054252196339615170568) (lf 102265520603176) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953558553) (lf 1080966172666970152) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925283) (lf 1062954526560845862) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 747687702123823140) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8191210140627507527822) (lf 1008885487810838544) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1581247) (lf 9298023803242437673012) (lf 1581247) (lf 1581247)) (node (lf 9224444023324234301610) (lf 1062960569982378058) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522847) (lf 1044926379995103270) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 8560090984400371990570) (lf 155653)) (node (lf 2214797329) (lf 7084252365015470014480) (lf 2214797329) (lf 2214797329)) (node (lf 35738222010401) (lf 131953475846196) (lf 35738222010401) (lf 35738222010401)) (node (lf 1639371844329750628) (lf 1044950575089516626) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 79174032212100) (lf 3490127) (lf 108856349327420) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 837768490630152216) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714383) (lf 138552827412566) (lf 16040714383) (lf 16040714383)) (node (lf 68727597867061) (lf 6567806576947399835656) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187981) (lf 3391869) (lf 1187981) (lf 1187981)) (node (lf 33538661834789) (lf 8264952078723155656732) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191345281055680184474) (lf 76972189843468) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332411) (lf 6789149493632830849036) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959660571) (lf 117658683621416) (lf 3959660571) (lf 3959660571)) (node (lf 35737953542185) (lf 1008911876090232872) (lf 35737953542185) (lf 35737953542185)) (node (lf 7852597349) (lf 93464864260138) (lf 7852597349) (lf 7852597349)) (node (lf 8658067521) (lf 9002758795676143108132) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335443) (lf 3359023) (lf 1098971775352111146) (lf 1335443)) (node (lf 417827) (lf 8264952072126085890064) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 119858981978166) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 5460866824533992112136) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 3440987) (lf 909835981346619460) (lf 11476787339)) (node (lf 25841409253391) (lf 12482723864) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 9298240000213807661152) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 8707664918298619166728) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013723795) (lf 819744752043212816) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 9150449837458353291292) (lf 101716973740197) (lf 101716973740197)) (node (lf 139103322218715) (lf 105013293056020) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732019261) (lf 1044912086343778316) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537319477269) (lf 1008906383028650038) (lf 33537319477269) (lf 33537319477269)) (node (lf 1116998273120780468) (lf 1117015860944044072) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7449927719) (lf 945860937456959544) (lf 7449927719) (lf 7449927719)) (node (lf 9482761497348356702400) (lf 90164517371940) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 1098976173398458418) (lf 10000375941)) (node (lf 1368103) (lf 138548129792016) (lf 1368103) (lf 1368103)) (node (lf 4765294601) (lf 136351925076026) (lf 4765294601) (lf 4765294601)) (node (lf 1657395039200706664) (lf 6124985639985762959368) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731940485) (lf 3260771) (lf 9003056051943247773766) (lf 9731940485)) (node (lf 16174817455) (lf 16912449560) (lf 16174817455) (lf 16174817455)) (node (lf 135804116164759) (lf 860288693024784392) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880247) (lf 1062924286098374664) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339626117) (lf 286744) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772796967) (lf 810743593928343592) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827031) (lf 90166329311268) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131228) (lf 765693305077186580) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572181645) (lf 1116998271643877440) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001260109995) (lf 7896071250339426730030) (lf 138001260109995) (lf 138001260109995)) (node (lf 7584161833) (lf 108858027065412) (lf 7584161833) (lf 7584161833)) (node (lf 3375377) (lf 9003001990056021557284) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 1044936275599589432) (lf 13355901063)) (node (lf 22542605918217) (lf 95660598951960) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 8265123235300205346880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 7305649318299359805448) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222791) (lf 3539315) (lf 11745222791) (lf 11745222791)) (node (lf 102816619602099) (lf 981870486713860124) (lf 102816619602099) (lf 102816619602099)) (node (lf 8120901657) (lf 1044909887320743944) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554793) (lf 8707773004689676255240) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429905047) (lf 10469269532) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 837769590141796392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 860280998456541222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 1062930883168206868) (lf 2105595) (lf 2105595))) (node (node (lf 86441664369572614215221262) (lf 1117012565295038554) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311901) (lf 9150404814656219037748) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255266859) (lf 108864469663814) (lf 8255266859) (lf 8255266859)) (node (lf 3522841) (lf 8707691956389057855526) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 93463052255274) (lf 1106053)) (node (lf 6509830161) (lf 783705503087001616) (lf 6509830161) (lf 6509830161)) (node (lf 96718788228421268288241696) (lf 9298167918430513791028) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104396091627) (lf 120952655151192) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9664798852) (lf 3227987) (lf 129749620391996) (lf 9664798852)) (node (lf 12550758539) (lf 981883680853491736) (lf 12550758539) (lf 12550758539)) (node (lf 16107962574) (lf 131956428636256) (lf 16107962574) (lf 16107962574)) (node (lf 13724918087124272316468) (lf 7305676339897124077576) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 7084369465202851627036) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810525) (lf 105012756414476) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 765688908372852748) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959644171) (lf 136350381572136) (lf 3959644171) (lf 3959644171)) (node (lf 66524279119913) (lf 13825065000) (lf 66524279119913) (lf 66524279119913)) (node (lf 7315693637) (lf 1044928579018416170) (lf 7315693637) (lf 7315693637)) (node (lf 8657969249) (lf 801730897652367396) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 828760193877082162) (lf 1409359877)) (node (lf 1466531) (lf 9297978747454954586128) (lf 1466531) (lf 1466531)) (node (lf 6912860231) (lf 8265123229802647207990) (lf 6912860231) (lf 6912860231)) (node (lf 16040943823) (lf 6789032397843495747592) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 3277149) (lf 1098987168514752580) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 12885426200) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443400341) (lf 105012756471820) (lf 16443400341) (lf 16443400341)) (node (lf 8121147507) (lf 7305739390291907379208) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161436819) (lf 963859940119330832) (lf 14161436819) (lf 14161436819)) (node (lf 134702322573477) (lf 119857237147676) (lf 134702322573477) (lf 134702322573477)) (node (lf 139103053766813) (lf 909808494965243924) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366077) (lf 1044912086343942156) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569877) (lf 864793393975787578) (lf 51131384569877) (lf 51131384569877)) (node (lf 136352328261812) (lf 1135043453861691432) (lf 136352328261812) (lf 136352328261812)) (node (lf 16577798375) (lf 122607895248952) (lf 16577798375) (lf 16577798375)) (node (lf 3227907) (lf 1062939679261163556) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3178813) (lf 1044932977064869938) (lf 1105927)) (node (lf 56628540137479) (lf 9298275985030361579536) (lf 56628540137479) (lf 56628540137479)) (node (lf 7047159877) (lf 9150666026733141884986) (lf 7047159877) (lf 7047159877)) (node (lf 1974511) (lf 666607516205088776) (lf 1974511) (lf 1974511))) (node (node (lf 1171471) (lf 3178861) (lf 1062977062656868440) (lf 1171471)) (node (lf 131954281660560) (lf 1008926169741606936) (lf 131954281660560) (lf 131954281660560)) (node (lf 1108007568553951382) (lf 74773166522376) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9150697582724241866934) (lf 945830694041976840) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 810733704834072708) (lf 117658683621400) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633258007) (lf 11677319208) (lf 65424633258007) (lf 65424633258007)) (node (lf 12986944728738600517664) (lf 891802892548751396) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1139548161054703836) (lf 8560090972305744085012) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990879889489084556) (lf 16107462768) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1126004372998078634) (lf 117659421818926) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136905372803301) (lf 115455096930372) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490065) (lf 6567806593440074252326) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13745036271623) (lf 3211591) (lf 909828285704781880) (lf 13745036271623)) (node (lf 57727112241161) (lf 327704) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982089117834) (lf 9150666030031676768320) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111830139851395719213236274) (lf 8707601867903835865096) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9346855575561) (lf 3309941) (lf 9346855575561) (lf 9346855575561)) (node (lf 133603213615283) (lf 1134992876326158364) (lf 133603213615283) (lf 133603213615283)) (node (lf 67626206978131) (lf 1098953083654496264) (lf 67626206978131) (lf 67626206978131)) (node (lf 141303956283577) (lf 1098953083654438920) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 31337759285257) (lf 1008895937198424092) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 1008906378532012072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 105014501015590) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 1098959680724205588) (lf 2056439) (lf 2056439))) (node (node (lf 1564833) (lf 1117024659922944112) (lf 1564833) (lf 1564833)) (node (lf 11658900734477227950108) (lf 8264979113515059462196) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15906726091) (lf 1044943972181205062) (lf 15906726091) (lf 15906726091)) (node (lf 3473693) (lf 91265371176998) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 909820588183814186) (lf 1597573)) (node (lf 15100813469) (lf 9664004112) (lf 15100813469) (lf 15100813469)) (node (lf 17248559289) (lf 9150422830154240180278) (lf 17248559289) (lf 17248559289)) (node (lf 16175177957) (lf 129749620613208) (lf 16175177957) (lf 16175177957))) (node (node (lf 2885787659) (lf 3359063) (lf 1044943972181000252) (lf 2885787659)) (node (lf 1400973) (lf 837769590141796376) (lf 1400973) (lf 1400973)) (node (lf 16107962512) (lf 138554572243056) (lf 16107962512) (lf 16107962512)) (node (lf 16712114419) (lf 8707628889501600137224) (lf 16712114419) (lf 16712114419))) (node (node (lf 3422773267) (lf 3473791) (lf 3422773267) (lf 3422773267)) (node (lf 64325524332597) (lf 102265050841116) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725987057693) (lf 1062954524816015372) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 8560117989505461846028) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 864790095440904244) (lf 12550643867) (lf 12550643867)) (node (lf 66524816023577) (lf 16107044904) (lf 66524816023577) (lf 66524816023577)) (node (lf 6778560549) (lf 97862910771250) (lf 6778560549) (lf 6778560549)) (node (lf 17249050865) (lf 9002812838871671652388) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 97862440943666) (lf 2483134469)) (node (lf 10773132748219717271556) (lf 8265006115321614434320) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 118211393151111) (lf 105565599039546) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040714415) (lf 7453115184498247565320) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944059559941) (lf 3408225) (lf 129749620555844) (lf 15944059559941)) (node (lf 11745419407) (lf 1116998268757737496) (lf 11745419407) (lf 11745419407)) (node (lf 16376283284) (lf 860264503768612872) (lf 16376283284) (lf 16376283284)) (node (lf 7986896951) (lf 8560117987306438590472) (lf 7986896951) (lf 7986896951))) (node (node (lf 83417800140907063963435012) (lf 1116982327450206224) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025301) (lf 138548935098396) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353181) (lf 1044940126843371540) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658419772) (lf 6567779561946705330196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280084) (lf 1080966176089964602) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064422427) (lf 9297969756748374245422) (lf 33539064422427) (lf 33539064422427)) (node (lf 16040911015) (lf 1098983324787834936) (lf 16040911015) (lf 16040911015)) (node (lf 3293443) (lf 1044925280483311652) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 9003056040948131495986) (lf 4765048839)) (node (lf 127005875364007) (lf 837755296490422296) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477237857080344584) (lf 117660629778496) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1974509) (lf 8707529810309797806088) (lf 1974509) (lf 1974509))) (node (node (lf 5301739535) (lf 3342701) (lf 9003074085033454960744) (lf 5301739535)) (node (lf 32439150206995) (lf 1117024657037197336) (lf 32439150206995) (lf 32439150206995)) (node (lf 66526963769431) (lf 891787499385962504) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305946681) (lf 1062924286098440200) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691192343) (lf 131952334995480) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 1080959575597105192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17248821469) (lf 105014367027236) (lf 17248821469) (lf 17248821469)) (node (lf 1056863) (lf 828743701202665492) (lf 1056863) (lf 1056863))) (node (node (lf 270351) (lf 981902377450422358) (lf 270351) (lf 270351)) (node (lf 35738222026805) (lf 138550143057966) (lf 35738222026805) (lf 35738222026805)) (node (lf 136355080093924) (lf 127556167467076) (lf 136355080093924) (lf 136355080093924)) (node (lf 3277077) (lf 801731997700866086) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13745036271621) (lf 3162443) (lf 1044936275599753272) (lf 13745036271621)) (node (lf 57728185999369) (lf 136347495235608) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 119860592590926) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 6789149491433807593480) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784712) (lf 3424633) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8929043885775664726162) (lf 95667980976156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733439179) (lf 860278797688422412) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360888) (lf 9003056017858387312648) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84626873552489231146975240) (lf 98966985670696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339772813337) (lf 864793387331960872) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892547) (lf 91265841168422) (lf 1892547) (lf 1892547)) (node (lf 2023615) (lf 6272640672762163413028) (lf 2023615) (lf 2023615))) (node (node (lf 1826971) (lf 819734300642705424) (lf 1826971) (lf 1826971)) (node (lf 516155) (lf 8265006135112823734324) (lf 516155) (lf 516155)) (node (lf 16846250187) (lf 111057050468426) (lf 16846250187) (lf 16846250187)) (node (lf 3440927) (lf 990883183661187110) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 8560181056392919564330) (lf 1597575)) (node (lf 1335331) (lf 9297942718657935556624) (lf 1335331) (lf 1335331)) (node (lf 614467) (lf 8855301946572114755638) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 1062977068226936936) (lf 1957999) (lf 1957999))) (node (node (lf 2885902347) (lf 3293529) (lf 134148203937852) (lf 2885902347)) (node (lf 1941669) (lf 1080963973643681816) (lf 1941669) (lf 1941669)) (node (lf 12470404365078690807826) (lf 9150666042126304673878) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980582645) (lf 801715505026449416) (lf 16980582645) (lf 16980582645))) (node (node (lf 10134659219) (lf 89619861536784) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 9297996768450533867548) (lf 33538661720085) (lf 33538661720085)) (node (lf 12839492374438441861148) (lf 738671709124853780) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2072701) (lf 1044912086343712780) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 1080962877555081268) (lf 14698373275) (lf 14698373275)) (node (lf 136901614297269) (lf 1080981565829988392) (lf 136901614297269) (lf 136901614297269)) (node (lf 16443613413) (lf 101161445589048) (lf 16443613413) (lf 16443613413)) (node (lf 17249018081) (lf 8117396144929766834212) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 909824986230325298) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 119856431841296) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035941177349128326) (lf 9298023806540972556346) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13577380161132323242088) (lf 8559919828922833928200) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1206980094170578948) (lf 3514795) (lf 1099008059235991620) (lf 1206980094170578948)) (node (lf 1581231) (lf 14630469656) (lf 1581231) (lf 1581231)) (node (lf 48934106587207) (lf 860277697908342792) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130791) (lf 891787497708158984) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931263069331460) (lf 98966985670680) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1098979476296319124) (lf 9298167905236374257692) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778327) (lf 860285396368900132) (lf 778327) (lf 778327)) (node (lf 139105067180253) (lf 8560027921910960783380) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230797) (lf 12885450816) (lf 121506572230797) (lf 121506572230797)) (node (lf 94905178124558541550665770) (lf 9297978763947629002798) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076870068535266164902) (lf 12818513980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178765) (lf 8560181053094384680996) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 1044936275599523896) (lf 13355786375)) (node (lf 1035923583015338118) (lf 1008892084880637976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328519692063694914) (lf 136352327729216) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2105585) (lf 6567779555349635563528) (lf 2105585) (lf 2105585))) (node (node (lf 9731956871) (lf 3457393) (lf 9731956871) (lf 9731956871)) (node (lf 92484965266054652776169490) (lf 837755296490520604) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 66526426882073) (lf 105012487979016) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950812216) (lf 8707754990291166740488) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282159251) (lf 810737553593761820) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 12080021544) (lf 101717107859607) (lf 101717107859607)) (node (lf 942181) (lf 1044940127917113380) (lf 942181) (lf 942181)) (node (lf 974959) (lf 1044916484390223892) (lf 974959) (lf 974959))) (node (node (lf 778267) (lf 1135024764781297750) (lf 778267) (lf 778267)) (node (lf 68723570860085) (lf 6863008549512073887796) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449976939) (lf 134153237332036) (lf 7449976939) (lf 7449976939)) (node (lf 3408153) (lf 828753594928267302) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1677860873) (lf 3293515) (lf 9003002001051137835064) (lf 1677860873)) (node (lf 1400875) (lf 11677319192) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 119861129461846) (lf 16040714443) (lf 16040714443)) (node (lf 16309182643) (lf 8117315064743311228936) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940489) (lf 3539321) (lf 9731940489) (lf 9731940489)) (node (lf 33538930286643) (lf 7084360458003596869660) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733373595) (lf 828739303625916428) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410180968632) (lf 6567707499954620760076) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 84628054252200188107210760) (lf 105564055535656) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524816023607) (lf 1135009369000722472) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990819) (lf 1098983323579875366) (lf 1990819) (lf 1990819)) (node (lf 2105473) (lf 747687704002871332) (lf 2105473) (lf 2105473))) (node (node (lf 2214830105) (lf 1080943082922508304) (lf 2214830105) (lf 2214830105)) (node (lf 1564859) (lf 113261777895476) (lf 1564859) (lf 1564859)) (node (lf 1941613) (lf 1098989372571549770) (lf 1941613) (lf 1941613)) (node (lf 3178789) (lf 8560280133385698639910) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155655) (lf 3326245) (lf 828755793951522858) (lf 155655)) (node (lf 4362346521) (lf 85771570872336) (lf 4362346521) (lf 4362346521)) (node (lf 70922862567481) (lf 136351522422836) (lf 70922862567481) (lf 70922862567481)) (node (lf 1639378441600868458) (lf 1044950569250971730) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 79174032212100) (lf 3539279) (lf 111055641018428) (lf 79174032212100)) (node (lf 10994736881380117200906) (lf 864790088797028376) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 123159932829786) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681444) (lf 6789167505832317108232) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10805715081) (lf 3416479) (lf 10805715081) (lf 10805715081)) (node (lf 33538661834773) (lf 8855247889082935050268) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675162) (lf 891789698409218060) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 747674507984289804) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 119857706909736) (lf 6107144219) (lf 6107144219)) (node (lf 35737953542169) (lf 1080969471201902632) (lf 35737953542169) (lf 35737953542169)) (node (lf 7047258181) (lf 945860936517435434) (lf 7047258181) (lf 7047258181)) (node (lf 8658034801) (lf 765702100633337892) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597587) (lf 3408175) (lf 8707908131370195288106) (lf 1597587)) (node (lf 1351843) (lf 8855247882485865283600) (lf 1351843) (lf 1351843)) (node (lf 1459221259480481796) (lf 123157516910646) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449731119) (lf 6051162634893771505672) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 3490139) (lf 108857557303364) (lf 13624270987)) (node (lf 61026049810471) (lf 1008908577555300376) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 9298276029010826690656) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443547829) (lf 9002812823478508863496) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161207443) (lf 837759150552727568) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 9298023790048298139676) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709890977949) (lf 105013293121556) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889558125) (lf 1062926485121695756) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33537319477261) (lf 1080963977066709046) (lf 33537319477261) (lf 33537319477261)) (node (lf 1116998273120780468) (lf 1135030259721961512) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7986798631) (lf 101160975851576) (lf 7986798631) (lf 7986798631)) (node (lf 3162371) (lf 90165859549220) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 891810588660383794) (lf 11074117765)) (node (lf 30239724216359) (lf 9150548910053085855760) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047159879) (lf 138550948364346) (lf 7047159879) (lf 7047159879)) (node (lf 132507192107241) (lf 6567707497755597504520) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537279629) (lf 3309923) (lf 1044946171204403274) (lf 10537279629)) (node (lf 1581201) (lf 981897974504865816) (lf 1581201) (lf 1581201)) (node (lf 135804116066455) (lf 828737104602660872) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 1098953083654209544) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 1335320) (lf 10537312389) (lf 10537312389)) (node (lf 31339772698647) (lf 819750793317302312) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827023) (lf 105014366863396) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975724) (lf 801722101559345172) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 720662262378037388) (lf 14362632278) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 138001260109979) (lf 9150449847353957941294) (lf 138001260109979) (lf 138001260109979)) (node (lf 8121032745) (lf 111063492804676) (lf 8121032745) (lf 8121032745)) (node (lf 3408145) (lf 8707908128071660404772) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 1098979471933341752) (lf 13356032135)) (node (lf 57727112241189) (lf 98959536488472) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314800843) (lf 8855446067257749012544) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896947) (lf 738665111585325064) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706439) (lf 3178869) (lf 13892706439) (lf 13892706439)) (node (lf 100617462112403) (lf 1008892084880736284) (lf 100617462112403) (lf 100617462112403)) (node (lf 12691900407449987498008) (lf 1062954524547579912) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 136905775554745) (lf 9002920909869565952008) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31337759301653) (lf 10940022812) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925158) (lf 864791188308672552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 860285396503117862) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 1098959680724041748) (lf 2105591) (lf 2105591))) (node (node (lf 1319067) (lf 1080987066810892384) (lf 1319067) (lf 1319067)) (node (lf 68723570810909) (lf 9297978767246163886132) (lf 68723570810909) (lf 68723570810909)) (node (lf 7181262891) (lf 108858027212870) (lf 7181262891) (lf 7181262891)) (node (lf 3375389) (lf 9002839861568947552294) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1044928579018129450) (lf 1138821)) (node (lf 6510092321) (lf 810727101253877776) (lf 6510092321) (lf 6510092321)) (node (lf 11806492703664705601568) (lf 9298239976024551850036) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175177963) (lf 127556167467096) (lf 16175177963) (lf 16175177963))) (node (node (lf 1138699) (lf 3277139) (lf 134148203774012) (lf 1138699)) (node (lf 15772115115) (lf 1008905279020367896) (lf 15772115115) (lf 15772115115)) (node (lf 15034073232) (lf 136354475212896) (lf 15034073232) (lf 15034073232)) (node (lf 13724936101522781798452) (lf 7453250292487068925960) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412501) (lf 100066027552796) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057755) (lf 76972190007308) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 801717704049704972) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107389979) (lf 11678277678) (lf 6107389979) (lf 6107389979)) (node (lf 66524279119897) (lf 14362001448) (lf 66524279119897) (lf 66524279119897)) (node (lf 7315693605) (lf 1098983323848310826) (lf 7315693605) (lf 7315693605)) (node (lf 8657969217) (lf 801730898189238308) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3522863) (lf 8560118010396182773810) (lf 2483101701)) (node (lf 1351717) (lf 7084387473004291375120) (lf 1351717) (lf 1351717)) (node (lf 47834057990151) (lf 9150666024534118629430) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943791) (lf 630578718649188360) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 3342685) (lf 945866977925742660) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 963875879145439256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443482261) (lf 12818571332) (lf 16443482261) (lf 16443482261)) (node (lf 8121147495) (lf 7453313342881852227592) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 981874338628845584) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 123155772080156) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980386013) (lf 105013293285396) (lf 16980386013) (lf 16980386013)) (node (lf 68727329235005) (lf 1062926485121859596) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569869) (lf 12483584058) (lf 51131384569869) (lf 51131384569869)) (node (lf 1531963) (lf 7084360467899201519662) (lf 1531963) (lf 1531963)) (node (lf 15638257863) (lf 990893079467360312) (lf 15638257863) (lf 15638257863)) (node (lf 3252619) (lf 1098968476816998436) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3277117) (lf 1062947375842787378) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 783712100156669976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973254153) (lf 9298239979323086733370) (lf 5973254153) (lf 5973254153)) (node (lf 16175177961) (lf 7305577260705321746440) (lf 16175177961) (lf 16175177961))) (node (node (lf 1140973579) (lf 3244397) (lf 1099005860212703320) (lf 1140973579)) (node (lf 1466419) (lf 1080987063388209176) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 105012487815176) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 74772696825864) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 117660831105048) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 927837185984806952) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 106390194929471084095537184) (lf 909832139095752740) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153060609204256988) (lf 9002812830075578630164) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 990878240020267148) (lf 16644333688) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1126004372998078618) (lf 123156980039726) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117024664621465828) (lf 12818513988) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522833) (lf 765703200144965670) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541129293831) (lf 3227975) (lf 8560199078488010473528) (lf 22541129293831)) (node (lf 31338833158153) (lf 113254932480024) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053955576127045770) (lf 9298239982621621616704) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577896691) (lf 9002749773083725561864) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035172900632860393480) (lf 3342709) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 102816619585683) (lf 6641611578635998052380) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626072694859) (lf 860268902083624972) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905641238713) (lf 8560280116893024223240) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 48929945329673) (lf 1080953531236483100) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515577) (lf 1080963973643681832) (lf 1515577) (lf 1515577)) (node (lf 1876131) (lf 105014501081126) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 8707854076080038838292) (lf 2056431) (lf 2056431))) (node (node (lf 1269911) (lf 1135039058432458864) (lf 1269911) (lf 1269911)) (node (lf 11658900736126696718364) (lf 8855274923874838855732) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15906726059) (lf 1062958370959122502) (lf 15906726059) (lf 15906726059)) (node (lf 3490077) (lf 1044926379994873894) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3506473) (lf 1044928579018194986) (lf 1138823)) (node (lf 12953329809) (lf 1134986279256391696) (lf 12953329809) (lf 12953329809)) (node (lf 1153027620231119008) (lf 9297996782744185028662) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16980517101) (lf 134153237332056) (lf 16980517101) (lf 16980517101))) (node (node (lf 5033271307) (lf 3424599) (lf 1044946171204288572) (lf 5033271307)) (node (lf 1941675) (lf 864791188308672536) (lf 1941675) (lf 1941675)) (node (lf 1728595) (lf 138555109113976) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 9002776794681489833992) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (node (lf 31339638464533) (lf 8264979100320919928860) (lf 31339638464533) (lf 31339638464533)) (node (lf 1567320846489067610) (lf 1062926485121916940) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846250171) (lf 76970377838604) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 12080930868) (lf 14698127515) (lf 14698127515)) (node (lf 66524279021593) (lf 16643981352) (lf 66524279021593) (lf 66524279021593)) (node (lf 15906709733) (lf 105015306551346) (lf 15906709733) (lf 15906709733)) (node (lf 17249050849) (lf 828752495416639524) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 1044932977064640562) (lf 4630618117)) (node (lf 10773348927599102173218) (lf 9298023783451228373008) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 127007486173319) (lf 8265006138411358617658) (lf 127007486173319) (lf 127007486173319)) (node (lf 8855513644349823500462) (lf 7748263089678137262088) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887580933094851559428) (lf 3440993) (lf 134148203937860) (lf 9887580933094851559428)) (node (lf 16040452263) (lf 1135012667535654936) (lf 16040452263) (lf 16040452263)) (node (lf 134155184259220) (lf 630578720997998600) (lf 134155184259220) (lf 134155184259220)) (node (lf 7986798647) (lf 8707691939896383438856) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182836931263069331474) (lf 1134996725959720976) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 134702322458773) (lf 9298086840443081441308) (lf 134702322458773) (lf 134702322458773)) (node (lf 1135030266232520860) (lf 1044916484390510612) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658288700) (lf 6789140490831622602772) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 1116994973108994106) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 67624059232299) (lf 6863008546213539004462) (lf 67624059232299) (lf 67624059232299)) (node (lf 16577781959) (lf 12818350140) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 1062939679261229092) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 101159633649720) (lf 9597689991)) (node (lf 127005875298439) (lf 864776894657298456) (lf 127005875298439) (lf 127005875298439)) (node (lf 1477237858288320520) (lf 119859653066816) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 17248952553) (lf 9002677715489687502856) (lf 17248952553) (lf 17248952553))) (node (node (lf 3154239495) (lf 3285391) (lf 3154239495) (lf 3154239495)) (node (lf 63225878454323) (lf 1135039055815114776) (lf 63225878454323) (lf 63225878454323)) (node (lf 53332287348761) (lf 909801897895477256) (lf 53332287348761) (lf 53332287348761)) (node (lf 66527500640313) (lf 1098953083654275080) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838675991) (lf 136350381572120) (lf 5838675991) (lf 5838675991)) (node (lf 101717107957927) (lf 819754091852234792) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304993) (lf 90166329540644) (lf 15101304993) (lf 15101304993)) (node (lf 1007735) (lf 9002839851673342902292) (lf 1007735) (lf 1007735))) (node (node (lf 778273) (lf 1008923975214694486) (lf 778273) (lf 778273)) (node (lf 35738222026781) (lf 9150666020136072118318) (lf 35738222026781) (lf 35738222026781)) (node (lf 136355549880550) (lf 127550328922180) (lf 136355549880550) (lf 136355549880550)) (node (lf 3293461) (lf 7453286337776762372134) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541129293829) (lf 3195211) (lf 1062950674377670712) (lf 22541129293829)) (node (lf 10920724715757726105608) (lf 138546786926616) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12322920488879339945998) (lf 123159127523406) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 747672308961034248) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971768328) (lf 3449251) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8929061900174174208146) (lf 7895990175650529263644) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003542139091) (lf 747674510333100044) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284664) (lf 9003074032256896827400) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84628054144109948558278664) (lf 98960543219752) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 66524279136309) (lf 12482723880) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892515) (lf 990883183862710310) (lf 1892515) (lf 1892515)) (node (lf 1958111) (lf 6567788577942053109796) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 864770297587499024) (lf 1237135) (lf 1237135)) (node (lf 516151) (lf 8855301945472603127860) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 990902975072010314) (lf 16846250155) (lf 16846250155)) (node (lf 3473695) (lf 1062940778772856870) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204363) (lf 3260715) (lf 909820589123387434) (lf 1204363)) (node (lf 303139) (lf 6715425569931664982032) (lf 303139) (lf 303139)) (node (lf 680003) (lf 9150449851752004452406) (lf 680003) (lf 680003)) (node (lf 7584211051) (lf 1062977062656868447) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033517067) (lf 3342681) (lf 1044956066809086012) (lf 5033517067)) (node (lf 1941645) (lf 1116992771199516696) (lf 1941645) (lf 1941645)) (node (lf 12470512451469747699730) (lf 9298276023513268551766) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104933028021) (lf 7305712368694143107080) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10403094675) (lf 734172510832263184) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299813) (lf 105563585773596) (lf 64325524299813) (lf 64325524299813)) (node (lf 1567320846287716380) (lf 860278798225293332) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727732084845) (lf 1062926485121630220) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8043618171440365453450) (lf 837769597188259894) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136902151184567) (lf 1008926169741606952) (lf 136902151184567) (lf 136902151184567)) (node (lf 16443547813) (lf 105015709040696) (lf 16443547813) (lf 16443547813)) (node (lf 17249018049) (lf 8560118002699601379364) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9463472261) (lf 3473719) (lf 97862441009202) (lf 9463472261)) (node (lf 12148056197) (lf 123154966773776) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575395639430) (lf 117660227125306) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1657386792662171752) (lf 8707493781512778776584) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1206980094371930116) (lf 3539297) (lf 1044943972181147718) (lf 1206980094371930116)) (node (lf 1433745) (lf 15033171992) (lf 1433745) (lf 1433745)) (node (lf 65426781003847) (lf 738665112055087112) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130775) (lf 74772696760328) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626131) (lf 100066497314840) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 9150666010240467468316) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778319) (lf 860288694903832612) (lf 778319) (lf 778319)) (node (lf 141304224719085) (lf 9002749779680795328532) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521223348365) (lf 963875884313002048) (lf 88521223348365) (lf 88521223348365)) (node (lf 94905178124558541550665754) (lf 7084387489496965791790) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908841) (lf 120952655151164) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 1044925280483475492) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 1098979471933276216) (lf 11208351879)) (node (lf 1035927981061849222) (lf 1080949679992307736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175256455500754599946) (lf 138551351017536) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1990771) (lf 6789140484234552836104) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 3482023) (lf 13892722831) (lf 13892722831)) (node (lf 92487031319406406334308386) (lf 864776894657396764) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8120967257) (lf 74773166751752) (lf 8120967257) (lf 8120967257)) (node (lf 113643491687329514818043960) (lf 9002902895471056437256) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429642899) (lf 819744752848519196) (lf 14429642899) (lf 14429642899)) (node (lf 135802102669479) (lf 1008905279020367912) (lf 135802102669479) (lf 135802102669479)) (node (lf 827459) (lf 1044925280483532836) (lf 827459) (lf 827459)) (node (lf 909407) (lf 1098959680723976212) (lf 909407) (lf 909407))) (node (node (lf 188431) (lf 1008926169741606947) (lf 188431) (lf 188431)) (node (lf 68723570860061) (lf 7084369478396991160372) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742795) (lf 134148203995204) (lf 7315742795) (lf 7315742795)) (node (lf 3424537) (lf 828753595465138214) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2751602697) (lf 3342667) (lf 8707908139066776682552) (lf 2751602697)) (node (lf 32438747488267) (lf 1116988373152940056) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893197967) (lf 123159664394326) (lf 13893197967) (lf 13893197967)) (node (lf 2007157) (lf 8560036922513145774088) (lf 2007157) (lf 2007157))) (node (node (lf 9731940489) (lf 3187075) (lf 9731940489) (lf 9731940489)) (node (lf 31339638579237) (lf 98966515908636) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139035) (lf 105012756185100) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056315) (lf 6125057699778824273932) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107194376) (lf 327715) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339772715033) (lf 12885426216) (lf 31339772715033) (lf 31339772715033)) (node (lf 8929278100447367282850) (lf 828755796300333098) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067577) (lf 8117315080136474017828) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830097) (lf 1134986279256260624) (lf 2214830097) (lf 2214830097)) (node (lf 1564855) (lf 117659824472116) (lf 1564855) (lf 1564855)) (node (lf 68727060930667) (lf 115461539430482) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195173) (lf 8707908129171172032550) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155659) (lf 3162407) (lf 828755795830571050) (lf 155659)) (node (lf 6509830169) (lf 9150287701274697891856) (lf 6509830169) (lf 6509830169)) (node (lf 11806208975238779568160) (lf 138550545711156) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1639378441399517284) (lf 1098993770618060882) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 79174032212100) (lf 3162451) (lf 5906137148) (lf 79174032212100)) (node (lf 12550791339) (lf 12080021528) (lf 12550791339) (lf 12550791339)) (node (lf 16175079631) (lf 131956025983066) (lf 16175079631) (lf 16175079631)) (node (lf 112434676557187077582389300) (lf 765686707470549000) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1187977) (lf 3473789) (lf 1187977) (lf 1187977)) (node (lf 64325524299827) (lf 9297969746852769595420) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029609626) (lf 909804096918732812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 8560036924712169029644) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 123156241842216) (lf 3959644179) (lf 3959644179)) (node (lf 66524816023605) (lf 1116998268757737512) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047258149) (lf 105014769680426) (lf 7047258149) (lf 7047258149)) (node (lf 8658034785) (lf 8560054952304818077732) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7158066364012550996100) (lf 3440943) (lf 828760191998033970) (lf 7158066364012550996100)) (node (lf 1368227) (lf 9297969740255699828752) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 131953610063926) (lf 1630279) (lf 1630279)) (node (lf 16175194347) (lf 6124949611188743929864) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 3178845) (lf 1044943972181000260) (lf 11476885643)) (node (lf 61026049810447) (lf 1116994970222805016) (lf 61026049810447) (lf 61026049810447)) (node (lf 16443482323) (lf 9298276037806919712880) (lf 16443482323) (lf 16443482323)) (node (lf 9298276040563618513076) (lf 828737102253850632) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013756563) (lf 864780748316999696) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025331) (lf 113260167282716) (lf 134702591025331) (lf 134702591025331)) (node (lf 16980353243) (lf 81370236354580) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558077) (lf 1098955282677530636) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 33537050976269) (lf 1116992774085738550) (lf 33537050976269) (lf 33537050976269)) (node (lf 136351858475188) (lf 1117024657037197352) (lf 136351858475188) (lf 136351858475188)) (node (lf 6912794663) (lf 105015709204536) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 990882084149493796) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3440955) (lf 9002902918560800620594) (lf 11074183301)) (node (lf 30239724199943) (lf 9150666003643397701648) (lf 30239724199943) (lf 30239724199943)) (node (lf 5973270537) (lf 9298122885732774887482) (lf 5973270537) (lf 5973270537)) (node (lf 16175194345) (lf 6789068426640514777096) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537246853) (lf 3342691) (lf 1044956066809086040) (lf 10537246853)) (node (lf 1974465) (lf 1008923970718318616) (lf 1974465) (lf 1974465)) (node (lf 1108007568553951430) (lf 74771019038728) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781943) (lf 891787497708224520) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147990677) (lf 548888) (lf 12147990677) (lf 12147990677)) (node (lf 65424767508519) (lf 837765192095219752) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843297) (lf 90166329376804) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975708) (lf 801722102096216084) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8117288054694580748428) (lf 14362894422) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138001260044443) (lf 9298023799943902789678) (lf 138001260044443) (lf 138001260044443)) (node (lf 108807751488355205487820840) (lf 111057050353732) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440913) (lf 9003056033251550101540) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 891813887195267128) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 100059182333976) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410416439435) (lf 9150593972437638709312) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255332403) (lf 8117306057544056471560) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892968591) (lf 3228021) (lf 13892968591) (lf 13892968591)) (node (lf 133602945179827) (lf 1080949679992406044) (lf 133602945179827) (lf 133602945179827)) (node (lf 1794139) (lf 1062924286098661384) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 1044909887320686600) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 48929945346069) (lf 10469531676) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925142) (lf 12214255656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 801731999512805414) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 8560181044298291658772) (lf 2105583) (lf 2105583))) (node (node (lf 1319063) (lf 1117015863829921888) (lf 1319063) (lf 1319063)) (node (lf 11658630518499585720348) (lf 7084387492795500675124) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16040960235) (lf 990900776048754758) (lf 16040960235) (lf 16040960235)) (node (lf 3391773) (lf 91264028999718) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 1098971775351881770) (lf 1204357)) (node (lf 10805813393) (lf 819734300642836496) (lf 10805813393) (lf 10805813393)) (node (lf 11806492703664705568800) (lf 7084387493895012302902) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16980484331) (lf 127550328922200) (lf 16980484331) (lf 16980484331))) (node (node (lf 1006739467) (lf 3293523) (lf 108857557303356) (lf 1006739467)) (node (lf 8633913991695749628042) (lf 1116991671687872536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16107815056) (lf 138553498501216) (lf 16107815056) (lf 16107815056)) (node (lf 13724936103172250566708) (lf 765686709349597192) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5570207763) (lf 3408255) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286629) (lf 9297978754052024352796) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332555816989) (lf 990868890211549196) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 8560090967907697573900) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 819754099167117364) (lf 10537361555) (lf 10537361555)) (node (lf 35737953443865) (lf 14630469672) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852564549) (lf 105015306321970) (lf 7852564549) (lf 7852564549)) (node (lf 8657838145) (lf 801730899531415588) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 9002839868166017318962) (lf 4630585349)) (node (lf 29139809902597) (lf 102264245534736) (lf 29139809902597) (lf 29139809902597)) (node (lf 98531217821735768159698950) (lf 9298239977124063477814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911055) (lf 630578719186059272) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 3318163) (lf 1062960569982206020) (lf 1155085)) (node (lf 11745452199) (lf 1008911876090232856) (lf 11745452199) (lf 11745452199)) (node (lf 16376365266) (lf 12818571352) (lf 16376365266) (lf 16376365266)) (node (lf 8121147479) (lf 828737104132898824) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004465171) (lf 1008895936393117712) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 131951865233436) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101304989) (lf 81370236518420) (lf 15101304989) (lf 15101304989)) (node (lf 68726792364093) (lf 1098955282677694476) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85835946946058649289785356) (lf 963872585778118714) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064487979) (lf 98967723868206) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257831) (lf 1044940129259290680) (lf 15638257831) (lf 15638257831)) (node (lf 3260675) (lf 891802890871013412) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 1098976173398622258) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 810733698323546136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7046995977) (lf 9298276008120105762874) (lf 7046995977) (lf 7046995977)) (node (lf 16175177961) (lf 8117233999950018412552) (lf 16175177961) (lf 16175177961))) (node (node (lf 1140973575) (lf 3260781) (lf 1099008059235991640) (lf 1140973575)) (node (lf 32439284441139) (lf 1117015860944044056) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 74773166587912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 990866690986770440) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1677910035) (lf 119857706909720) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730989123407855654) (lf 963865983540641832) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12987084341976450695200) (lf 909817291058266148) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 828743699323617300) (lf 1056887) (lf 1056887))) (node (node (lf 990879889489035404) (lf 16644595832) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1126004372998013082) (lf 131953073193006) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1117024664621465828) (lf 6376063044) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424531) (lf 8560054953404329705510) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1140924423) (lf 3424585) (lf 945857082723811384) (lf 1140924423)) (node (lf 57728185999397) (lf 123151745089560) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053962173196812426) (lf 9298276011418640646208) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846332147) (lf 6272640657369000624136) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224988445433233416) (lf 3252619) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 6863008549520194945170) (lf 6862972507520915324956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357961242) (lf 860277698176778252) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 9003001974662858768392) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 48932092846101) (lf 1116982328255512604) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558581) (lf 1116992771199516712) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925351) (lf 91265841004582) (lf 1925351) (lf 1925351)) (node (lf 2056383) (lf 8707908119275567382548) (lf 2056383) (lf 2056383))) (node (node (lf 1269903) (lf 702640708586242064) (lf 1269903) (lf 1269903)) (node (lf 1564735) (lf 9297996781644673400884) (lf 1564735) (lf 1564735)) (node (lf 16040943819) (lf 945866978798223434) (lf 16040943819) (lf 16040943819)) (node (lf 3522845) (lf 1062940778772791334) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3522857) (lf 1062942977796112426) (lf 1204359)) (node (lf 15100813457) (lf 6641611572038928285712) (lf 15100813457) (lf 15100813457)) (node (lf 565315) (lf 105565330604086) (lf 565315) (lf 565315)) (node (lf 16980484325) (lf 134148203995224) (lf 16980484325) (lf 16980484325))) (node (node (lf 2885804043) (lf 3490135) (lf 127550328864828) (lf 2885804043)) (node (lf 11476967565) (lf 12214255640) (lf 11476967565) (lf 11476967565)) (node (lf 50033618214931) (lf 8265123247394833252438) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662517) (lf 6789203534629336137736) (lf 16443662517) (lf 16443662517))) (node (node (lf 5570453523) (lf 3539327) (lf 5570453523) (lf 5570453523)) (node (lf 64325255864357) (lf 8855274910680699322396) (lf 64325255864357) (lf 64325255864357)) (node (lf 1567305453124927516) (lf 1098983321835044876) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846119099) (lf 891789696731414540) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 981883685752750132) (lf 12550627475) (lf 12550627475)) (node (lf 94300641436780481776877608) (lf 16912449576) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 16443580645) (lf 97862910935090) (lf 16443580645) (lf 16443580645)) (node (lf 17249050817) (lf 828752495953510436) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3326259) (lf 1098976173398392882) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 113259361976336) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035945575865442498) (lf 8855301948771138011194) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1974385) (lf 630578720528236552) (lf 1974385) (lf 1974385))) (node (node (lf 1206973497100812292) (lf 3473761) (lf 1062977062656868420) (lf 1206973497100812292)) (node (lf 96218744414351) (lf 13825064984) (lf 96218744414351) (lf 96218744414351)) (node (lf 16376365204) (lf 860268901815189512) (lf 16376365204) (lf 16376365204)) (node (lf 7986667575) (lf 9002839845076273135624) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836929063844724740) (lf 89620666875928) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 828761849185206420) (lf 8265105201110486532124) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 794719) (lf 860278799299035172) (lf 794719) (lf 794719)) (node (lf 114852675792889672121417788) (lf 738671706776043540) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86322065875085) (lf 12885426211) (lf 86322065875085) (lf 86322065875085)) (node (lf 32439015923739) (lf 7084369475098456277038) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577781927) (lf 6375899196) (lf 16577781927) (lf 16577781927)) (node (lf 3326211) (lf 1098968476817063972) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 101160975827000) (lf 10134560903)) (node (lf 819750800901554310) (lf 10469212184) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1477237858288304136) (lf 123158187999296) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 17248952553) (lf 6125057697579801018376) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301985295) (lf 3375473) (lf 5301985295) (lf 5301985295)) (node (lf 32439284424723) (lf 1135043453861691416) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120901719) (lf 945860934235734024) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950943320) (lf 891787498916200456) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3691175955) (lf 138549404860440) (lf 3691175955) (lf 3691175955)) (node (lf 101717107957911) (lf 837768490630152232) (lf 101717107957911) (lf 101717107957911)) (node (lf 1153045214564941984) (lf 990896932388569124) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007727) (lf 81368424349716) (lf 1007727) (lf 1007727))) (node (node (lf 221207) (lf 1080981569252753494) (lf 221207) (lf 221207)) (node (lf 68723839311931) (lf 9298239972726016966702) (lf 68723839311931) (lf 68723839311931)) (node (lf 136355549880548) (lf 129755190755396) (lf 136355549880548) (lf 136355549880548)) (node (lf 3326229) (lf 8560090982201348735014) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1140924421) (lf 3244363) (lf 1098979471933505592) (lf 1140924421)) (node (lf 10920940896786378440712) (lf 810743593928343576) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12322920488879339913230) (lf 131955220676686) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 747672309497905160) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956877) (lf 3473785) (lf 9731956877) (lf 9731956877)) (node (lf 8929061901273685835922) (lf 9150368772665060474908) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 765688908842614796) (lf 121510733439131) (lf 121510733439131)) (node (lf 1121531563521933496) (lf 6051198665889813790732) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 84628054252200188107210772) (lf 100066497314856) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737953558569) (lf 1008908577555300392) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990891) (lf 1044940128051331110) (lf 1990891) (lf 1990891)) (node (lf 1958079) (lf 6789149506826970382372) (lf 1958079) (lf 1958079))) (node (node (lf 1564815) (lf 9663873040) (lf 1564815) (lf 1564815)) (node (lf 516143) (lf 9150449850652492824628) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 1044946177043005514) (lf 15772246187) (lf 15772246187)) (node (lf 3490079) (lf 1098969576328691750) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335435) (lf 3309867) (lf 1044928579018358826) (lf 1335435)) (node (lf 319523) (lf 7084360451406527102992) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 9298023804341949300790) (lf 1630403) (lf 1630403)) (node (lf 7584211047) (lf 1099005865245966440) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476770955) (lf 3359067) (lf 1098999263142838332) (lf 11476770955)) (node (lf 129753781928076) (lf 1135007169977434136) (lf 129753781928076) (lf 129753781928076)) (node (lf 12470512453668770955282) (lf 8855446081551400173658) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114405) (lf 801715506368626696) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013707411) (lf 89619861667856) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299797) (lf 8265006121918684200988) (lf 64325524299797) (lf 64325524299797)) (node (lf 1567320846489067548) (lf 860285395295158292) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68727732084797) (lf 891789696731480076) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1286173) (lf 864791194952532022) (lf 1286173) (lf 1286173)) (node (lf 136902151184565) (lf 1135026961187029032) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892455) (lf 101161445654584) (lf 1892455) (lf 1892455)) (node (lf 17248952545) (lf 8707691955289546227748) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 1044932977064706098) (lf 10000343173)) (node (lf 15369412773) (lf 131951059927056) (lf 15369412773) (lf 15369412773)) (node (lf 5973270597) (lf 123157785346106) (lf 5973270597) (lf 5973270597)) (node (lf 1657395039200723052) (lf 9002641686692668473352) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731940491) (lf 3162467) (lf 1062958370959065158) (lf 9731940491)) (node (lf 1974447) (lf 16107044888) (lf 1974447) (lf 1974447)) (node (lf 103367511432038939215052822) (lf 747672311309844488) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 990866690986704904) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 102265520603160) (lf 10537312403) (lf 10537312403)) (node (lf 1098979476296204436) (lf 9298239962830412316700) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1843423) (lf 828752497765449764) (lf 1843423) (lf 1843423)) (node (lf 141304224653533) (lf 747678906030800916) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506840682645) (lf 1008911880586788928) (lf 121506840682645) (lf 121506840682645)) (node (lf 94905178124558541550600218) (lf 102266258800686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8121098345) (lf 127556167467068) (lf 8121098345) (lf 8121098345)) (node (lf 3293453) (lf 1098968476817227812) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 891813885987291192) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 1116978477548142616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328513094792527882) (lf 8265105220901695832128) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255348851) (lf 738665109706276872) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745222795) (lf 3506545) (lf 11745222795) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 10469310492) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510288921) (lf 990866691188293640) (lf 6510288921) (lf 6510288921)) (node (lf 113643749955258445145505848) (lf 909801897425715208) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159239) (lf 837759151358033948) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 1080962874132037672) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 1062954526426628132) (lf 942183) (lf 942183)) (node (lf 909375) (lf 891794094777991188) (lf 909375) (lf 909375))) (node (node (lf 778263) (lf 1008926174237950042) (lf 778263) (lf 778263)) (node (lf 35738221977629) (lf 100067638165556) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315742763) (lf 909835982755938374) (lf 7315742763) (lf 7315742763)) (node (lf 3473689) (lf 828753596807315494) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2751668233) (lf 3359055) (lf 9003056044246666379320) (lf 2751668233)) (node (lf 58827831894059) (lf 1135002771930857496) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714439) (lf 131955757547606) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867123) (lf 8707610875103090622472) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (node (lf 31339638579221) (lf 7896017197248293535772) (lf 31339638579221) (lf 31339638579221)) (node (lf 120410684874907) (lf 76972189777932) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 738667309266403340) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 1335336) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 927847081589604392) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876069) (lf 93464864194602) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 8560036937906308562980) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346525) (lf 6641530507245635469328) (lf 4362346525) (lf 4362346525)) (node (lf 1564847) (lf 119858847760436) (lf 1564847) (lf 1564847)) (node (lf 68727060930661) (lf 115455096979538) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227941) (lf 9003056034351061729318) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p29142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee645787b8a203089c2d782589047440441150e181a20ab21e7c3fb079d42f61fd870d079d18c60c981ca8c5b18c4316857ca14b0884049828497ef2fdc858844921492fde227844321792f8e46487ba951f43845478bf717ba0e4c5f14bf786f20e045fb4a8fa1c22a3c540837b15094666023814aa32f1dac3b186f8a32b1dfc39a487b8836179443d9190a32700d421251918442027414244258b1610923d3c58b0bbe105c1108093006a1e9a432c8af10c9446e08780370642449488d81368fab22bc3ea518f8cae19243bc518d872a1a2a3ebc84f0fad43962b785710e3123062dc90e4903716542d7916a90170fe43d0821908291f263cb87488dfb082c3c585370c460fdc06883ad116222dc48688dd0fe2208c48587c911b6462c15680f101e618fc320827b0b42013404980290bbe1604142881f103622bc47787b31182202c0048563049a055c35981e30ec205fc37e83cea317188c1fb80d1055546263c1840aa30f14dc3c5854e8e9b0314060874d00ba009a8bcc225066a45e28c2c589005a450287ec58921f9460e41787d0a30345ac3c88778a2ff1b9c3778778a2fb05b409b482f91fa20ba8bdc225065e45e602382409f6b3ed42c8858d21753ed67da85891f6d45de2be86910c3145d609584a486a30fd41a8515587e245528b9c35521c9455e1f8878b22ae457c8b8c85122df2434411516d91661f9e48287e6a2a71ac48a9516b8e121c1c2be425b844e096a872c22721c945a61fc8414a2cf165c34d85cea2cb165c37685cea2c71c2c2958748a2c3188c320515f8c460914156515d814211ba8adc537041a45542a7915990b222e645d88b8a2af0fd41bb9155841a103a8a9c3f5048a188c15681dd06a54546382818d0779189e1fd87150c4e1de28a7c53f0a5e155a8a6c54107f61c5c3bc514b8d361d1a0e7c67b02560bca0e6c1cd03ca073a89ec563227a181a89bc30d021a04e23dac38f06fa305a11bc587047104162bf810520e616642cb8f9920c241dc01d823710061ed4432810520e6418420b85991f3200ec89b514981fa0322082c1051d5e451e22790608df71c343bc46f78df61d9437b5145919a1ffa8a1c7290c0d08de8a09056820b08dc082513d919623f445f4105820a418211ac21d046940ae10e8033047536ae2ee8602820b44f47cc803b082e087408290771b5600fc7a9912910ca1ed440191249b5744f47cc803b1b56041483b857f0ada15ac013913510ca1ed4401803b043a08ec892830b20563d4a8a0c21d227f0c7411d513d9b5644e6020913aa057047c8155135882e1092899c5df0c053f7e43088cd91de23326d5c05b20ce21ce220906090330c743d8c72b0d1904163d882370b3a3e64830803b043a15fc2b685651b4e36ac11d902704ca09c47ef8eaf00b2096c15981051ea60c6c82b41058ada15ac01f8027220e04140414237846e41823d8c8030f6a21942ce8f9920c200ec89c47ad8f6223a434647a7850a20643d3885f084910ae364816306cd08de215906b226a21943da880310c21eb43de80a11e2244cc2bf808d046e02da215d133082e15fc2b2808d0042005489c885f10c221943d387ad0f6a21cc45f88cd100644f483985990b2a165c7cc907520ee08742ee86070476117c34084730ac610ec2159066a27b0054006844f1d5e44ee0838086a26700d401791331e2144e620b91378afe109289ac4170afe02847888035084944ce8968eaea26321cc47e885e846f028478880350156401c11085650042005489882371f321664839844120ce11e421d513181d20054006807d010e3aba897c87311fa1fea896c015001a44ae07e8084a253163c01c8424a24f043c09c51258b220c8411d51238d92058c26551218402078c2a687f1121a22c288fc41d0cc2043c24f511d8272446e40087d391aa1f4a88cc87311fa1eea88bc6e30dd21de288ac1550d5e05ec889c6df22231f8445d88f881170fd40a986b106a61b7c41c890d11e10226045800b0111442e210910a8c1316bc1ad806104b9181630485590c09443e883814aa21b1774303510b8bee02ac23651098e2a0f2a883c11d023607e286bc5450c6612123a6c1b7037a03040fc811b21ad1d2e3a587630e99435e11380c9004e06dc0de90d6a20b018c01350df84560cb486f51038ec219044859101921a235a87fc8fd10e521a63d38868919323f440c488d8f6222323d4c7a9119143f6395860690671ec4419486b8f5221aa43dc45f10f6207a87dc02f005a3bfe0148efe91ff1dfc320480991fe202287cc6590ba143de14c8f1490f71ed443d480791fa201a87ac83121e723bc40d50f1916e43be46e87c8a1db05740b08026a1d7057c0ad8026a1d31c2c0ca8504a1cf034407950e580ca0972206c3f10819438e192811f05e5438687090e3071a0dd454a50e3a1c230741b98ab2a1c30e1c1b783851539437e08f867105e543760f381ed0395436e5608c8d09aa320286cc191032a11ba817c1e903de072a7cdd07b063a3e6a76bc441089e112c76b5027843a08da7c4cf89204e40bc7d682fd206d3e267c4831305f60c3c7c9502f86020c5c7c55027a04e3e268178307063a3e22817cfa1060640ba813cf95204e0c2c82e50d780c207e277bd0d721b200a40168ef6a1b3435c72080331c45435e0158031006e389286ac20d0815) (ReplayFast.packedGroup 6 0x15f205fc0c3017e009a90fc0d308ee1124320521d81a2486290dc0430191486620691fd01e1485e8f8863ea42b063438283bea427144c8dc5211831a13c239bc7370a9d483e2d7825aa41b1e0c2064507832a141a905c07d01e548262dc843ca40f061428892058dfe13c2901d02b228a181a321c19b0e2e141a31ec6430ea218f2900c1ff23ff1e3420651fd8f9621628fdc78f081947e60208240a3ef1f4409b51b98f1e46e28fad0ef01e547ce46d8640a3e3216c47051ef842e155a8f6c7e70fb547ae10b890aa3d347742a851e78426155a8f2c7e110b1478e2148454a3c3170c3108640a3bf153c8eec8b911bd476e89280f2a3b3041c04451d78b8645828eac6250559474e43f8476902f205c47051d181e6449432047eb81ea43bc3f551cf911a218a8e6c6ff09dd472e09c800701751cde39b88e9116547268c891c3a1e203ca8c4d189081546e6206918990b222e42a7517d808e45de2cc8240a2b71edc458515380aa015c0fc514b8f661fd28a1c5950b9d45060f188c4a26f03c431f91258f9a2382890c0150105446e33e84b6a22b034c07950e1825619ec17a46fd87f61bf23a6c0430e9943562cd9176983b14dc890491786fe454a48ac4db2229244e015917c81170e0404548198b222062488c5892285243e1f8915a921b0fec8e1490b8a7e46e243dc09d10f524161fb90e0920738e460e481b844e206a47ec3f1231123d610e911a884b105c21248ef806e449246ec591228108de10e8236917700e489b48af8f22452a16dc22305b508ce10e8232881f0fc420742ab87ee0aaa142c22105090a0e110828288c7106c23148a58412439a2a7c5370a9d0d4e1fa8352849b087c126424f843e093a156c3f70559117e20d845e869f0fd41a7434d87ea0d321ddc3f307750aa61fb82a88473087411c428184420a0211dc21d04750b8611182e085bb088c16e485d87e24352205c3f1081510261f88408880f0fc4203449d883a1272217c419085d126620e84988937107424d44f18a7213c223ac53d08e91fc642e87f090b7217442d483f90ba20fa416c85d1059205e42e88168fc721743f147cd90ba1f320f1c8bb03c51fb645d87ec910722ec441484f917622923e5c8bb0f951f8645d87e08013213c0044805909e20123e0c84f0f8120de42788368f6722bc3d9489b915e226a3dfc8af0f7d223e457888e91b7237446d482991ba20a2409c8dd1025046647a8118912b23d444a486f91ea21ba474c9051205228648288a0908b241442248bf921a22fa3dbc90d0f6d227e486889e91272434449487f921a21fa421c90d108520e6486883891ab235447448ab91aa22aa44cc8d51131213646a884c9083235442048a991de22a243bc8ef10ed1ef647787bc8ff323f43fc47a591fa1e92443c8fd110d1d86489876091c7245c3b048c7921e1d82462c9150ec1230e4888760917f242c3b0466b91c619aa2b1c8c30ac51fe645f85628fef231c2b147f5918a158a0f1c7f703c51fce3fa81e28fe31fe40f147cf8fe6078a3dbc7f103c504663e7811880131edc00447b38f6600223d7c7af00111eae3d580088f4b1e94004513f843a162489f43bd87e60ef21dfc3f3077d13be29c84ee897f14ec25f44778a7a11da22ec41b08b9118620d846088b7106c22d449f883a127a2a6c5370a99152629b85488a9714dc2a551bb841a46ea8d6c3fb235910561fc8414a33b0fec8ce51738b7245ca8c8c20b230d45563c79154a2eb17948c8515d8cf645d2210c42122b944a620b9128a0571634815514f8426453a8a8c3f322a144261fd9108a1d314ac87442b987fe0ae2120c225048112162a284848a0315042804471884211c2235c42108d511a62108468a1c708ac871436587fa0d921b4c3fd06d10dae1fe836a87a30fec1e843cb87f60f2a1e4c3fb07910976113825c84b3089c12c425f844e097a177c22b05dd0bce11582f2894b108c2524257844e095a21ec41f0879133e2a184ce899b150c26644cb8a86132a1b1c3fd06c50d9e1fe836685ef08ac17b42f184560bc217ac22b05e90a3e114828e8877107c21d4437883e10da21cc41f087111b6210846c88df108423744c78a86131a264c5430991155e29f85568a13150428445058a821412281c5410a05141e2a08506a1b3108486c51798b3a45e2891c5432245073e11581ce88570ff42154609844e18228e3c10d05be460c09c51c5916a1f7647a87dc902323d440848979176225a41dc8f51075470e14383c8a383064c0e251bf90ca23aa407d16f101d18463ea88ea8b6f16dc2d786f281c7182c308857c81bf038c06f8026a37b15cc00d825aa37714dc3c7854ca37314b42ab51b7871e0ddc52851b583fe0f548d9c183036546c62ca85d28fdf080445e81b310ba1fba8d6c70d0795154629b85509c9f22d4479c8f511e538e671c8e4f14d20dec5334e4f87260e045b24e39872a0dfc1c88a949c4746b471c81ab035a388a71cce4f034e38e28d7c5af0b9d46b67248e2d03523afa8d2c03f0105307660e91a4a357064406081c4a3531e4c30a8744879b0fec1e651a7808201640414821909e208260ecc1d071e0de45b74c1d970e0df460e51a5953a29cc1bb8ab2a347004c00d8082a34306641e7519f8b6e16cc3bc42df84460b7a8cec70d0799466e62d8b3107aa310a20ac7970829)) (q (ReplayFast.packedGroup 6 0x184448952cb8b060c3433192caa63b0ff41ff825f8b72019412f4da79b4e4c7470a86d11c194c7636a86d31c3d369e6d38daf0d9e36ca6b6c3fd07fe4402210c5eb08410bf617e8d6c9a6f021419ac01501910bf619a8d370076164c17e82f9261344d49848866a63711e4885531989e6108298bc05b08794c4e37683a8a5971b3c345468790022354343529587ba30ca8c6c3fb07fa35ee095867b05ed35e62f586189ad708cc6b4cd71016d35960008003050a43d41704d63a0561ffc466858d0c0534761ff83f9260933ce35892cb0f0a4a5219ac29906692c3e331810d161e0b7c41a882f0faa23948c68136961f0df41bf81370c221a2a19ac3351a3a33cc17e876f07f61da40f581f105360a446bc8d6b038a358c0d39313161e35a419883231af61d146b2872b075e2c6a989cd6b1af20bf43b783fb0ed20fe458883af1aca0cac6bd87450e562c92587cd6b05fa1dbc1fd8769161e0ddc56d83af07ae35949898aea961f35ac17e876f07f61da41fe8b09075e0f5c6b28b0f26270cac3a2433585fa1dbc1fd876907fa0fe419a832f065235ec6b48d651ad60a6c1488d790e8a358c39583af182a2dec1bb8c3aa61f19c417852fd87aa2fba97dc09301754be61d792f78bbe42926b8c7bd0ffd2bee57d8af907ae2c1a545c5ad087923d60b7813686032a2c2868a9085fb0fec1fe83f925f20c0469b82fd1aca0bc40e7929925ee19c46b88d1d17ba2d546bd88f5071e4bea6bbc8d510010bf61808d3707fa0fe417e92f907fa2f7a180d2f907f60ff498a8d6506024bf45ed82911ad60ebc6b14301a62a35946b6931325f20ff41fc8d7b0602347498780391aee2f7433182df106a20bc3ea88e5026e1a2c1c992faa62b0fec1fe82f105de15a400782409aef4bdc1868d64860335ec1fd83fd07f24a640238d771aca090418085991ad24bfe97f83a2a6274c4c6b6858b053635e2989cd370b2635b297cc3fd07f20e8497c53118cc61a2a987c3fb07fa042c08682ef1ac94c362c8866326171a2c476c8ed2613201411d530787fe0fe408393058cb20b2a97cd2f907f235a4981d30306ee0df4542530394ca0de45ac530187fa0fe41d04d779af60ff41fc8047048216646bb92ff180a0e8c3688d68a5ff1da43b986f0a5f31da41fe877307f24bdc6b292ff1a6e4bf46bd830d060234746b4917b25f20e8a97fd2f71aca0ff41fc82fd85fa4bea97ed2f71aca0ff41fc91791a3a0bfc97dc3a11ad14bde1fd83fd25ed4be62cc86f0a5ef0bc417792990ad219c40078d1d048235ec1908d36a5eb0ff41ff805904ad4bce3c6921984124862928c67924a14bc601b82328daf1abc26b86d6a5df17b430c447581ae11d2882c1f9024a4412976c20702ee1f7445a8550a5d7066c38b8504a5d31e44973c69b0de94b963cd86f4a5c7036406d8026a5c314bc96fc79b23cd4b768fe840ea5b7060c96cc70107794b5e363836aa5ab1e04286854ea5a71e3c968526f841649ba968c20b0aa14b3e166867d06794b3645a88b711e6236c36f875b0c71327627084d519394b2e1c081530d620d4a840d08120fa1b4c86950818d9e1b5484052c98b7e2e82930c8f103060f743809260975716fc5d552c782c6133a917c207245d4b16103817aa5871abc36d52c189c2436a092c129024a07e222ac5c308a94afe25084c6a57b2b0c2898a56a577121424552b9828e071295bc787040e138491752b5840a0f843c1838508154ace1fd819303f14ac60c983cea55f01ec93352ad85f24a647c451fb841a47ea930c843077d484638292108baf22fc93045d58baa15942eb52aba1e203c2954c287079d44de3c5820b226d4a9e3f980f082cf082c29b80f30f8643bc3db88b702ce15423f5c4a1099506be0fe87eb035d456e29b84d502aa456c2a852a58f9e1f740b952a38b361a9a126c04d04994a8603d817aa53f04c40fd81b2a4830804920528da51a06ca94ecc8d0a262cc294dc2cf22a14a6608f82eea52f058c2665295907e238a39bc7810e6d4a4e0c981c8a5230774079528f802e052a945d28b02f54a363f68848a5171f743e7481f8faa207a944c4a122454a1e0c383bca50b02dc941c7c110cd4a06142804d0c271ecc40f412f825e184a146c715051a0f3a93fc03f22a6009a93ec7dd10aa103a93dc5b5087949e63ca91eaa4ef09c446d863ca4eb080c03c80f2a4e710340da92718fda2162937c0d301e144de31080d3226d49b60238240a4d716642e950bd850e42f291ec183247949a60c78191004d48f61ee923ca4cf054c0bd52658cb6453a931c195039521c63e688708fe743bc3f9526191ae18fa92fc7a10aad49762e1807d23a1496e91680f2a4b315448e2817ca4af1d943b5874891a71f0446952558c2a458a929c6c10ef111d63128474a4a319d43bc524f90b222e42a8524d806a02ea925c05b0109492610c890b8f2a242a923c0d10c4644da906c3e3241949164378454a487034407852418a261e042a7523f916e236c87788b122de03443119161120a09ac079521387c6484a91ec701077d48ee4748852a473213c277523780f603ca91ac20d237148ce8f4863ea463082c03d84df245f15448e2817aa45b1f743e3522b900a219a914d0f10aa1489e8b787c2a44b43ac1b4522381ae11da909c1ff2425488638b85088c2706040d940c38c26) (ReplayFast.packedGroup 6 0xfec1fe867106560bc22aec29b0532344a278c323262912e61fd83fd06524a6204cc0810132163c6a282378532340204cc081231a0fec1fe8099097219c417b82f106560cb40858d51046e346225ccd61096b0a6468b4237807216142c5855b0aba0bf410f83fb07fa19c46fd82f705e2005c17c832b1ab633bc6af8d3d0bda34e411b87d1110e127424f84b909ce10846a6809d0f4a014c5458d48846f04dc0b4c16f1aa502661668d451bd20cac6ed4081859a0bf404085930b2237a46ed82f9064e0cb46ce8d2504c200dc66b92f110061f5409b816f1b9902068c682fd07f60ff411b85c709e200ec04081691a1233b408780991a2e19c46fd82f719f21ee4007801704c208e440187d5026e05ac0428cb2813313c42e38237010205a4676918d1a12043c655803b07f60ff41fc83210cc232c411c8099100620043ea88d5026e04e4345868d03f612d2658c321231a342465582fd043e381a0b4c03b231a0bf410f81691a3a32c47018db3064244ac703c2611c0d44ae190810f196200ec11c809910061f5409b813902d6067c6998ce09b674634701810f00760bf41fd83fd1c3e19c46fd82f71b5e1ee4007801704c208e440187d5026e05ac0428ce09a6f15c42b485d29a6700f469b4ca9801e007406447b987f60ff417c831505e219c46d9465fa26a3f7c30141699a3a34ca040c5c70102040c676408185fa32a413080e909e200ec2e383150472200c40087d50f722354040912b02d2335c17e803b01d2098418a823910061ee404087d50cbe04da66bc10b2671197e07d816f19b505a68c683fb07fa0fe407d8cd7021e198489381370d161a340b484b587020e4c25a83dd181d12d633e918d059a0fec1fe83f907020e4c6078183096a142c0da87e510860ef496d865f0d1944ae17e803b04c20c5411c88030faa4634684810f1c7304dc0b78d0a995313c401d85c7046e46346548103195634246768cf9013237ec68b4cb78a76127204cc321013208e2654c2fd04c632a467680fb196d32a617e803b231a087c6548cab1a1233e46fd8d170642381e04c88ee9bf70fec1fe8e0699530bf41318dfb064232a26fdc0fb1bf5381e338832705e137ee1fe83f9198633a467086ed064e0e8a654c2fd04c600ec8c6823b01f632a404c8cd689e3171c11b918d059a0bf46568d011b92349401b8e071bf6452489580990472098c71c40998cc2043c20e82fd043e0fbc3fd88031002221c3ea88d5093a127c89381370d161a3426d86af02aa1bfc288818503f61df436f891511f2013442781e30f4a0264278512b81d200dc680912b05f9452607482cd1c0e00dc17e8de91bb60c9c6ce912b84c208e440187b9010238e607d8ccc810301340b580809c0f0be41908de89bf70a746eb8db5006e46346e483fb07fa08ec40188010faa23543d88ddb0ce20bdc007801d224e067c06447b18cc21ec22e3c23705fa0fec1fe90df265e4a6432e82f9064a171c6808d9d04c208d440088d51b6a376c14e88191bad23b62ef86008b8f0ff41fd929905f200ec47685c69b0b0fec1ff932a8b8f0ff41fd929905f24cbc2b4865d0ae2437c2e3868b21f2387a2e3c3fd07f64a64192932f0ad215c436685d3266636ba11bc2fd07f60ff413285c70076361494c82f9046e200c6c6c865226936162e38d85089634b26c2c5c700760bf41328e07046e200c432912907f60ff46c28d170ce2113c17b8cb3001e005c89d4d8580760bf4132823710061f546fd8293231a0fec1fe8d851b1a043c3388139089e0bdc0cf8cc1001e00748a44dfb80760bf4132823710061f546fd9337021604e40cf8e389bf7200c3ea82fd0b420fec1fe810f0272067c6fd82f71c73003c00e8e21820603226fdc65d0ce237ea703c5c700760bf42d08265231a0fec1fe83ff05f20c8417782f10216007432e85770ce20a3c68b8d8d1c0e409c6fdc41705fa087c3fd88870ff2127c2ef85e509ce38842108dfa8b8f0b341fd83fd0b8e0be494c8de9064234922e3d18d1b92107468082fd0b42099410f83fb07fa0ffc2e382ef25320bc4085801d1a4a19742bb8037051e08dc6c087fb110e1fe424f85df0bca139c6eb84211b89171e17e82650b8e08d23d4c03d2255171e68085c7053a375a2f6c3fb07fe17b499545c785fa09942d087fd0f52200446a8d011c72171c31b8103264d38e61fe83f9267e376c1938e391b394cfe8c68dc90cc220646da533d8bbe24428a2d1450c054c9e1ff83f9059537de2cf82589b13177c2ee8d89264e37da8abc0d722ad37061d78d8085fb0bf46b68dc0a67715dc1475339821e4cde1fd83fd231a0bdc3388e06a66b024c04a8d81264e3712999c3fd07f238e26e9cdd30b0e16146a24dd39ba6164c6ad47cf90761f3a998c56f0c3137066e082fca65f0fec1fe811f05ed4c0e9818b54874b1b3454783a51b394cb62bb86a6a63b0c0c6da530f85f6350297fc3fd07f24bfa97ac3fb07fa0ffc12b801705ee15c412c4de987f60ff46ed930f1b21370698e8dc11ba637a497a844319c14cae04f828ea653024c05b4dc19b824ca497a8ccca6534c7422092f519a1370698e8449089e3702993c3fb07fe4b062fb80ab051d225e44b88c4a1b7436c63e92c115714c963ea8138a647179422f532185f20e8286dc4b921b6134c26d8abca63f15bc23652cba596))) (q (q (ReplayFast.packedGroup 6 0x18c21c536b83da079c0e353698bce16542be53678b6210ea9b2c05f03f14d8e1cd82589ee33dc482983211e953dc618583091ee14d8617e826504c236ba9afd17922f6166497f535da4a20bd22a2c54501ba07e29adc20502ed4d66113841f0b7245aa4a6c94b129a15f24f7c1ff041208144f752c389a64b0a9abc9d909aa279a9aace651d3e0c0c75e4b0387a60f5458153538bee02ac295846ea43f1884069885910ae1f2c44188db243e03ca315c62b0af94aae06892ab2321243e3c7890ea4bf086492f5351815213ec237534f8f221bc29a6c21122d14d2e35086f6a69308040d9534786f60de456752c38f0e4b0a893c0370642449a9a2c66305bd1a9e33886a6a6870c5411c53418b3a0cc41204ced806e33b247ac10f11e9016602c87a898270d54179801718254cfe01b8136a673134c2708a88a66f047c19482f50ad20902342c7290d094cce20b933d1fbe464a995c6610d154c9617c8240a62b00740a5530f8a7e151498782c909194c3e29f854509154c2608f814aa413482489a52f1905e0b72963c20d0f1e103c24bd159237510b624b842d0f4948a691480f2a52b047c17a5283a3ba18fa939c671023e0cb417a523b835a02ea904c8670f8202ea8f9d2fb25061092461c8f31185449e3308e07224d460e10387870a9a457672786dea2930e5448a4c1d8f0e30723d6c7ad10c52fbe5f7886688e302ac2fb8470a27719c417a512b8d360eaa88ec6a30e8d38e609b8e078c221a32701c50d158536ce6c6854e9b4735942074d8f8f1646446c6d1dd0c8102de05b87ab8f7a1eaa6c2c78d081135968f988569ac348ec39a4d5f807e44ea6abc11f23313546211915c9a9b0b141d54d498f2a14c48f34d418d5e05543c48393081e21543ee889511e605ec25f84490dbd34ee38b819b079d34e61f183dd1541197e2ee858b0cbd348e03292089a431e6437c46fb8f261bea68fc10d0cc60c3409b8d1da3060b82447c7d5111e04dc26d849c9a3316bc6094d17855e096a689c2e121ea4bda684cd0906160c347204d099c8a0c8472d4cfd8b5a10ea67cc31f034e449a677c57104b933b618d81a7223a08ea658c5f708dd30562b08462822b025405b4091883a045404887a488bf02542ee845e8f630c7c3d881a711d61f548934c1386aa0972608c70d0e8909362d0824c97df1f5c09b4bdb8d924b1a584c5670aca11e421d8a8b802a11b24f9c033005a38ba425c28b03320f222f6c11706060b842f6823a901320242ad82350ff62324417884a90130b746b28833100208ca3fec8090ff9212e16e82db0ac2001c14247b9812e02043dc884b08420c0c1848d229097164c01d8d1f1b1e0c6c98448318b2600ec11d47b9812e02046808d9105fa34943dc83431b3a0ff41fc83a107521a8419e47b9821a0c2401b829d1bae0a4c2c68db51b0208ec1d787fb105e0b6a2f6c82f0ff515760ff9272893f001c17044218b2600ec984409990b623ea04bc0811a8a33bc04c8097260234f204bcd411a7a34ec17c80971a320ccc6b0858f0cc6108469c85ed1b0a357c2ec855c884334f41998d610cc6163c17c8d410842000c08b8d51093e1a346c688ea893f1cb42548d5688430ebc33182e1106a20c4417888f21e62394346872b0e5a357c6ab91751a9a108427384f3093e354204bc0971a7513a6417884a85ff1b6c47d885b081d08de3c4840e812f043417c80970ac2156c54587b91a81025e6a082f9021a08dc69c83af00720b8441b8096846f17b46c28d5f0bb2162c3dc409790ce10945454051843e025c0288008835f0fec1fe83f9181e30541f18b0882d32c3460b83d51821026669d82fd068633bc3b781f10132156c2c5858f1abe35849878169035e08dc68c84ab1aa212b408b8d570a0a0b7c21088351a9a223c274849e846f043401c813723060b7a0d7c5ed1a720bf41a183fb07fa0fe41c981af181d05a62f68d3902d206be1d78d4082d30fec1fe8bdb0d42304a04ccd3b01323464987816906da1da41fe877307f206bc37a8339151d06be17e8343095635446a98669022e0b7c41a888f09b212720b4cd1905fa0d0c1b6876907fa1dcc0b481171aa212ac6b08d530dea1b4c54e41699a320bf41a18cef020605a411b8d51005e19a416f8835111e127c1fe8a8107f60ff41fc814715262a544f98a51031a0f540d7423785fa0d0c0b48d510cd20b7c6c6883482d30bf41a184ab1ac2198c16f882f11ca1a2c3698d52813334ec086803905fe05a409b80878fa6218c89a408187f60ff404082371a8a33bc04c8d610ce20bdc007801702062fbc0438cba97df11346a947b980720fec1fc913510ce21843eb88cd0272181c25ac3e325290266040823719de2a2c040918d046e354404c8cef096a0be46a28bef265e34643dc87b11a8132ae3d287d097df2a2c2bb8d851a72177c8c68d510cc20be46a0855d8e561a3447388cd21f912d68c683fb07fa0bbc94c82f1021619c46b08d511a8a34646a0855d096a2a2e14e8d5e8abb1dbc3b4829d0e8908de11b9314896b00e41fd83f9063e1cac3d88bef17f223ac1ea9324846f157425c8099231a0be419184b5046e36746908da31b321ec43dcc8eb10ca44a211bc4b50aba12e404c918d046e1ee414c8cec8f730be43dc8299021e00e467e87b111d61f5471c47b98532342225ac4b50b8f) (ReplayFast.packedGroup 6 0x51762c58fb4a8873b0c850844f21154fdea2193f6a4031e2c6c64d658f1a359490054098f16081c91953f7a8124fdaa2dd3bd0b7e3632a2cc5bf0c81515e106820512a151563c6840ea8a71e3431f53c18eda1d9c9e054518a9247768ee863ca89f493c8aa4f2988863ca2a26c147067d512e3c59232a2b308343c7855122b247eaa24c16d1e9d511e34e86f2a88b1a7437a5347a3e247fa17fc7890d9a1ac49a382fea887502410281ff14b52cee59d83d707c62c5259dcc4907aa2ceaa20c12b0965313e14392b089df1bfc0c2851109dd2c6662783d707c62c62627cb4107aa313a353c59b0d4d50fe2f7847b08d11dd63bb87750be20a3ca0080a303f150f62938742a8770f6c61952b58d064ad404c86dca873138c9574a3589c650e250fca3507ca287aa1cc07b02f128b60a381cc9403280450183dd145950de0f38556a86b14b43a34b2587b20f6c592541f8f12507a41ec829107950ce01e80c8a7cf4f9c62e4a0187ae0f8c500511d8eda1d9c296911ca863179c30c542f841a1542a16c6170af91cc64748730a857148c3a153ed85c64fb41e653b580a64ed2042c03d0109282610580bc93ff28241f083e313fd282650483df144d50a62198066a183110c8605427824212baa12d0e124e612c2a11c011003e032219ac00b0669508609e81c48a131db43b88508a83f1df4634474f80661d3a439d06710e641caa0ec2e31095506e14580aca83310a46295401814e5002a0bc7890815505658f8c3507ba31a2a09c50f18a9217642e8b3328230f5c589485d90ba0f54622529da53a3252a07c1530699503633882f297db2fb45fa8c3707b22c82632c7870f123192a05c0db00cd50261068201040e2952a03d4070896114475c5407a1121134760540587ca31baa01d097210e113c75e54018be20a3a9ffd29721b54ff62d88436a7f7036c0af8066a7eb15949fa53f998da2c841ee8c36a7974f2c55e46e188461b8258dc3d307be0f8458d53f7955e07ec58f467b8ce219ea9e8c59527a14fd62b38634960b30341f18b04a7e70f7c1f08b4095db2bb41f18bb297db4fcc58283d517d94fce1ef83d3162d4fc61ef83e1167d4fbe2f7846ca2a30b348a853ed83da0d9a33dc67b096543262278e368da31b4486453eba7a6267a9f4c14d06d52ffe2868bfea7174e2c36e53e78a2231529f2c36d06c94f8e3518744a7c308ac1b553df8b5217429eec2451cf94eb60fd840b10aa21643ee87ed27594f6e1c28c04a7831a8c9e044e989d20faa9ecc36706ca057c12d53d7916a15329eac04302954f4e113822b06c9393e72786dca75b4eb40bb528da41a0f740c1928ca7a316a42e6462b8c5e18aa8e2d1c502e9108e211841f098d19ee11584230cf615f29e7c2e706cd4f36031836a9f773eec2218fb28e9f163481346e1a1da133236ec6e10e9e1b729e5c4e31919142628481ed099d4b160a992c487771c041dd45078a56141a3d5c7ab017547b68f68172a7930b8c215539d82c60daa85fc7670ee21bc23f7c7ef0a9d3e461ce86f29ee33dc485f8f911f8d05f60be939ca71b16fc9c64f91861a0c847c853c785c60cf29e2c1e50a094f0e26f84e319411516107854490bb144c1f1885ca78314cc3a351118a5a12da05cc1530702444405c46398f0a18e2917c153245d4676171919d03da0daa9bac15326e946263c79188a77f1abc25f53bd8f1615422a4c78b0a9142fe7b88f3a9daf42fc3ec4bf797ee3b5a045c5bf09c6022a7d7c44f08923eba9ddc03b22694ee63bb87750ee20dac1e081f8a76f1ac41c086dea22344440bd52458f1649129dac5a7085d4ece0b1836881171e1404553b1807608e29d7c4df25a142fe41c835291fb07fc1f188fc914322844294edb806600046b890269a1334247748edb087e3b4a684cd092152111c8594d098886113485f417d845a342472a83091d4905e60be81d102f14eb60eb81b2a7570c8421053a9872a2ac29d3c06104b94e965388b8506f22db29d1d0e106d502f63c380bca743066c1e8539f80ca096a889c6b122264aba9cecd091cd94e6e04c86de9daf3b9c76b8ecc9dbb3b7477984411da94e663be93978d624e560a99140a7271e1c10384e10aa1491626f922e9f733ee49228e61087e398a922c447089a3eba890c00d2241220692288809f7339947d884431f714e363c2938ca72310a425f51bb823e0bca42ed1bb22b22172867c6d1219d457609284a4817b13748ae855081731ac436f4001817a000405c538f80b633f2461c8c30dbd4e3635886398c721b7c9c5c8f311b132ae6558138a713083c0e2538780b610ea9c2c663021a0b829c1c10d26891d36113874c8bdb19a42f64b0f86322c3a92cc20724b1456e103915aa58b137c9625381812648ea342c5890d09350626b8d408f6316243d852af84064aba90ec20924394da62d49368a557082c955537f8066409a9a1c03726851bee1fd86faa6fb0ccc9804cf9806233e29bdc03522694d7e2c5910ca487082492151b9841646e28afc3f722bd4b6e197935e849b09ac12649f3807627ca906c3dd25b5464e0ff920ca1d3105c8c948ef843a23ba42ec78f10b915062a090e8a6f3024c2ef8282a52f1b2494b53778b5216ac3bc4d178b5e345a9b8c52926e14dd63588350a6e70a1c69d537189424dbe0ca8504a58b01fc1be92c4a6db)) (q (ReplayFast.packedGroup 6 0x15f2a86c20f018a072aa85c5ad086d537e01e94deaa13166c30c5507873a4d32a82c3991015540e29d8b28a4e3066c38b83cc9213242442d840c8133026436c46298c524f7a889c3812225102e938840aa95f52bc2be522183364882387c70f0e2615f2a80c4a1190953fe2c7937aa9fb16ac360857ca9f70abc9cf54f9857a4e7aa7bc45d035221e44558516a9eb201444e54f3894231caa78c29b053a33c2a77c31d084153b601988dca9d714f429c809d0bca118aa6bc45b29ae1452a74c7992979539e3cd94bca30b46146db54e58da63a7a22ec53d0a721172a71c4a91bfd538633085390a76126228ac5390a6e1452a6fc0a1004d473e29c853b0cc2473c21245158e5214528e7d1cf0931116e29e85390bba116a22ec09508b953760d48516a9b714e429d810f0935536622e94d7a1fe229a090c121004d53560f384c88137232404d8285030e1e92300c72b0b121802978c261068608cc40487fb0ac24bc28c4c20d231118361fe86bf0ef1030e30680c2a227138c8895149840601e48a454d389c64eda80ac78d295132c60558cb08b7301942dc50118b9617242be4fbb8d7a1bca79ccf3906420c2c7a34fafa02240542248e889cc7398c7d78fbaa9a3283403d8a648b7316e421d4e639cd239842208e62a99f01fc03e89f0a99b1b142664f399e720c347c6530ba4a20bc274fc59126153a7674f8e9d087e3a6a339c6770ce61de2a65c5af04b953260fd81fd13ed19b6337866d0ef1482e104920aa3ab035c8ea46258c4a0914482544f8f1e513aa63c78d289f0834a2754c58d761ae42be54c3881e077442a87dd25414abe104837924fa4abaa16c60f285953063ce839f26994b7610492dca97f1abc26d86dea97b1af437854bb8a16243aa5cc20900f24b7696e80f285a30b441a853bf82aa136c9df51e9a3d24582950c203254147968f29454a48b01fc92252d18f164b42a5bc467090952d638587910e85208e2e0878501a24584411915ea9671d6c32054b187264552a57c01f08dd4d3e348934e89831304031843ca95b1af426654ab8b1e22ec3318e06a953188c068925ca94f10dc9fe94a58b6a1de2a51d3770b9952862b28240a18342d48608eeaa93f1e6c2ab4b5f8b7e2d7aa4ec2270571526e10491fea71716fc9c5945880bf017c21c54998c465162a4bc209081951663c29458a7374e6c207549583d207bc06293892842050c97154938be611a2a48c7630ed61bd2a47c5330e95516e3c2945aa747058c94b9123273e4e8aa46c6a30e95522e34e874aa9131a6c9a7524f8f1208348aa84dd249d485e2e585c922d504ee3c69217081104d609d8003026951f62d685d095b70f5c56d546f871e0ddc54c541595ba2e241ee8b72967f0f5c59f4b3b96765052a36c78b0f0231b2572cba50a222b928d0c5c30c79449e2c891268f6300c43d8428b85164682a2ec5fb28b9507e3c3941e98cb1e146324d578652355a9e8c64527a14dd61c09374a447189491145078e16141a9d9c6c927654e7e2dc939ea20b107c882442d883210b2447c10f111d480690093bca6cf11fc9b354658c8a51929abd46d28de4d5c62d546f87220e5455551c5840e47129abc38f158125364a6935712a925364a6895109b627524a6c4e109a62532a03c277102221529e7d3cf15bd4f8e62c8c4107aa2cba9e7cb7507aa2df2941c3af1a3d18d62d486348c57041c315408b848a022a8dec17b23ca101a88ec1ed0a093fee45488608c570b243154acf87222b3a315d11d0c553df63c592830a9139ee1ea8c3e9ccf399c7be827104c63fea315c76d0ece4f8c73d946528fa122c319862b237a501a315c617280e18cc3b8822728de16cc3158061279d51f6162877128ca3e1c1d4947d252e436c5fb45b38b660962a43caab09aa314a60ccc1906fa2abaa42cc1b06fa2ac29e0cfeb1d7a098c7d251df8f16477c31f51f1a3e2515273dc76d0ece4f8c3b894651f0e17ec162861b27824fdc7e78e7aa90705240245461a8c22e12a40c5a928ff16642e84f9f80fe2ac2713ce3b04d2389a7c0ca6b16fa0de45b34e7f9cfe3e7c7c08e6a9cff51fc7c082611cfd51fe75a82631fc53e0613682671f013ff67738e7904ca39927e2cb7d121e2e427cecf9d1ffa3f141318ef09f3b3e7473582651cfd3e761388f9ca8fb11fc24554078536395aa01d407280547fe8f891fea8f701fc0bd4e319c62110471d50c3889e110c86154798b8a170c5694d41840a35028f8d1f128a54c8e04e93229cf72e4ca258b909ccf39ec73382651dd93c0678082631e0d51de10a84149fcb09b41318fe4a8eb099c7c1405380a6452a7e0ce2704ca38ea77ecf0104d63bf27becfc104d63df2a39c58f1f8d51c65c684d514d551b65358b9507262df27cecf8104d63f127bbc33f06aa0cf272bcf771efe39a472b82691cb93dfe7bf826f04c239f27bfd46d1d653dde7bb827304ce09b47bf4f779fc23ddc1358f9c9fc309c41318fe0a8df16cc12d546d84ca39caa35c6630d1951a6330868ca8cf519c7608e5f04ca39d2a33d4671f5209ac7bc546784c609c47f654658b52518e2ca85d0a8c32de41ea8ae69b671e2c6d94fcf9f9e137426f8a729f9f29bc2718ba29f0f1a749a74c918b8a170c6484f739f0e09ac1388f729f0f3e1c1318fce9ad7024c6b5545f806e392a11cc58d0471) (ReplayFast.packedGroup 6 0xfec1fe80511c2a012c6ca85c70ce2354c17882f90841012e0c48ccd0096361c2c5803b031202bc11687b900a238546dd83af021d0626685804b1b0e36ec1d787a68097012c01a803b1a160a5c6a9404b9b760ffc1fd92c11be2014470a858b00960a4c68581890522354a0c4c0950bba0c0c815920310061efc05d83dd021f12ac2f68dfc809736ec1ff83fb258237c4696810d060a012c05782970f71012e2c5841705fa087c6858095034e02ec3dd87bf0f4a200c025804d0476336c89c8d5280a3162c20b83fb07fe01446c392c11be217741248d0b006a43a404a885f10ce218c87f87d711aa118422f8473031234b4087831f1b75043e44385dd05fa087c65783ef049636548c68dfd0cc2043c24e946909da10b43fc868b026e1abc9df87250b46225a125c82f043e198c08687f90f4a092c9a24189900a0bf410f8caf07de2de46a980470972365433187f90b4e16842d285a31bc638349c78cdb009a002408b8189176a1a2c346877d0e3a1ca491c88c4976b16649924b7987f60ff481582f906162de2124c2971b7653bc6a9405180a233e41248dfc80a3177c2c58caf05fa0fbc6968d0121d22ed40288d53195a3652680cd2d0bbe162c65782fd07de02046ca912900a30c3408686630072105c10f885f10ce218c41787f90fae014446a934505c2168c45d81370d161a340c183b903f64e6267ccd0119f2342a680d3330952382267ccbb5199b0a646a94249976a354c6568d950cc6045c12490e90532342a124c5df0b16105c17e821f10be23243fc82991a16024c9bc8249006a1e92656c5df0b16105c17e821f097246340408d2d1bfa00d404990e9021e198442f87a511921fe41249378976b0fec1fe842105f20c841858d2d16f34a646ca45438a86494a5b9d25105ed2d8e2b4861883a70acc12d41218b264dea07ac03f024103be07781d301e92d1e3c2885510ae23cc46d8af9a9661b7a3f8c3f502a61fc2577c1ed079915763c181850a2215724a4c0d325e523d638687c88e4f188c1228727055120ce8ee9190903b1e74a834809832a14ac8b1829d03951c9e41e834e8ccf0e448aa4665848a03443118905244e03ca16ec663075e0b7232ec69d0ded178e1ce85e18d7e1be22acc4df0aa113c6311878b1b1a4b42202c949128a009a201c5c104ed0fae1f593db15810fae1c38393150d0fa60bc820524f90e963c1878919290d1e2f5846e868b08b479c904306123d9217dc58528e502d6019823b1ae202d216dc59504661862152c39127510a06569838f18d508ce2b785670b9d06be2ba856d0b9d0446114949c82174a5c9cf93b281231afc1b340039b6a0bec17c81111a8a0bf41fd83ff000636049608295052637146eb8d010bba163481593350066480c401871b0e561efc6ed9521017634940cf83dd06660cb40d795191b39000e17d82f90222351417e83fb07fa000c1d78d911af602046e480330122376c6fd92731b3a3494130823310061f5447a8dcc8123044400183af1b2202046a2803307fa0fec6bd8dc905f60be446e88030faa33e46928325023e3674a728dcc80070bec0888d4507f60ff40018d911af602046e4803301220c946fd83a51a4a376c40187d519f102461fe83fb000636446bd8dc9083a04446a2808100664cd417d82f905fa087c65683ef1b3a098411987fb1006200446487bf109a0a0414282a50546178c16d8247068e0d143d9809102160bdc3388ddb07d606940f188c5080a1c9c1f443eb87d602d41f387270412450216dc1111a8a0bf46ce826107f60ff45b1400385f60be40888d4505fa0b6c0018d9d04c20d0c11a85591011000e16d82fb022235141ff83f90006232c1d28033005a34043dc8ccd053a03ec1998dd70596376c2ef86370c010e9617d82f9022235141fe83f9047623746e993131bb5000e17d82f90222351441784030ab2158411d800305c10b6e17d82f90222351417e87fb119220bc16d8d9d08060e942b082e105ba001c122828085b70d0c978800305b50e963fd83a5080720bc46482fb05f2044485282850f72001c199951b05c10e963fd882f05f60be417e85610bc2178c2ef82dd06920fe41fd8b731bae32b41f783a50ca62de21d2c78d0bad0bee17d81111a8a4c7417d81111a8a0bf41fe93011b3a09841a18b5485f704446a283fb07fa0fe46c88de901024a6417880331a4a197419083a51d3d04465da8d9109e232b417e83fb07de0ff41fc8aef1b3a0d0c14c8d0105360a446e08db51bae360460782fb25f2100c20282a50546207441982db05ba044c08886670cca4502577cbb51b224b6c692810d15de0be41988ddb0cc62ed46c8829b05220a646e08dd71b02344c6804aefa5b634945da8d9107f607ac0f882991b8236d40e28d01060a069c57c44f1968e2bbc2788d9095df2d1c6da92db1a4a0fec0f581f107fe0a646e08aef1a012d1e5a38bb51b2237061488dc11b692ed6040829b1bae547c6da4b479b3a0fec1fe83ff07f22ed45de8377168d548e23c938eaa4300c40d380baaa3f0fec1fe8d7b0b8e12e46e48ddb0f623492577c1c5034e2bbaa72c3fb07fa0bbc196932f1bb61974a72551d87f60ff419282eeaa37198c6ed5519868636424fcc205041227e2a8bd42d0e8954562ef8606aa27088404987a480a7087c02955118d7a131aa87c69f0d26)))) (q (q (q (ReplayFast.packedGroup 6 0x89411380d1041648fc8c8924125aa142ca4980af248e03c42fd87cb1bc6237c9c6549382220344311822504520a7c2fd863f11be1f2c93a894f126e51ce1089262a8d317ec057829ea8b70e7479c5447844a089c1148fcd04c63e12a22c8832445508e16387a1229e508a407c24522be203c13b5423844a15b42bc82290c324a36a11829e93d308ac114928c922b24bc4c3895100f20b1c4f49445288e26649ba89e7130e24bc00c801113ca1dfc0418951040606bc48a5447845608a41ed83e5136238544b54915844a089c72b836d022208ac2e089151cfa27541228b11134551164978019044e004416394452836020c73a541b925e511400c82250022506c0418e5ea88b261c03c8950a837261c08880190022091413082631346020c9fcc56d0aea4ec4753839d0b9d3dee1338f7aa7b7170432053b1844a089ca335375845608941cf9374a7531a84a74494d8af608ac2b68579044e15d458893a9073625329d4c22b044e2c442bd856d0af215d479c894ca73b3ce44aa539992e60ddc4c7539186da08ac11283390d3a240a9c7c019044a15b41138575002253042e792cea53708ac1148e150a0e530440e894f127e24f494d893aa71b16f432053758d420ce29adc0d325b94d364b583d513614d16493892507aa247299ac205071e368a90fc2090f1a487a999c5bf1ac94cbe1049454a65b1a841d05325872217046d14fc180fa224a6fdcdfb1f82389298ec0190022020a98bd2e1075526361eb94968223263415e898d057e04442475301871e52e2088c0e70c66044297ec2030f0a4e5a979c615053e0b24a1152f18e161d1a969c22b04523852967c08328cd4a3674883af1d4147b6101807902e546360fd91ed0e610f467f88fad04c63b120cdc19b07a1224e3c492dc90ff0e649a6454d83f648342898849251a22e40b7854c88ef10a443f889308ee1d6c9c846dba31a4b4a0bbc6b102a61f7441d88f302ee4dd436d812d259d4b6e13582711ef54a660e192858142486a6b0c7831ac2102293ec3e11665499e289890e8b4f004c38887152021014e2d3805297f30f745fc43d1845608a438b83d0a4a7194c14f49ef93de101a6d1c78d1b4548ee2ca8618a47348e475c8449211148e622184411d81487e90f9454a44f01ec96e51e5840a47949ad52038416491a8fec44920bd47ae75584411d6547a6221844f20d147763c891eaa3871e44a2351b38eda1d1a80dc44f2035468e3ce934ca31b43c445251758d7e0da22a6c7810a9945263b58746a2731e142df9112a1eb0814a2a44cf8ee2133a1bdc37b22a9435e2e2837f1411433e44388e528d13cce1c483951809273e10591c28e630f748d9441f8e6222ca009c013083d271e1c1890e8abb0f8c2ae44238cd23cca202c3e3246903762458493004b037424240218f064b7200dc78d0c81004e21180250036008400984d90809108e4e380250036008400984050846138c4e7503788423ae2810c20300f219927c9c6bf0de906ce0ff818503653e3e37f87830e693d3604a85e5050907ce0f987789e8b164c9d84f398d7e0d92799c11705c30ebc17090f522e93c0614890209dfb43fc42f937a9c2b064c1e44db5861e20c258dc6530c311bf66da8b1a8ae748fc37e456b895a543220fc56b020e107a2b5d1a3083f15ac2b9841f21f22fda577c2e306ca0d8c3b58aee9c231e44a224e0d840a0e3ca2a4e098ed61d122d2c20b01e116862d285a09bfb082c8ef4dfb9dfa09c47804df1a1e246426f4c5fb0c7d378e7ce8e670e5e519a20ac2110829376e3c28dd78b8245226e9c2e30671373626e945a88471af42114dc981ce435a6e2c2e30121370618e8f8e9b771afc1b285b727b136d61f1821e9637087c58d92fc9b4f0e541c88ab49b3b0e6c9e44d959b2a0c742d04d959b2a3cf41838f329b2b0c1418f8f929b231cfc39d87789b1b138c26e8a8c9b0f0b8c1d548819102488a0ccc19928351cde28982010e6d36062da86bd262d35c62258002868b3ce41a24d53870a0dcc5b24d458b361bc22f3c5e70bd21de2696c317061e426a692c3330755313635f92e8967f1e4437c4b17a7f22cfc58b83e318992cfe1ea8b3e9a27159c9964d0b8ee21d9c37c46918d221a642be4d01a19e432a2f1c79d0bc533e655a83db154130ee1f28c3a99db128c2594cdb82ba132a608c7971821335e87480352509333633182e0893f0ebc24f8284995f1d04a844cad850e0ae25dac2010a1e153a22ad3bd116a21bc22a4b798b861e2c26f91e896231b249ce4345868a3eda57dc71507a123162cc917a891b1234164848a89f317cc27c846e912f11e42dc40a5814a11f423547d78ae215a42e647cf89f2524a3d3c6590ba91a2e2d790f88b8f11e421d45a586160c741908f448b431684184831b206d16867ae83031e9913b68fe80ee8973054c3e7937488c30e04271938c885b0de48f843ef83060f740da424986f2499a025c04b0005087e57d8b1b164a2c420c4c0952475014607482ca8097012c708829b1b76354c0288d9506061082087c5950c9a1862028c3fb07fa014470a810f05f20c8494c8d2c821f463402883fb07fa043c94c84b2821f46346fe80511c2a198401d804b1c221da43b9810f265e0c942b886f51d3e46c46d3410fa31a12cc028c0810b260fec33e92731a5a335c6768dba8097) (ReplayFast.packedGroup 6 0xf6406889bd13263dcc4a6834b073625044e1815518390d2e0bb822b044a4fac19b8339095a495a153c0b7004608ac1148177235a26c44b589a3137e0f641a5899880a302dc011822b045205dc8d682a700a226cc4d289c107b2266c1a5c3990c7d014605b8023045608a40bb91ad0696014448c934480a30444150805086971e2c05b82a7138a008c2e7822b045205dc8d68111058a0d2c4ce892312ee4a3491f937525a2269c270893c869708ac00c8225044e0044588819b010606bc1a58925123e0f6472b839912410d2e3c5811107ee03441a58979130624e41d9915a86971e2c088923f21b64b42153c22b044e25844ae896d03360b14588878b12b224dc4b7891d1bae25a205bc0230b9e08ac1148177235a04441fb8227269a14dc4e2878f016e0a9c4af895d12da0ed41e9862312b625349de88b1117a22fc42d86a927ca4552153c22b045205dc8d68023269a02dc3c789c502220f541ef899d13662644311894d054e17ec91942a7845608a40bb91ad00460f541ef8991129a4d34112829f054e142ca4642a7815e04444d984010456089411392ab258e4d141b680fb1e7225e40d78e56816f08a40bb86150802008c11591ad044e02dc4af895d12b20f4c7b9895b129a4b1c1b683911e7225ba05bc22902ee1854011822b235a10041ea83df133a25e44c88f730cce253424b40238046268496989c9138a14dc2e7817702220fdc1158225044e08a44f28fd1076e0b3c05b8623054e0d2c8fd885903c6054c979895286970064008931d1382266c1629375131206bc04193b0816f08ac11389e51fa20b3c2e783b9076e04444e489c50a6e0fdc05b8de9055a20ac1a581e30f92054c1638940869720ac41481e306961d826f4c11101a20b5a48cc2c513710b5e4dc82c5125102de115822713ca3f4416b85cf022209f44e48225003e08a40088de901a203547108227044a3de410d829d1e0a00cc48c80b69bd347ec8b882ac93cb04444e6c24512fd2716106820b04022584162891c8f931e3c3c3878b138227ac9ba899a80472724011822b045205dc8d689ad03062592151c9ab03062582011c7c9137204444f280d1044a007c11480110046247416490051bd1008e4f291fb10a21e3c29b82270b9e0444151822b1fa20a9c588822902ee46b41fb82a1004615d400889ad138a0ee445f86a90d5e4f644e6839b029625144ca81311e7d37a61068de902213dce0bb8111054208ac2ba850b24ae1d2c9ec8f098d4644aa4f2c5370f9208ac1138b1102ee04441fb89b9041a47ec42a885911e6078c0a6836306d60db43b2876b0d7e48d428587470cfa27926f4c96d176b188c8ff49e5938a4b0c4e647c98456089c588822902ee46b408883f7003200440cd82c5058e020c0d793b112f225644c38989130624e448f81830f1603448ad463f82ee08ac11292a48b9f3c241638f0902ee04442e78959130e262416286230f16247c8c5882b22de22e446b9191176a18fc28589850bf61c2c3e445cf9e1208ac1148177235a006400882c50b9e26c44b589e51bd20f644cc937501063dcc4f381af0b823a426f4c2270452506c7e645cf9e1208ac1148177235a044416285cf13662494311878b231645bc46b8de9201d173e00c801101060444112856d044e15d41148f731cde3964743824504ca09844f48e850b9e0e749ba928c9ee7044411582250ada089c2ba8229288e3dcc2e7937503364a341228fcb059e248403c893aa51b25741ec898ea01f3c247c2c2c5044a08a49464f09937208a40bb822525e64b4c78483d512b20f4c4ad8225003e08a4008896d1f0a40162fd8e219c420a7a7c2c1110c4625ac3c7820d23e248cc1bb894d12b93c2611482251f0a08ac80082271f9a0444150856d0aea4c74165897f288e09841328e87200a403407d85cf22ca3c24366900f00664c36185930ca63b08a411292f302ed199e115822722aa199c1b68f3913694b4e115822902ee46b44d652a58d460ce294fc511253d27b642b88db10b21f2c08882250452514ca34924293a71abc0aa914093a314ec29c89d292af041ca334915a8ae26fc103894082ef24540bb811105424a941658177022227444d689b913da24a43c1898d243a216405787cb12ae01a445252a5859205dc08882a1044a15b42bc822905961864739c103053d2c6e98e865928cd27b64e883d71359276e0a383aa93530e3c1bb893c92af08941138229053e193ca33897e922b08a41128915053e08ac11483c90326007c0088e20926b00d497d49158ada15e458d4177858a05da332c2cf1fa1066e115822728b505de088822b044e508c48a82c712fe05dc49a89ed04161e2c91f92d112ae01e426a866513b62c444d4417792fe4c741639423122a0894113938d1262082c73989e1033626cc95281af276205dc39783dd0a163e744b6829d28e54a96115937512a6266c03c838907b63a649fc82cf134939ce105811101a214dc115856d044e15d428681770b9e4dd44a9899b00f20e249528e731e7209144d252a59336254c2ba856d0b9e04441fb822b004608940089165073a05f44d2812d0296054c95292d3031a26ca0bbc7810456089411382292762395c0bb899b07b60f944d98e1512d905de1b6822526ea0e644f58953134a13840bb93d6a71b508c48a931d12fe24a408886230f02)) (q (ReplayFast.packedGroup 6 0xa8c4d2401181062624153801f004600641128227002220740d792ce8107044410d80d1004605dc15382110f2e2024969801f07ee08ac00c82270022188c16b8341162220744e881af01064ec44c281d1130624e40c687050f0a0554357820322810b5e4d080130af615d42b6802302ee0a9c1088797101215e408894af0c46086c06892d3003e0fdc16b8539031a1c141a6938f26ea262c97e8938869b044406881770046007c1a6897322be20ac41288230f962114602927525350d36969801f022208ac11382cf139a3f4216bc02302ee0a9c108879710124b4c00f81110456089c4c2938f048a19944cb421ba5a6008c0bb82a704221e5c404892d0e0a24c400f81110456089c48f938f0436248449182a3848a19920acc6af0bad007e0ac8023003e03140bb822504520a7c2fd82c9058a03a411591ad022226b416b89cb07a6188c8f88051132909fe0098177004615ec2b685790aea4364a57852b2a190566011801f02ee0b146a4891480a3008c0bb822b044a089c1b683390e824e4486e8362803f05dc08883f7044a08a402892d31252034400f8159041209fc29c818d0c2a0a7c05792a7127208ac113815302aa25dc588898284ff007c0bb80510f26008c92a898482b3007c0ac897a803f056400f89b8833714cc92b401f8456089c00f836d071e0e449ce89a8803f24a40888051044a08a400f915510b21f2c92180af24a5007e96983d3125204440bb8051044a08a400f819b048a185414f80af248608c610487c321de45bc42b89050ea2103a0cdc11101a2008c0bb89a3131e1854298948b1f82269a00fc05125a60f4c494802302ee007c2bc8231042614c4243846d0a0e066c0bf818d0392051c4cb423182ee1e4c011861522c6066c0c689de833708ac1138b1113a2082408880d102ee0fdc11282290c2a0a7c057819b254e08ac1138b1113aa05544a8419b82220344011817707ee08ac113853124ae4fa49534159858e014205bc07901d901461538051022208ac1148177235a249406889b312f202dc4ce915f10561f2c93a893e816f008c115822902ee46b41138b11103a26bc4da8ddb127d01460bb8023054e10541b687970422202400c801102b221fc9ba8083035e01440cd8923127a25dc05b89a68337044431183f70336247c4c58985127203443c286b1076a063438282032729066e088862307ee09140cd892d123624cc29c870519e5066e08882450c460344482882b10521f2c0cd927512a9066e088862307ee1e1435883b505460ec43b0405180320044041811107ee24c44c489e112a626944f580d10a72063410184b9075e01420acc17700460a9c20a836d0f2e0844404811107ee08ac113819b02b224c44c489e101a214e40c68231134a2c4440e89d713d6254c26d8155040601e49454231822208ac00c8225044e15d4008823082b30a9c0bb8023082a1e5c1088809033604441158019044a089c2ba801102b2247c49687050436248c118c2cf048a3dd418e8fd922ca3f5c13880831ce1086e01181770f2e0844404892d0a720444311841506da0fdc11582271622207449589331236136c35787850b82230a0acc02302ee0a9c10887971012066c0ac821b0d9a06bc4d087850222034431183f7045600641138011162227440418231040602dc4c28983031a1c144e942318456089c58889d10f0a044431183f71272253c4a585c10e0a1abc881421b804605dc3cb82111012056410d820312aa008c40e893c8437008c0bb8797042220240ac81d10436044406883f70456089c4f189a70a72063458889d912aa05543f992748437008c0bb8797042220240ac881d13410746011898b103a25da0acc013022203442bd85750ada15e4a578177004610541b682cf03a225fc167811107ee08ac112821b044e08a4122915f1ace3f2c7ba8fd5104e20ac13f827d076608c4117841b1076078c1a7815902ae1ad4359914a83a304440688177004610541b681d1040624e4122915f107a0d32151c6b106f60a8c1dac1110a72208c4c2437b82221c141da872713090a8e35887850222188c1fb88e3107e20b448b897e8337044449080d1133605dc01182a7082a0db44b9819b131e457c413883b05450d2e3c5920283fb1af4a44402382220a84011931d03fa0b2a011c17724f2008a153c11105420b2a151c11112e6091407480190022020c49d8051075e503a0cdc973133603a400c80110336020c49d81af180a02de03c80b683fb05dc9248022816f17044f440518222089c114824500f239ba011c22b045205dc8d6811107ee089c2e7802300a202dc16282a3136225ac4c3892f07660ebc0fe83d9048a03444cc8d6726ea279c25c895085470a8c4e28537016e0b1498e80510046173c115822902ee46b408883f7136625b449883b3075e0f64068899b26ea27ac25c895285470a8c7c280b685471e2c0888623138a02dc20080230bf6477c16b8965035a491a05bc9b9263a0144011822b045205dc8d68111044a4d344e280b7053e17ec151896d0c4610b449b42a387aa26b205bc023016e0f5496940b78206008c115822902ee46b44af83d312b6044498e896d0c464d340578051268a0a744f692ab06f6142ca45896e80a3008c115822902ee46b408883f7044e02dc1538051058e1854164899f12c226ac15189271622) (ReplayFast.packedGroup 6 0x5f61a2817d089e3dc2595c99321c5294e78d8a531e2905c600885d715e905ae595817102d5131603184c497df3a9c82a844d20ad2f0e0018cc9089e36fa5c0ce0702712de67d78b7920363a2a5bcc44108863a425b9c7270de5296691c8a5921052ce679590c91e412cde57a876b23852cae724816f1d7905ae0b58f58964b3a9ca2490569637090c17e899306c2179c2bc4af58d3a2b8e3c8874495c31dac3b186f2951307040dd81f894b70ba40134a59a126113c75d4a55a0ba0c847a74a53889e38b24fcc7270cc927b639e866c93d73ea44f4c44f1cbd0c6618c8fac81ff047c01340f781fe03dc0fc49e1a2760bc40ad89e08e87175c3a149e79b1a30124f2c0310faa1efc8e549e38ade0a3a4f0d17506d216ac2e649dfa2324c8a08ac03302292766404897e929f253c26c84d114b62b441f18aae929f27644ef83e3129d277e5568b81178631841a48c5e93b32b8452c8b3715ea0d2459c49d787820a7a4eac99305e5274e3b487730de9274626c8c98939b19249ef49cba80e103a118c23105ad0f1e1e3828e8b4f0fec2d38778938b02544bb49c3859217524e0c197004d1316262927a937f3af4221908e84630ddc1228230937b137ca2748a191424e4a22ac20700fe115241fc5a1107e3cda3aac59528f91c7e3be87550e3e1b624dcc593277526d606f82b89367018402e81f893630b141d449af861a4e0a4d6c57d028a4daa4d5c0a703f126a635f8f90934f034c310925c934b07e43cb89868df31af437c48e3a61e238a2d8d30f0b61141e987850693474c3c98545e7a61e179a4d0d30f1b21267e9878b72933b4c3c9ae499ba61e528a339d30f0ce519b6987866c93334c3ca53460da61e18324cbd30f26ed2656987918e8df74c3c37d4993a61e49424c8d30f2209263e98792b2824b4c3c092467ba61e19ea4c6d30f22a519de987867693174c3c8bf4665a61e19924c4d30f222d189e9878626930f4c3c8874985a61e441a3bcd30f0ef107e698781f8881707fc1ea840b2369260e987867322b925fe39386f492f74c3c0db910e92f34c3c471843a92ef40ac0198d6892e7134426f8a8892df15c42b485d092db0aec12c496b855e0a7a4b4cd5109652586005928e92bf0c5c210495d8c9e17524adc6a10de900fe01f814a92b316bc2e849578dda1e9a286c50d15c5255615c82ca92a700cc74f49518b220c2ca35494f9932137c564494d861a52aa4a5c5bf0b862ba24a0d12900722fba49fcf450b2648ac9dd493da8262c721f5c3eb18b62aac1c68bf092772e5c2868b8e9273055497649379c062aea499c933191e32142888b2c926724cc599850d165524ce2878513191124a64948c068a7f0fec29f87950e1a16c2498c38d25690ece9b083b2925f34e452983d714a924b69cf9296893f198c2c4872b0bbe1a3447288c9105e127a3d6c58f0e521eb4212492b9a760bda360c6c102ba1322494cbff1801245642b88db0efe188c48a8640924f1eec97d49258d7a1bd2491c6ff0a223582490c185253d247ea5e876326e124763c5864092370344414482d8a2220b248cc4a10991245610580d110b222e43e592d108a203ca47ec6231b45238e0319364914322f442d94b090ff4c3c8cf483f9f5a0c347c5483d81ca009a416c185239a228447e482984164722360c4c7252e1b0417948278aea16bc2d68067004d2096290855703ce1faa348c20300f6476ca2c45b18b625292009c0130d21206e009942c81eb004c07a48098026543a3f9c01329bd1fbe00995168e1f004c38747c9802653f23cbc01324d11d8600994948e9b004c90b472780265312382c01324491bf600990108187004c06146d780264da2359c01325c518b6009862c8cf7004c93f40bf802602fa071c01301c519de009874c8ccf004c40d46658026460231fc01321a9175e009916a8b9f004c875457d802643b2013c013004d15e6009857c8ab316fc36b45318d7e4e8a295c67709ea1292283c013222e17d4a8744b98e52181224bc5131b1d0ed610291bc87670bf46ad82691a7907ce0f881f2827715a409d43b18f06263200dc62300350dee35890d6869f100437e434d840e156216ec30705b90d261038b7885f71c2ca1e42d1841240520abc15705a10b5e069920a80a301447bf42a787363712151c78f285d09fe2c982fa84fb08344fc421b8d724d3a0e8c78f28d906be08f951c81bf004c150811101bd05de1fa939682b308043f7413b8ae219ea041c0331ad501461368fe080470f4c592401f870250e200cc18f2841004611280110592007c1138b1b12fd004600c801125a6008c0bb811107ee08ac112822704520144062827f053e141c2fd813b12f626244bb89850c461e3458880830a721c144c18159131504ee02889a1044a007c0088023018a089c04181af12ad020e01181770456089c35f836b0a664372028d2d30222020c13e801101d2007c011819f02ee08ac11282270aea031402882451fa23de478282cf016a161c2c88fed22ce3fc2028c023002203141128229053e17ec1a08019003e04444bd89890c4604ec1b780512731020e00c801125a6007c011817702220fdc115822704523f348008d7f048a0d241a1897b1312361413f86230f1a214428388bf0e0a261200cc2c50023020c01182a725a6007c088822b044e26249c7899b0022))) (q (q (ReplayFast.packedGroup 6 0xdfc6028b5507022992091c123202117863cd85e09eff0eac1d0879b14d31afc378436f94ce0dbc53446f38ee61da43794bff832a3dfa0acc13102b120265ff880886ff0e541bf4b87970e472a7bfc5291b1921ce82f88729aa70e246a945f38be63dfa919c5ef08d13dfe543838f17e13246a068671024e048c7bf82f096bf30142e28b5e96df32445c985bf172913de27b84a486e30dc454e43739e660dcc5b7522b8f1a4d6a54ac38907060dc454a52258f221bca2f9c38907062aaa2f7c5ef0be505e609881789a27344ca845217841e4702905c11f2881480ea388b90a3e71f748f64bff8bea17c45ff514b8c1a0e821bfc37f150141a62b293308dd71bac8a5505fa0be418c21f9068a3c314bc51651db8c2e2dca82fc4450896417a8e6d18124752e1e2e28b8718d5472e5c38b84a39311e498f9386a38b1e6c37851bd8f221d1a8dac38f06ee2a7a8d6d3ef08da11ac3898bfea33f183c363918f8c5626825d3d3ef09f21de258acb1516e12dd61e0933b05ed0a965ba8b7d07ae2e5a140c28114e22e9c5c24281854a0a028c1cb9509c629aa8c0c56f0ace17425fcd00f17f22af28bfc19320b945c63b587630de12dfe6589271258127960d389e494db29b45b4837916fd2dde1eb8b769e3f3c7c4c5516b96962df45c98a6b04422d9a8b3c325096d3e063da8f809ffb1e447fe4ae78c4650224a5c94b167a171457343e7834e200442683e6974f0e4c5d34b878b8616fc5c35165965e170459851638a262b528aec6c70e09456e5978c9307c631625b1c57716c5454e25b84b30a4212927add19b27c617049e74f4ba6723012184c30906360c0c7a54309a06a0c247ad514b8dca179c404492b89660cf4095892b0949450617183caa277079c0e245a78f32169a49cc4d51271127e183849ea257051c98b4221840a088222ac4df08a915663c28558a22f1e348f0510f806a47ca09dc57702751c46023933685d71c441754ca38f0a328a7d7c6791f5d441e008857890ff090c43f51058f0a4b32216c1071fd90886311842c8137088404d50ed8d924e8a875cbc116fa091460b4bbf97a62bcc1ee8bbe9eab0c6c18e8f54a1af35ec2594c3b896612dc29484a48f6b1ed461d50d594de2abc5f98389170529be86a8385070629ba86aca8d071e2d72726cc5d0a262c72567cacf21a90d8e726822706c5319ea028b2294fb0e441c78a7c959f2b3c1c7839518cd43565c18ba3072629ba864c53509ee12ca382d3d30e09406e223905ea02b19cc2655011824e07e258fc38f125e2c7a42ec85d16750bae17583ca98772aac1bb8a9680a7198c0294c1f80221aca5bdc7990de5217642e901a95b72dec56d4b71983e2ad258fc38f20222aa258acb7114e92c0e58a8b0317e60f6461a4b0396060f7c5f54b15963e2c0c58a4b7ba82a0f8c1ea8b7a95b72bac56d8adc85d30ba41e4477d8efa1a0c36c4bf989b231f25f3cbf917cd008e0118c3a9d7f405475f509d8afa132a849c20f0a52072a737c4df1cdd42461038aaaa11f00443a686ed23514176053828ea03730cc58e83dd18b93c7e78f84b6a02b42742249090a0230f54748441f8f02107c2a7500f89a2137c55c45438a861de2802c727291140067318c5f063629627fec7271bae1ce43bc4e8b815211aa10dc1ff081d038e10d869b29121dac35d80e31d153fe63b687489fdf04f40a180269fdb3ff496d8ff904c63ef27f4c15502f611dc3ec4e759cea09b41338f789ceb397c1308e749fc33f847f48fa904da3b027f4c26f04e6397a7f0d05b1f2a09c475344098f12102269ec2fd1a7a099c1308cba9a7b0bf466182631a793f767cc907304e23aba73cc26d04c239e243fc2fd10fd3f369b68fcc9fb34e7c2d693cd08793f5e9b581451f613f562d88dc49f9b4e7c96b8436925b24b45884fcba1123ae41358fe69f833f741358ea89f7727e48d84fb183da02b42e74faf878a049c17b4fad879e065c4ea83ca9f230ff42e7802703f2049c1b54f8b867a470417b4c1f97120df460f4b6b94de2e0c1bc8b6a9f0b521c62b4e31848a4752362cf330d8a0e0c1c58ab28d8b3e1460245bb8d8a16ea0aec15d1c613e161ca839115093dfe1fd81f89eeb261409284b29b0f0da46c3836a9ee709ac7e64f71872a0e3c5914f6789c2460a7b0c04f009a3fa27afcc01258e2fc2029c41900a52b3e5678aae9b771a846dd4f4f972245645be4f4595c23eec4cc4f3f9fde3b0c13590a09e533ef41398e649e4329ac5c88b9511422df278fc52b09653a464978a609d171e4c3a24e71955e138c6334e6f89ba2aca726c6c706cd38c625184c89c431e1436f4ca38f0e1df46514e078b1e164ca2e8fc89c0719b433984b29bd31dc43b386f49a7316b4a66462787f61de43138d389baf1c9c3784acda7862b4c26e8acc8e2f1c5c9d049a98f3a26a22dbc79d0b6d3716471843c9b2326cc12b4d8d841e071a6b5ca6b15be04c45ad4d679ace38c42278f289ad31afc1cd91c296e30de45b84d679e3e3c8c2248e2e8d83073c3604d458ed635146adc5e91a731c442bc45438a861b142bc4d018a262bf24fac20713e933ce8408d00887716c421d4c5f98be3d8472884431ecd317e62f844f0882393262fce4b08923d7a363c6c70d8615e22f9c5f30ef130768e2834c97ff1b943758778868b39947de844f1f61) (ReplayFast.packedGroup 6 0x5143cb42f78022183c30b8bed0e4e1e4434d871b23b20a6c14e8dd719a218a43aa896f115e12bc25b8fb9090a1dbc386870b068e260c00680a9252e0bdc0e5898705f210847fb89511f193eee008860f0c2e1c9ca44824305fa18a42d78fba9fcf2fc458e83d918653cce7f382631d712fb65f687410d463ccc5f684930d4635325f6cbed233e46ce6a68492a33f14b4799d25f075535de3b391b297db47640088295053a467c249848b057a0b1407c862b1aee17548a484b7064a0ea44968bed21b63cca8cfc52d0f2a242c88884af286a175c0f381410e161c1c25294cd0862467a6bbc011210a26c24a8c9f30b2208ec6bb8950a05f3c8486d8fec97db3ec41b5939f2575269600881cd21ba40bc0a292d704aa2692581cbed1606513ca258623175a2ef41ec8af0a2931d948a4519f891e47bc24545bb886216ea5a6c6230c422d327e9cedd1cc63a744f9930c99a3004430b860f0e7e375c39389cd0ba226842d68cd099c3000c025844d08963382607cedd063a398a0dfd351181d06e60df81b903f13e3674d8fd304c63e32856ce7704ca3b4264ac5ab1341310e6218b3107ba3252668c0030096113421f8cd0a10b0ff430b919e815b02b42be46878b221a1c11d503b95662b5c1f18a5e8bdb40ec85685ed2109175e00886170bae1d1a953cfa320620c2c84652a58cf24ac294fc1f9078a39c294dc5cf06d54a3e5a390f4a3d709fc2c88587217145065988a57165e281489c8b0c9f7f3efc624cd671cc63b745bc80930b2202d2333d25f052a1e543a3866723de3124247504787960f243b181e50aad31262448bab994a0b2a5d4cbab175130d685582ca974b2e9461a83e107a631225f5c765208d2a0e5418a9107ae2a125d2cbeb17e52dde5d28b77170544162e0863ca18717048b050538b8244127d7d2f51f5d3fde7db8ed504c63fda823c76b0ee2150a7e3c1cd0c624a527dfca591f7e398a7d7c2591b223ebc43f4f839cda3f1c1358f829f7f0c0c18e904720a611247524fa59cda0c1c72d4c4787ca0f646234dc19f4a3efc1838dc09f7f413c1818fbe9f4b426c819830b1f4942ae65288c11b9139ee62b8e7b16593f5638a91409dbb3b7486190ab089242e2634c1ef03ee3f520cecc69002a005c0ce51e98bae1d124d5c8e303f225e407080268147028c4d55065823e2672585c37d16153c8e3388f38951710dc21c856f15152ce659c8f231c76112c7174f23889a11447914fe39fc647a48f5501b9d6e11348324a1fa0363abc50f9060981f11f40fc4a9395260e3c1be8c0e95272a841bb8a92a3fb0f0c7ee45a78f3200442d3899c81cb05840724fb183ea3ec411e9482a36b3324674872b19c940a62ef9028943f110c83340e581ca50a2501c9ff143e280a7f1d06323fa3aa21bfc1f51f610dce09f81b711c6009a1b8c37306e20dfa52dc02f00763972286c5130a19134e5648ad109a62b5a145c28b14b60f2a713c2bf273d336e65493d485ef0bdc6bd8cda8c1b389c8da87990cb2342c8cb860d0dee0b1c7f1527b8a5a52328dace27058e4d5a713c6591c4e46d483184511d5146d62259145889a3aca80acb9116fa2b7c5c7850f121d34e679c836e96e3242c5b847c99a7215e43e49014a05316348a2823a940328045214f97a0523e5c1859064a03749ec80d8ea8937f26fc843437386e60dfa8a3c0650e091a3e94b868e9fc71a841b7ca9506de4c0a748c14706c20cda591c299067d24be4978e91156a0f545544b1996322c8a5b8c52121c92c565b891b516293f762fa87189e0f16e47834f998a5a1d2a696cd2d1f313b1e2288ec68a0f08a42834fdb8b5a37127e0c26b1fc53ca64cb85789e0f4ecc21b936d0b6a0da2652c6331949256e35f895a9c4f3abc8a39072871b3f74794826f0719329607382b884cf3294713827304ce3c1a7bdc07914791b2e7e090628d8f1de42d886ca86cb1b1c1b24f03a7b244026a9c5f10bea2622652cf131c5609ac7814c9995ea1dac708412382460bda0cec19d11c52f761e0819c94e7329426d8c988d1f4e9c266468984c63f6a2adc68f0ab61a221c6c26d1dcd0dd60a692ec86e70dcc539837514cd0dce1c6837286df354c1b74a95952a2f74542837715012f761c7837d17b939e673c8f7aa51b3f947d0528b9366483a93fc8c1274e52b2873d0ef21cd49f603687a4a4f7113421f8eaaa0ef042c12b939f04b20584a6650578c46512a7caceb10e523ad27bdcf7b1cc934b66968fa506263efa52aca551f293e667cc9057063a41da738c12305e9085610a879d22d139be7378e709e6711e45fb43719e660e2c1b8499f933e0bdc2b49430a12b2b6c58b90950b822c8a632d455081e31946505269a8763172623caa9189213546234beb97d60f5c60551cb87a60f846224b23964630e41ee8c6e938350744e083c8a16342c42108fbca143311462e83d516652e8e9648ba298d3472c21e4c35986a0f6c634509595b62c5c2e08b189f53428484a8f1b138a3ea292acc4118b20f5c649525198ae30fc1eb8c8ea48f06b405a5239a4722fc457e83e3180d490e192813a9b2b365418e8303208536567db83071f19254e3318952907f365441f5239a47231741f28b1ca4730f7c93e4b2396322c8a8e5d0e50b6144eea8487a30bcd40460f6913a89ef12dc27b84b296ab0c6c418437f980a)) (q (ReplayFast.packedGroup 6 0xade02e82b68b7718bc2dd483d8a8e20f2651c79b0df108ae062921681ff08ac07f45738f1615ca4f0c67113c1092e186824a994307d47eb4c6989b23fa2633c6f31e89307626f8c1c963708ac58d497b83ca25ea3f7c0110fdd038e00880e298bf0db46794c498c3a187c3fc40ad83da07d40564be381264bec5f18282988f003498a4c43828a04fc0134bc58f2a50d2291c7950a464bc2361c5710d864f6233bc24305fa19da5a0cca1289e31aa52acfa7062e427a18ccc0717e20f5c5f4431194aa2d0418883191e6d0c4618983111e79295652a8f551f420c7c79a4a7d94fa2f12620c2872529303e7cd9058977f356c1e74b41862a0c3c18b8f5c96771d94a1b4b19a0f641c436790789613037c1654b038a5e073257bca8717be2fc45d78221180522be4578c0495d32b5452e83e315612b5e9f38b1c85d71e34207930110aa07748f941e983d231a212ac2eb138209542bc42b7856e095a554c775090909fe8f5827f1f6e160c7d94a5f9eae0c848464a0787f60bba4d1d3cb09ba137c56047f3802232a43f9499f9d3a266e81e8443208925a65888fcc8aff12bc2bf84a492a724bc2718b1892570f0c8324373837a0dca42ece9b261a3b52425c7390e7a266a2bfd427096d0c162bf909b1ed60c14827457f8afe0c7c18690328aff3d241838f588483003412044c18182031c01343e780864f54984811d07910f2e9ea8cdb0236047407b42f79efa51443118bc50b822d2216ec53303990a2e31186211791096e0e784b282fb0a548ec82f70982473414d829d28060b7416284130576497c8a7817d05f20e7c1cc828b064e0ccca8484a70092442412d8c4285170bdc26082dd24be41a415d817d073209641cf82f923b20a548e682c5091e1484209914f0802500c14e8b3919c2004414d83cb064a482c0248ef712d2267c33380e5075a0a2c0138d5b033215fc23c8e6318be0f9c11d43cb85f2500c008833d029212a412d8ac118860f2c425876b213a2dbc85886eb89b232022f6ca5f15d2281c59e8b4115ee080c1a3c77f2951096ea01801104b60f2c425876b213a2dbc85884d709c62ae212dcaa916de2efc858914123061e1427194c9295227da0bec2f709820b7492f90690a42104c8a78411052a47648e68ce100220a6c14e817d0d9a1bac1ce94bd22e242fc7d689a3033a398c5fb8edd1fa627cc986844d088e40e20bed1d905ee13048e682dd058a123c5b190690826453ca018ce105364a8c1d3817d180a2d7c54384e3216105f6209841104b605f216ec4c1053a0b74297912b03990b7642e82f9052a476417b84c1239a500c14e8b3905362d8c16e86cd0f361a841cd94bd22e224ac19283cb162e2b6c49785c300fe3bcc73489531d410b7617b885d052a47648e694030bf60db416e867d064e54248848b19162e16fc31e88d911e61b74271892e85bb21741d4829b23b20bdc2608295239a0a7459c940315ae148417c801106822c0c1d68fd5283a0b8c9e38619068e0f2c254857f1f621dac8918d871a462de47318bf71dba27cc11d87fb119220bc7a682dd0bda112c8244b03925e2c6484a8adb09c601fc7734ad785f22c0c4978b19162e138c2df90b090bb0a548ec82f709824734a018ce10022008c42e855320d20eac3758d45238a42fc35f8fac82fb303c240847f02fa0d5c1ac929f03e607e20bec17d16222b5a42ed1d905ee4734670801120d22d8c42e86eb2545217614a82f723b213048e694030046411c25781cf06b247141d546298c522172581c4b7064a411a554cc93165e0f74620495184ca39da4a7d44511bd22be9f98c6684b70aec12d485d863a1e5e77982631ffd18a618e853184e20994740425b84b20d5412d8961107d0d3e67c83d307c22aa210fc2651c85008e457821f069e008a260cbe705ee473414e829b052a476417b879709260af4623810916c61304350839b10ba500c35091710a6234ec1e5853522cd14c656d892f1676137c7f644c187420bdc834829d05360a548ec879709260af462380f9021200441b683fd0dd6500c35f83fd16c641a407485fb22e242fc2608629033e4ac4738853106d607b46e28fbe8c534fdc29a8d3b251222bc4a88b028983122c5b19069095e12dc2608d7916124fec5fb92970c52253a260c48509820dac7e39238988f311c2ca8958988f4e7c074801114b241a49cf8d6704860bf412d86eb26c6002c00b8c0f1892067c0d3814b18bd2f9e1628492915f0d3c5f3821e90bb051c4574797892626c48d983fd188e124c07c8109058a0af417b90692286122c5b191d900220a5414d829d06da21740a3938900921e5c651814707fa3dd461d8f7701c9217629a8d3b2512436c42e9402988f0bdc24982c501f2042415e91b323b20a5414d829d13620ff4834914316c6311c651c327227624b41ae902e988f0ff451684b7095e3dd4192892d21b6129469d8bf728064e7c2168ada97db10c494b4ad792c210f24e6cad70a26297a4a8cc47043d22be00c8f8a907b328c3c0878b194d199e070883c85ef004430b860f17da1a6c3c882f70a5a199c6eb42f78926185c4a889cd0eaa2fb416282bd05ee1e4434d91d90bf6042407c8cd1115e12bc3b7870b13064a5c8b5495192a22fb27c6c39f05952546008860f0c2e401217bcbed0926122c08480f91f760bda314c0112a1a) (q (ReplayFast.packedGroup 6 0xafc5e080d109ba01f491446aba7c639ec36689b7186626ec25a90a1279e3d6c5b7867d155639bc9ab939320a622d445885fb0b1223cc44f874b1c42142c35686ab227a1774908852718a92dbe3668f5b1cf61b34555935704a912d625a941116392d665f584c693bf277c8094add85f243824efc9df020e3a324efc44d203925ee2f48988926b18342ea47bd84c24d0a3a4c86508491cde2d7864f28c515062d690f88a3b47647529043089a413a275c96100aa002c4bd81bd131912f604990f30f7a233497b80bb07ba5452251cd5b27a912762398ef31daa112c775447388e6113422790cc88e742e422890b488e311c41f283e316b111c656c83e115b9105638083dd0e6d066e49a82dd03121c6c0cf819b1b5241d46d290610b16128c7888035082a11cc8359071039a12ac2a0906f21d2443c42f886710c6218480388870f8222ac46684710176000428e851f0c0e181423c800725a213ac3c585610c3a419c458849d097a22fa251c0c51a923f44249419b831235244ef80c5018e03040cd85330022495c370909d0946009c02d860d0925066e0c4819b0e92352459f90da89db13b499749df926a06243a48d490a66495c86e81cd167e12ac26590da926b0624a4744738e36067c20a906b26a624d48034415812a4d7c469924c85bb0b7420a8189291e1a6c1f542dd8a6652340c4d1d91a92185424982dd028e03146a4829b052a18543a4817d082a183c30b80110a66543486c848d08e606243938b3e83130fac5b7907920da3c4c82d8eb3201243ec4ef818885bb031416e4255a726138472740f181e2169412a495585262552413c7651c111d2629987490d36523c8a4848b25d11d263a485d48f2704fc33347498a6618543c980110e921d343d3418f83de063c4134fd1859202243064fcd80f6284a7bccf451b9131ee29d853918f5046e7fd913481ef046c07b4935926a234ca8a4f299d463a643958ea48dfb1bf48b84c139fe23de41858fd08287050c02446458ad21594609460b8f26165c39c860b0c8a27b47944fc9820e01049254fb7931e3eda151c4df05453f0e2469265091d2d1e5a3932e9f7f22dc0ee91f49703198c0868b809f7b0e3c2074fbb82aa13649504f9181a2188c3484f7d82aa1364a3d4f5d873a042a798c393251d3b76101807b09c61e241c994c325b911de069911508ee1f0a76cc147074d380e0e183ca9a730fe41fe8902870b17cc5be8a6b070a2d6a142c5df0509307e69c83ea93a71a844e94bf3a68e006a106c20d18ae081455e420d841a42425eec4d923c528ce3b38ff892a716544fc91428b8f16b42e348258dde19542ea45498a4a479a266c521094220942ab876b27890c361869384891718540be435d9c06454a17bc05b23490b9621884cc84fb113421f8ed881cb0d7412c406780ce03140e6853300ce031416281cd0a1608ac15e836d23c20394a0182c924a249540e8890f18ba39bc62d82f70a921704395827c81cb142c7e240a79e624032033c2c5057a0db41d480a706460a44033892d0592436c4e08a33212d019e15e80a706460a4411e83a9002212244b48067075212244b4911112a5029e1d48103057a0044164833d1eee4f1c14f804905ca0d5c1ac80f902121dd40fc81f3014e41745ee8f5d1f2215bc5f9848b0f46039476e4bf389124a2421b4a339466432a4a9ca5912a62fda546c5c3194d25a69cf8968950b2a14546820517e5072e311938a827b083c0e5813d0286307a05ec75b0179297e52f8fa2950b081c1068a849e57432c7be8f2a9eeb12dc2598f750a522a242be84a49f6f39c41b54993932647f43bc4fb5834e3c924d0c5d5230215b42ca9465239a1c9c4d04fb3a46a2fc260fcc1f03713ec63b3876d0e893eb69a0829e9f4f1c343ca87449efb3df47de4fa58f2a47ba2d8c5b108793e6e226844b1cd13e2e21b93fd0b6a07ca7bec9c5218933e63a08cf8878f1c3457141f3814e07cc2fa83c6968310e421b800b294127065c38b4113813dce2ef8f4c8aeb16fc36e456d8aea15b42e846c78e721cf43634e079c0e3ed2032c22700ca009a7aed40b1eb92efe0088bbe9edf4fd49ef4f5da7c23e427aacd011cbd3d362c486071fbe44a2680cfa506060c747524c07980e34046004e8b89f63a2a7a4ce6108a23eca7a2cd23057232949fe4f319ee63a1a78fd0251e623dbc869905100624a0a76ec6a3067a3b7425b46d18dda3c7a2c3c6d50da1160e2c385830b023f225eec0a717b92e8e4c585d4968f16fc5a34b418b8a170c5a04a33a03e433424f904a93eb425c75e826b1fd52706a278ba280a70434029427d916a22dc47988db29661b6212ac27d13ea080c5194067879207bc0f69109047e270412a80669e7b2d6491a8b5c9e6f45341ac9270955f472c93449f584fa27d455744ff89fe11aa782cf051e353cd680b80931e49365624f8e888d834a5c3604a079b2a4a9a4fac20b13e9275650389d49e0b38b41358f049dbb12cc293924324161292604cc0909aa302a74ec4170832428a552c3d71549390e5478d989baf2fc48c48c009ab704fc33b4d45925e01e45004c198ca605f2607c60f13f12956a378c188627303c52a8313061e3f0a5abcb5716c20f5c5ac4cf98c1e1cfc8ed497b83e225ea679d2ad06211fce19a87f296eb029c5ba4cd1832a424a317c78b23ad) (ReplayFast.packedGroup 6 0x23b60408e0289d7020427544ff840a3ef21acc0e71ef10ba63ca88ec83a71dc41ac405d80ba074a16ec36d05b9038607094b6832f065c17440a9815213fa557c12716e92a9e20d8e9c934b28b44d24573841615ca550d15518c927862cb89e086e7010c1b94a8388022c7a1e5c0810795175e2eb874a93ab00448f44319955e0c624dbc39b0215255610b891d8a42527a476c70b28551dde7df92b68edf31b42898b2088e311c45c48b6107be2baa381c38526ae35a47c046f382fa03ea30ac0f3224a2472300c6010f1a1e0c649460198b21dfc62e42fd9ed63d9422682fc8b0716644ac43ff88f24e1a1d9d323223218521b2c107091d00f601e924a869f0be41d542fda3b23952042c59527a2173464a906880af0d3c5414055810a34cc02a80571511018612182fd066a01740308a8883ef10ac58d93b280bf348c652805f1e8903ee4058492812f46bc11983648103040c99386590c6e03ec3b78769015e0a6414e82930e8a000c040809707664bfc17c88310ffe23348ec81f71c3e36fc38186011c350ece1fd83fd07f20ecc3798cf306722d5c72141f78b061ffc466844f19ca33048da88ec81f70a648ec937d03ee1ddc4aa8d3926fa0ffc3b991c307660fec1fc80c515b603ec5e1495587fe4df46d7800301f6113c661477787fe4df41fe83f906de36bc6b8804a87ff0ff41fc931307fe041c0258d3d018a000c2268cc31a720fec1fe83f906de113434e8adb19910ffe1ff83f90eee1bb48ec860d05951dde8ec81f707f234920fbc2fd04861ddc0fb83f90c1a2552381cd891c350b6638182d9250d212e01a9208835706ac043c039010e04e2305c59b0c16212a308c6112621254e7d98c00927724ec5c845078cb2354c283847f102b0ac431a430b9d6e0c2c74b47b58b1e1a3231dcfb51ec5185601993288a97342c7fe44dd89ba0e3c1ca8c3889bb2a9c1c88aa085cf0b9c36144b5a6960dba072c76b0eca21fc07243598eca0d644ea44038f3a0e747c943d5896a4284351863a81971aac20183d501962aaa201c0cb15450f6630e8da282d31e241c8939a8197100c1ec83a90196137473d878f0d560f540b4815306da26dc91893e3059228ba26ec4b52142100c24584b5214249ec31d43d987b2100c1b684dd137a39ea26ec63b096a428426e861524f5137631d84030736466c9e785c500fe152a1ecc63b07b2100c1cd919b09ba12d493c90a087b34f3c31d84030736466c1ec8a3100f23d6c2a5d1d90baa11562718ee6880712d485087b52336100c30a93e30a961154518807b0b7e4d5c2ea80891d65152e9e784b52142100c30a93e30f6a466c2df8393102a152a201c63b096a428435187b508060b247ad93cf26ae0b2403f85d5020e3aca40ac7b523361aac1ea89bb1a82090c9d98c3c8a971ed48cd87850d5607ec0b4854b1f7a215447994d288071ed48cd86ab0c764f3c9ab84030f12138c03f808907d204b40d38b231c55100e3da9357279e12d4850874b0a16466c31d83d914624f8c03c8ddb0a96314c9d982430806205445c919124f6315a3dac6ab01960f5425a90a10c761a743da8c3f29222f123dac0cb0f1e1aac0fd82a3117a216c7de93ce8d571aac5028a57166e2ca40aa84b521421ed459891dd1cf6135431d82c927c618ac02589b712a52cde25a90a10d5628143da8b3123ba39ec31d8a5705924f8c35e8e1106da0e6c58693cf02a649123dacb1d0d56281452b84b52142228493c8b2c8d572c745b7863b096a428400886ab0c2e183c60c87271c211aae58e87b5096a428431d86ab19311ed625a90a10c761a740088b732916209c3da8b3696e71e4434e86170c1e30645b947b58a1647141b6890f1cf51aae0748be927c6124c58e878d0d561ed45984be9963a12d4850908f16df1aac8cd49bb80fe08143c685c3280e3ef24a9c69d0022326470886f70c2a183c35d89528f6b1ed425a90a10c76295c9578169073620ce35f8e108f6b12d4850863b0d3a1e4452b84d9165249ec60c89248d573b7452b463b9fce18ec58983d315f918ee1ea83df17d10f6625a90a10c2a2c74065919b18660f645f8927b09b9152e0b48b1d18660f645f884b52142152c93d81690a96032c8cd86370d62240c58e8c3307b22fc425a90a11cf652342858f5b1ecd152e065919b08aa44e451844558a96032c9ab8455096a428430a8f5b163a2aac0fd919b27c61e142fd8c3303060af45e084890c46314431d853d01ae236446b88e111e645bc3f894bf23aa05a462982432765152e0658b1d18660f645f884b5214200441d490851f4a115606584dd2335032e58e8c3307b22fc425a90a100221a7422a8e7b01962bd48d491bd27c617ec28586170c1e1c9c7c385bd0a9620cc518454ba10a463c1ff90eb05f9115661984b521422c741ec8bf10d3a0fce7cc8bc518325242065c4b521421c2c62a85390eda2c74619818307e6080449e86ab18a6134455581550a9622c444f87b72422032c22c87b527c64f3c22a84270852121462849b786da49149e747b5896a4284385893d0d56314c2688b1d0402004461983d917e2152c45a87dd15560b243a68a31279e35a43da8fba8d5712d4850876b0f222c7461983d917e21a7400894bd15561d3497484df279e4f8c1b6839b00fe1e2c917816889bb1aac73d8787279e0b245188b1d0402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2344412808f005601c404381e3059204340da88350faa22ec09b83e300f601fc1638a10836b01c4043829b23b203542cc813305f22344412808f0056163c086830d07ba04e43ea88eb26221b340da85d283c717440dac5ad1a1104ce14c82f911a22094099808683570fd435888c283431cac27440d5853203520bbc071104a0a6c1d78297202d01364688071034e021c047802b104a0434111829b05f230f46608139202e0d043e9931b118242bc7fa841b012a01343d740d585f22344412808701aa04ce2c4808f005601c43958b3702da275424f82911e150356043807111a2023c412829b05f203546858f2d187a3c0206ac071011e234414d832306620cbc865816d05223c7a043c331010e0354038882511a20be414882992046207c797408791a2023c0b680d5010e01c4015882506620be414c810d1e4e069c09987d111924be467940d5810e0a6c19890ba810f023c8ec8331089a11cc5e190c080e30cc4038908d011e113484d4071811e2344412829b05f2035464a817700e2021c8418447210d021e17c88d123b2209404780d5053632540bb80710056500c84385ad02da078c93540718cc600ac08690e918722504043885f10c61c9441788d5135e0c349888417089e01c4a69951324c105de047829b2132113484540d58536035414c8f1c81ab234404780d502da068206ac17701aa067c2c4882511a2023c015810d05f247dc0f18da5105e26bc1a0802b021a088c0da89c30355078e08686cd0c2204da0dacf1508863c5a0d5c04501920cd404680a129962a9c7b087a483430a6478c417791a2023c41282f905323c646858f1a81ab03542ef90f70b12209433188d1011e088c17c8417089a22ec3e887d5089e1fe4475859f26221b34935909681ab162441288d1021a0be40438f15052e402a047c8d1104a476414d833105f20db417081ab1d8a332c6638c951d72035413d808f052e38b2047c039082e198c0868c3921d2250404387250e3a217c43181fb034220bc46a89af061a4c440a9923d0d62211c42488451076078c4638353011e176c12540d5a3b206ac75c82e106623b14468803905f2209433187ad082e0a6c64a8cc719960434111836d1d0e177c8948941010e217c431886103f6232441787f911aa23344d7830d0d1a4c440a983b9076e1c9435a81b52a2644cc9bc80d5189205da35ac6b50fd21f9441d88bf0b460d4a0d5c2e111a220948ec83310356266c17c86630e56365401c87b50e9223aa0d5c2e111a2209408691d906620cbc17c87b10356253414b8e2283573b54777858b03551ec617088d1104a04348ec833105f21ec476a858b052e38fc0d380868f630b8441282f90cc6162439587b111ca1a323d8c2e1104a476446882f9110e0a5c4738e2f0f622e0476548e78e56198c3da8c3911ce23349af8e33196235a4273911f1c690b8641291d9053623441988ef51d863b4c1708e931a4a22ec3e9886322510b86198829b23b23bd44688ed30b1e20946728ec3065e0be41d78c3d061a38f441a882f008a1f5447288bb2622067c36682e11dc602840648067859217540334d25834e0a5c71e4b819ad2234c76444e9875e13a24a6c72b0b1220948ec829b11a20be44a649d58062069c5c0499b91a2209417c82991c7e207c6924825a3b20c8c412833105363ca474c8d390a3a234417c8e9b1aa634f2412c3230662147469c829b1a6616646d48d710e5620946d7899b0b5a17444ea82c9142a01fc4fe4daf80f601f4699832306620a6c2cc8d391b52209428e872b1b5e16b44cd4daf93aa29d26d4c44d088e150481c4da58b3216b42e94d898cb251fa6b8c323206535a62798cb09a730a6c191904d05360c8c82091d905360c8c2268ea29a670c8c8ec829b1a664144751844f208134ce19183310a3a34cc39588d105f234e481f8d6918ca3c3a6b4d03f0a3a1cac14b8f73200534e619183310a3a34cc8ec88d105f234e474d8d3d1d3614743958d53852e3dcc7414d41838202842799319014a15dc7ba4d3d8e5631947144d3986460cc428e844f1a721b3c81e4d39889e0c8c198851d1a661cac46882f90ab623ac14c89e51e1934ce191903123b20c8c74c844f206913a6274830c91a7177404a90fd11a65482692c2911d2934761d7809d0509342e08692ca99e70a4480c494d929a2e040158ed3093e0a447444cc18cc6471a654c0311951324e6498f18995300ac01c8e2e992b16242c7908a99273cbc3958f2c98cb30e42b08f4c987b069c018810d0cc60ebc68e8138903f043401881a725f2207c09c4beb893e0b848574be98e5a3db2468c29b11a20cbc7b48f63089a47647294bc38b321502468c331065e0bf417c8bc30e5623445f48beb1873162434691bf21d12fae197829906620bf45e183231df6127c1488ef897d32fa45e18331065e0bf4148849f1e852fa619783231e8d234614c8331065e0bf45e1872b0b120c8c2b086631df6181c468886521d23d1a5e1d1d9065e3d5c1978e49171311347ac435b86b636420acc78b03060562573c4df15cd2dd631182ac84ef0df4122827696e71e149ed4b6f873645d259bc10d0cc638e2170c31f021a198c1704b2b8646438208ec103066903de08e80f719512c7e8d28d33028e13aa58dc80111aa200c01b83210cc2223c99541af835e2caa40ac5f11029) (ReplayFast.packedGroup 6 0x315c29d8c530a7231543cf84cc812f14dc62b853b18a614e462a81e1047e28c45558691012e316a11fc53d18a214dc2448c56812f1e6c2664019820e0064048c2c51f01006616285f305ba025c15e939f018a083c164836d00320b9c11f833701aa46bc94b81ed01220ca419584f6866f4d5c1b6934a85bb0b742f942e1870625ca16ec2dd012e0314164836d05c205a40a391e1067e0cdc3d1950906c2179a170c0c5053e0db40088761012e1b141b38e9105c10d9e10780c525710b8610782bd273e07b40c9940103e60b841b39273039a154c24646c5828e3dda2cec093012a277a04bc36d0592083c00880c50b3a025c9ab81690be5025e1b685990d8a0fac1198097047a0ca48d5915c8b3b03141b68e5726ae45d436281f50b391b168ba8f3920220ca4936459d8522083c1b68569047e167460f86c515c24ac43b44847931e1da2392c92f15062c2a2fbc2c9290a0b241c78377153506fe75c8e61059205f476980e9058a0af40818e2f053e212c1d08849037e0d545bf41bf81d20b240be8e611d72040c14f82c51da60af4717884b0742212473b8b7f057a0b240be8103053e03a47308eb9058a3b4c717884b0742212496080ab0bee0eac35f836d059a0f0c4eb8357037e3b4437686ef108e0e8c76a87450636069c9c4872b160d06fe2c680e904ca3b6c0cf81ad08e23b3c08481bf0f221c92424ce2f1da616341b68ec9109227143df83030636200c74d884726fe0d54856484b85f240ac4e289770ff6200c7648007105e1efc9608001075a069c725832506663a6c6668ed490933b2408a8e2e908f3aa474d83a31c952116149917f038902163278084906b2fdc13ec835089609f241ac835088e111476848359d8e429a412c657087102061048080903f195c67e460787f61c2c38e43d98b1a08ec3ff88cd0c0a0f6430348158022182a1dec18307792026329848f052a2eac1adc2c701f5000e001835a80cf000c03347e58006350207bc00301ed048e00181228a0f000c2834545800615122a5c0030a95182e001860a80ab000c02a4085800602123e9c0031f6d1f260018b58827b000c09e45b1800616c21aec00306b91ee600189a08d8f000c36347b580062022368c0030da11ec60018ba28f5f000c607437380060dca3d4c003134906e600181b8837f000c0df477980061f220cec00303391dd60018a888ee7000c4d54769800639c23a4c0031fb517be00185ee8e4b000c5d3471d800648ca35ac0032359150e00185428d4f000c6e2443b800610ea346c0031b2119ee00189ec8ce7000c4fc466d800626ca332c0031305198e00189788caf000c47145e78006179a324c003133918ee00186728c6b000c3364611800626622edc003132d169e0018990824b000c092459f800619ea274c0031319120e001898a88e7000c332441b8006262220cc003130d0ff6001898487f7000c3bc41f9800607e21fcc7eb094244721f7c05b0f5108062898201248245b41f740a38006028c14743d588423b421e0c203246d0926102824887732c541ee8a9315b50ede555807916f90e8e1d1811f064a074c1ea86ef07720edc208810905950ede1d183b7023e0c940e983d5102a1bbc1dc8483078225bc87143b780061bbc192898b20ca1c341db43c186ae0d549dc8774876f000c192811f03a606bc8328f3713250e8e0018325023e074c1fc83a306ae0edc1dc83fb0fae08cc94a83c307821de40fc84830c690fee0018649125626521dbc3251a9a195c20987d718820b2a1d1c325076e104c1d143f988220eaa1eac0030c92169a1dcc003050e0ac483243b7a1c606bc32487d6840f081c0fd8b2c817b37342df80bc875f0e4ca0b41ff83fe2aaa19ecc3f165a48f464743318b9e3e02197c6bd0fd50c8e23c8a8a844f166c11386710d4e15e439c873d10fd0c365768bac85c34b0455442db97e2300c5fd922b1441092e18f872b18c905de32780030e82165c0bb4223867a013419d421b809a47e20f8c9bf03e2111c21f8eb883e3420c2268eba83d73dec5c841e3800619344d041b5a3b239245c48f5682ef32bc16d943112f505a6350944c826f10040908137071e11c209bc121040a0b24582878d08020af4a2a847115da215c46d91d682432a441f18a4e810317140b4404b853e040c1654003a3b23384001804b01021da43b987a70dea45e40f581f1038a1dcc3b486f507fa0fe409089d306dd04861fd83f907aa3662025c1370007000c09091d90096113465d413787fa0fe402683a0824304840408003260e04dc659412187fa0fe40da931302ee000c9838cc9198636d44018865024106d60bb8003260e3324a778ce882ef000c09bc44d009504ce2c9803b204e200c43290e8810302bc04082990f7103566b6928a811f16bc78140878f1a086a038c0931095013e03e807f13ed013617c833111a20a6c412810d011e01c40438137009a069c1ee830d106a1f5448982991925013606a8133010e2344047802b104a0a6c02790a9216605b468f8177009a3c92027c299011e013c20c80d5026623440158825021a088c14d82f919560a4479a413781aa04cc043807111a2209414d832f05f20a6431d829109d2405a06ac13301aa166404388d1011e00ac41291d905360be42c781e3059204dc59b807b00fe284a09bc29b23b203542cc813305f2)) (q (ReplayFast.packedGroup 6 0x371c0038c1480ab02a402a824719ba040410d8443089e37941b38e0e8203337401780711c26110c2278de51c1e16b40528df3253211e40808e8b0cc5091e02a80a9048e113466a844b19c610fc669836788f2171c745848d0aaa195a123c44d00e2339c052803b044b0a6465e4055815203f402a421b80e2384c6978df300720292054c0310083010468140a588b644c421240419a1a11348ec8cb4806308fc1238589006200d48e79135010a218c4558515008237bc7008dff0896381432c80a50a42124c226810719b1029629e853918e610fc23c8de0808300c411f82470b12021402080a5015212a469540a9843a11e42548d29087e34ba052c0350b1244d443188ab0a2a219c402885f10d20294a768dbc808308fc1238031006a162489a886311561454433880510be21a447780a5047e091c01880410e56162404283971b71010601a8589226a219c40288ef10c622ac28a885f10d214e429b8041014a13cc644852d190902966ac8e0b00a6113466f40539f92041c8d38de7066e35d2020c589010a319418f8db880630d9c11f82470b1214e429d85371b8e00c46e5841d0cc253844488889111a20844358053091a11e46e183371ade010465889dd192e360c5ed85df26f2158c1508df680830d9c6e38053047e091c0188dcb091a11e423e94e1111622a428a8dd1076613ec233853b0a6e31f46e18dcb29c222244358bdb29aa0cdc6b782250cda07e4a65857d1baa01042248cce80a7091c11f80311b96538444588a90a2a374411f85390a5a1484644872b1b6d00c61b38dc7048e01c411f853b0062374439485151156233c99e8d8306c232c417484a1190500c61d983671b8e14e429d853709e600c42468c9708f2373c6e19297088a111c6158dd5199e1664083821b0926367c1638b9d06ee318a018c3671b8e35a46c18093048e177c279943f014a0ecc11f85890aa615546e786650952349c01880a908f2121c6e184451baa105c2c18d9300a635ba20bc6c1009a24942ea40a981521c7426181f887670d9c6e38247047e351c20b8dcb29c20ecc4484417872e374428a88ad07672014a768db6872f1d7429c81d503c21d4c29b84f3043a321424484871476321c92e8b8e86cf08fc123853d08be21e445585151ba22234a708dcb0952349c4698db686c314e429d85372a0231f219bc53d0a764ed216ec0950a7a14e4a6c8118848f01c46ec8071047e163c709844b010a38746fc843f048e37b2156d1d919cd091ea91844d19cd08d61488d82843b14f429c853b29e631c20f1cd8303b753ac6e341c5820e32d208cc5390a6e537205ac5390a6e3354a7b8cde810b3bf422e4071853608d414e823f052a01c467b8d0329e233fc3298337091e34343fd90ff29d610fc68384791a0901c611f836700e236dc329817d06c101c611f8235053a01c41b380330b220a54a76880310ca021405a8653091e124c0be833f02324dec16e41198aa6155418e85eb26a211e40e281191a4e10fc69441198a7214ec0d38aff099a2c0205ac23f06ce53b440188651b9e16449bd4085a9da1fec443808529c2538a042c12d29da200c44d87fb110e0a5429d853729c2046422680b5089610fc27286cd010a338c17b8dea823312a46e540b5a9da1fec44394e11002210446a88c9063a00cc2c881d503be078420b844d0896138c9868e9f0ab615840ed8093214a04641ee817324b602d20edc1e31b1504664648033043a1d740ed81d503be07840498283214a0f741eb80b501e61f1c3e1811922de1e94156824704c20e5a1b3cd471aaa11348ec8cbc84ff164458d4071853a08fc1d9829500e2351c681803305b901c614a865302fa09fc0388367035a53bca78427f9a1e09fc6ac43b3853a08fc329848f08f20ecc6e884f79bce10fc70543b38ca605f414a807106ce06b46818d05087e34321b3cdb71a860d864af8d9a80e30d846db8cff1afe163c03843618a7214dc3968519115a22ac4028863066e33c4a7f8d46866f0c74a7688311a0509fe019827f05bb360c6e38db705ba237213fd4ff10be108487f831d08ba36e211ac235053a0a6c1628295059203a42fd817d020e0cdc1b08367091a0ecc13f94650eaa00921d9c53721aa2b3c164875d03aa2dac5d08b831ba647fc4198b7686cf085ca4f935686c30a740748295066e0b2429b87b90dee2b3c48184891e0e20d219bc53d1b4235f469f83b319f508d614d82c5059205f411f829d01d20a541b08337020e08d219bcd7d1a7e33ec6cd8dad0126164418e9246846b17ac164875d0a7214dc11a827f0b7a48ec2ea946522921e448de86070e16122464f8acb266a318a13fc4f7197a09cc6ae4235853a0cdc11a827f199e110467143378bd60b2429c853724761754a3291490f2246f4303870b09122e7213fc367046b09fc11f853d0bce0c5c11a8803066e219468294ff1b85179e29e85e686c30b2429e83611a7e041c65e87b91aba09cc22485e7866e352a1b0c2c90f72041c1b08db11b3e113c662436185921ee41b084f784de09b4671436185921ee429e833706c20d9c6e1844f1bd50d9e22184491ba90d866678ce30882334a19bc4791e0e29b2194c79b12490b9e24687cf0aa610ea16ed12f29d508fe6ee823f089a385a11fd1d919d5025e3ae823f012e31620bac07b078248b40ba423f8a6e) (ReplayFast.packedGroup 6 0x52b4087411b8a6e14f463a853b18fa03d43ae875309e611e45ed8c252a2232340878c8b0b7e516446c8abd279623cc9db410f8a6e323429d8c7d17b63094003867d03aa4f2c17f82c7012d040602a8537165903d61b0803f09610186020875d0352069c6f380611ac9015601f810f039900fe07a8055007e001c29d8537095a12ac28085030ed607b43f58c7c81eb015429c85371909015601f812d0072001c29c84ad0956497c02a84870912025c07a8abb18f6321c891813f06f2308a07ac53b0c86140408a876318fe046c51c4055800e12b429e853b00aa045463840558a7a14e4639403f80aa04b400385390a6e12ac01f80f50256040423c84c709921dac0f685051909040602a8007095600fc09680f50256040209fc75d03aa077c8f2844b1b4504ae29e8539025611e46398115899a1d9408a412b898e2cec26440f580721d7429e853b01ea497c6388c7f18f6314c24492eb1472046c3b1879b26de3204a8180cb2665046e92f853b18a61d740ea81df03c2479ca8180cb157235942258174807f14ec29b811b0a7a14e401f84870f3e1334639403f8022001c25580550a7a14e429b8c75190a11ec23c80e108ca24643e4815d135a165c352803f1069046e63e853d0a76121c63840958b361cf4328861880c3110401c405b9ab20b746a740398082001c0308dd100b637542cb865912b235bc01c8dc708ba21f443a87c110d60cdc6e185ad28fe17346a385070066360c9c08db6807300e46e840718cb2001c2cb85cd0dda1ba437185ef13b100e632c80070b2e25646b7875d03aa07843a980111b6e06b401c8dd900e21cbc45388ad115621a43e08805119e0cdc00086051b8649742d6874f28fe351a01cc5970bd600e46bc86e90c7e1ce42ed405b80c2010404a8dd91b9e11446678dd1088a370c02d811b1b8e0b746af8d26823717ac23c83ff0646123423485b5099a04563b183f8812b01846e88041012a22ac0388db6812b010429e880110f2117c6e380951a8e1d3c1328d6f1b9e225c2228dc2812b233c2c080611ba236dc39795150469018602080070a7a14e40308dd9022a371c04a811b195e05f42ec8d9f08c621e46e7889902ee375436a80070a7614dc25684e502de349a08dc0610ca6376208ac0070e82166c6bc864d1baa046c667812b0382370a030c04100c20b2408a813f199e44840e2847b27dd0716164912109f204ac6e18007037637540e0c4451b9d06ee2cb8655083606862ed85d2827f046c32c8dd4825711e402d82e6822b18dc29e8dc708be177487f88cb0cb237542c0860280c30104030811506ca333a08ac12b1a8e046c6ea813f022a371a095c12b02363752095c12b1b8e04fe74587cf091a373c2aa8553088e176c3318dc28257160c6b7853d08be21d4435947f066e16b46e1411b88a2373a030c041000e14f46e784ad094e349c6e594db111621dc22f8dc708f2370c2238060822b14f422f90ff119621f440287c10eba07540f087530b1a1d3c08a925d1b55043e29c85370a523212080c53d0a6e31d207ac53b0a6e31f2064c525032a084c0e340a98b2e1502038c5390a6e06b4397851a80c347646674055895a001a022c669022e32da01cc5eb102a043a018c5e90835001e0038031007200bc2268071047e011470540318062340c11f80711bb2001c6e894d71b8e1ca403085390a6e02a428c819f250a0152054c23f00e237640188d03007222b440282990191015600384b6807301840088007006201c411f85390a6e00e46818dd91ba2333c39494d71b8e02848e487f31b86067c02a85191a4e229c4568869100a0cdc4778d6f234e351a02ac5390a6e067c0db81bd0a3213a445390ff110e04e4a7080f51b9500e602a80610022001c03880a91c32337c01c8d310532356401d80a51bea028494281b7037a04fc2cf403980e2001c70c8039014a37d405091c909ed02a602a80a902020a646aa410180e208fc01d8045808a384a054c071055a08fc28a80450896229c01d90ff08b610fc05482250532353ca918d4a81530a646ae4055847e0184003803100e234546878cb50a2a0154453803b10d243fc678845b1a0e469c67a83371a1a341422595231a210186030810300620712030c0070062018405440c9a30a351a022c58f0089018601780608153040c68140618206015611f858f006201c468a8d0f008b046c28a40078a7214ec29b80a900aa373c080812b1a4e001c07e8ccf02da011456584a1158d011629e8539091214845624007847e01546e7812b1a4e040403080711bb202a40038d47008a0a5c0648d831b6e0234050813917d61cac18f887d10f2364c41088d5050a156c1d686d31656367a003c06101520cd411f80551b9e04ac69380711bb214f429c832111de1fec40190ff0faa04e4a198ccf1226001c22884471baa370c2e38dc70bba118a09cc0a1013e078a095c4a9020308fc03880551bb202a46e5866129c2221c4728db710320a646a3406180aa08fc0388dd90b1202a429c81c31a4e36dc395831f00c2372c867911e80c3015411f80a91b6e070c69380711bb20c7c0cf81011b0606846c980c70182031400881bb03821f940958dc7004e53ac030865710ea35bc6e1886b066d040618f872b0a7a14e414b8d47006e44fc89387fb100620046e590ff0faa23546b481391032))) (q (q (ReplayFast.packedGroup 6 0x2b7c162880b140a0e7415d8a57161a40845794101858a281207fc0ff09c616fc3c294d30aea2c349248b330d06541457e40ff965a081c05e40fd94ae03de1ca8ade81eb0aec57940e3850e0672064c78909c60fa2061c5c10d9a18dc07485fb0baa022406180c900fa0b2c14d829d1d82038c1b683eb07220e546d389031cae468415982b504a6236447980f51de60cfc19c8dd30e5a0d7c49781b91dd903d636686370cfa166c2ac8aad03ee4f243d191e1125d038e07480890c6e175460c8eb2819303a431b86f2818703a431b80c30596122c1ad40c380fa03a404486370d9a17542e082bb02fa1c0c759409f8186122404f40c382060b1408485a9059251fc3b687670c361dc408385bd013e518c3d3806108fe3ec437a836d01c6030c10690c11f72342439589f30191038e3b8876705921db403086f506da16a4a318fb128fe041c5fc868f252e52b41d081ed05f23ee495c92bf0842405429a8933037e098c7f940c3859208347a780c318ae322c99a8abc81930c741ec8c5c818748048ac8c58813f0b2415e8f6e80c700548a340238cb2008c164808910690096257863b0afd008e32c87990592008c01280110de2348419984ad19b606f40db92df0cae123424083fd0981009600886bb013e018c19a40238cb21e6416480c300461dac35e86e5013e13140f48025096d008e16382930c96196407182c901860fbc3cc80110de21a8434f80230c4e032491c9402819300447e18e15086a0e8417684c0804719643cc86f10d420b1c07182c91c4e030c1f7801100463f0c06080c709020e8494d85cf0eea5092011c0232805030e6908d810c1902d6225845112a10296052844d08963bc2052d0b708a23b4a050cf9b1e91027e3b586bd0b61025683b8e56810b021427186ea810b2b0426b8ab880e3507c36f402d805a517a032c20b0f0e01e4270839524024adc92c875f03ba075c0b340618b2e176c2e8405ba1e24b42022c2a1022218b2002c005035500fe0029102807b00143f84039800a1eda018c005117d00ae57091bc804b1dd419a40078b2e18d42bc4005800a00942d680070b2e174432c8025804a00ac018844f1c1d00960158cdd004a001601580051bc900961f780248063373c015c02b089a00c401f8225004900c6022803f007a00c401580070a7614dc2c9803919c6165c0308cc502de19644ac805b197e1b343de94f509c9018601c8045007e001c4ab8ce2808b112c015403f804a0fbc01ec005007247646694039889a00ae0028dc3004a00ac1f78cce805700c40128007005611446ea85ad007e351c01c86ed1b3e0c54136829d0a0e00446ec8d8304721fec87f807103b500e6003865900b500c60188d270062009401c80c1004a027c05080070956311c17c832d1b96371c6c18d93084636da01cc03d000e12ac0308dcb05f20cb41998d931b3e00e40128043022e19a40228891106e0b7c1a180f700ca35ba030c3cb004900f601c802500220dca01cc0051b8500c60028025006234a401c803d0062113465c405b8b2e16b42e64031889a112c02d8039007600140128007002201846718cd30b5a02142e3936719aa0294673864f00aa2d8c0184085802a004490d806380c6005c02181b7037a1dca030cb1f0049016e01f805b089a32f202dc005004a03f401f82f71a95015640a87390835014e327804180221b5c018856f0b5641a404a873907f500c636b8597228600c42bc403982060092002c0050072014c6e540398072001c2538107084e1d740ea81e10ea614ec1b0821d00aa121c51c8c7f24ba2e3201fc299004900e601c8dcf088e333a01cc443087e3372002c0050072373a002c039000a222443583371ade00942238059199d001601c853d0a7214eca6d804509361264002855f085e21b443b8d27004a010c22380071b2604e401f8cce807310fc01c94db008a110c01280071a5e33746cb8043225a00fe19684eb01fd00e6444886b08860cdc0128cdd00b235ca012c041007200fc012808500b6018469794db088222244468e0f10d6218c19b90e91ae61cdc709405b804a0214003805b094e00e4029c43f1bfd0096012805308f2016c04bc7cf0aa615547458657087502166f2806180b60094290808480b7014c01f803900b634bc225843f089a34d469495231971016e0128061090e122402d4061807e0874258405b804a014c247847900aa009492f8097007e14ec63d8c7f019201845944055a4be025c29c81e10ea64a5c08a8abb184628ec1bc922680a7010402a80f508ba43fc42f887510d6030c01f8039137210fc22680531a3634a47e48cb880a70b7402d8053016903d60618055007e00e402085390a6e37d469581a90a2e22ac43189b9087e11346a78ddf1f9202d2061cdf300aa010422e8879115600fc0208e0b023234ba02ac0250a420154042c02500721d7429e853903aa07843a98c73090e12246438a3b089611348e84055808200e401a80071be602940428e130b0a05dc70740258a7214dc642853d0a6e31d429d8c7d1392040407a850b00aa001c33e875d0eb21d4c08d802508fe10c42539221224630fc6128527191e0f7439a8901120e210c46d833d077a09ec1678c010d4a1a5c35085790e1e32342fc94590186322a012c0f5000e129c08d853d0a6e31d429d8c7d0a120094242849303ea) (ReplayFast.packedGroup 6 0x25143c8809d0c2e183c245872725cd027634d80c3047e0e145438a6b03c62afc2e1879115561e34571874b05f61c342858abb15460f4c6c2885910a2215c427884311b6484490a9117013a4c8c2f2887d10424584141423f8f22030c34e823f15ea522c17d870d0a162aec551829706da0e6c02682ad0a66032a156ca6b1556078c55f8d8510b2214442b884f1086236c9089215222e116413d8ab7053e040c61a4297993208fe34e8791128a185c307848b12fd030e53581e3157e170c11f836d03c62afc0618ac1073a0b140278a9713ee0aec53d80d1101d030e14b82c501862ae435782ac8187078c55f82bb14f6188c11f86cd074e27dc0619249157a363c28582b391ea43b2156c1e3157e0aec53d82c50f0a0ab447b88db21850ab60f18abf13ee030c3c286cd047e0db471086d90cfa1d2c29689a2852f0b140f18abf13ee030c14b927b15790a5e4fb823f07320dec54b423f9016078ca3b849283c70b1c11f8abd1556078c5609357249d078e164823f0cb212340448aab0f32078c1b683851f021afc3508b7a83c72af44a2944f121e403c13e94bd0d7a1a7ca44843103c508fe16489f71556082411f8ac114d64d5c11b88590f960a5a11fc2c913ee2aac2438ab7055a1af435f8ab9152e10a411f8a6a855b0b242438ab7055a196455589f701a6013c01082b315863e1c54342b381a6082488a802121de2b0c42b8d49080e0f7c04042ad8cb20db42f08f8083c724dc0f192bc852f0b5c2438ab6850b188c10290f51b462164222944484cb02240278eb2849318041068abf157a2b0c4fb8aab14f60f8448a840c848f051c111423f81a601f41bb82d725ba1f0c3a891d2812f11e404b848c826f04dc5fa423999620a7a11acafb0e2e11ba112c5f10bea120a10ec287053d00be01789f31dfe398210dc209080e21643e59115114a2ec2103c6bf05c62bbc9f682bd011e465a0fec90306da12d20fbce110f221a743b585ab0fdd07a686d806883c71c3c9b841658a2605920f0c78312123e3a013c57d004e199c21984cf0909077e72b8fce83af08b473a836d1fc2077c32c81d683bf09b47628317206d076e0e68e230101075e2d785970ba107561168e750d123a9a0e3d17506dd068639f873b038e07542ca81a083ab071c034905f0c2e183c008873f0e7614b4246847f0a86436a0e3c01119f21cfc39d85db0b2a00443a08de90f5d05960eb8165269107163b2876b0ee24ac4324402b8d3600aa034c06923b23aba082c10d0c2501a60348eaf20c218340828443089e419ca3e90728383158434341bf87721c9456d41bb861639720dccaab157e27dc4a48ab683572aac5618923157506a65558ac3105a2aea08ac5210229013e0278fcd14d5067687285da82fb1e4417d4177959213445684175a99e53420b3cc0317e22fcc5d74161972a29ac76e8b7c82bb0bbc95282f2827f4e7c733413986360c7417e412b836a1cac5f4411b809a45da08cc4cb098e058467e411789ea13f440f84c68223082c30a410f9ea2043c2268f528083010434a8b62821f4764723410184224a4a07fc245120a1d6c1a940078dc617bc003402f806a00bc01d8e2481fb29545b540f7a4ca020207ac155040601ec23b4081821e03f458e8081165a03dca274081821e04041648a0515be03d407f8b290d5e171403e8081163a0b0c5798111164e10a44404111890e0402087c0ff1652135c07a410181fe2ca407a810109b6295a080c0f515be2cbc07f8b29020228146ed8a5682032cbc07b80f501fe2ca435786cd15be459471088fb10b6045c07b90f514ad03de52b80f701e903fe07a80fd163a295c07f82c91dba281207fc0f5165e16fc07e8b1d14ae0e4c0878b0d0d92058c3668adf0baa01fc4dd82431b0e47643558ec081fb040407a80fd01d203d452b84e300f6044459780ff11f21f843e58adf2542077493a411181ea295c2718adf0112171432c8ee6821f295c07a86b109c60e040888b2f0b7e44e47108a0511f6216c87a8b1d021e03d41c08111165e138c35885bf1c4223c441c916f122e2b7a088c0f502321e24088411981ea0b2450291130b8a2b7a08bc2c51639043e1608af281eb045c08d810115be043c2a38a57040e0464597878b25a248fc07a411b963a045c52b810f289e0e3c56f4119858e045c58e82c9140a043c15f8adf15e601f436d4117821e137c52b410f96622cb452b810f0592281403d81191666121c59380d315be045c58e8783071e4b7208bc487164e0b245028a5700f6080c88a87c710de045c2de8bdd16522b7c3e1916f05862bcc7ae86251619045e1648a05090e2c9c52b807b040644543e1916f01a604645998117163a0b0c2f18af3161a189456f411794ae1e0c96e836d022d046652b82c9140a01ec101879b12ca14b492f8487164e44543e387dd0232193c2e485cb0e9a191c0dd87428233295c08c84d903fa2ca208ccb1d14ae0b24502807b04922c3435f864b01121bec3558ebc821f2cc45968a57165e043c56f8119140a01e45978b1d0f1a13fc42b88db10a2210c42a8811071e08144b189670b860b444dd89a704f22bcc98086410c7a0bac2768243164e329406680cf0b1a00dc05d87bb050e31243d28b130d560b6208cc10f163a1e3452b84ff10ae236c88b8489164d045e1bc85e1161904461638b1c821f)) (q (ReplayFast.packedGroup 6 0x9249b98aa3077e07640c5818701e600a405d8a6b24fa1eea03bc08700122af449b81950a16543203ac087158601b4390872f00122af449b81950a1654340448aab00122af48fd8851108621643e5805904f6021c56181e3157e27dc078891503b201d453d406d80b202245558009157a021c56181e3157e01b44fb809d07ae01dc55180af050e0d2c53d409d8012078c03689f7010e2b0c55e893701122aac55f877f018501d61df9373154501b60448aab00122af40438ac3013a47ec42b88db10a623a449b820d03c62afc3bf91ff22b218f43ab85bd0e6619f436780ac80b3002455e808700b201b410780750a16498c49b407580ea01b2042c01914d501b60368009011208345558abd010e2b0c0f18abf13ee031c8dc91df121e0f843118a8714f602147c040c78012078c4fb806d00b202245558abd157e021c561877f126e01dc061d1fb2936456442988570eae23a446d87330c7a19f436785bd015b2b0448f8bf880ef021c561850b01122aac1f08a2d150d01b60448aab0012083455e81e3157e021c561806d156e188403b89f701a602b439791fb10b21f2c0279114815b0024044820d15562af40f18abf121e36cc414827314d501de0048087158601640448aab157a251403b81ef01b2036c3b08a8707c248d42858c431b1901de10781e3001201b455b8087157e01640448aab157a251415e8a7b14d6455c00c8a9722aa243c42c850b126e220c0ca847503f21164650406d810e2b0c02c80891556002455e894500da01dc28589370e5e06548ac85451b1a05145fc89ad08ce02b203bc06d00eb02245558009157a29ac00c890e80db021c56180891556002455e806d07c20f5c3978a871546243c0c983c905c63e02036c00903c627dc0438ac3157e17f402c819f011208345558abd0efe250c4a391fb2372215442c8851122a142c49b872110221f2c4218a7b26e63294551824314d628b4543838500ee030c079807500da2f8c1dd83bf0226062c3d540c383b203ac1df827500662f8a03bd21901de076406780cd00ee0efc96c828305a6184a02cc0891556002455e81e3157e021c561877f1286251c05780590bfa03144fb80c3018e47ec90e91b9243221644288a7b126e1c840ec80cf019a1f2c4218ca526e603bc6ad8aa300ee06d41df92d9020a0a0a063c0af00b2021c56181e3018a030c060808915560f841eb8a871546064c69d828d079211bc1718c34818727dc0448009157a021c56181e3157e2adc0dc926f0e5e37c202cc0af001202241068aab157a078c55f8059156e188489b91ff013a27da02cc0af00122af40f18abf00b229ec1a580c513ed01660818009194a039c0448aab157a251406080c71ab6016428587750662243a02cc29d01862a1c02c8009011208345558abd010e2b0c55d89370dfe243c20f836d0cfa2c8a02ccca500b229ac0f189f701122aac0438ac3157e0a649b98aa307ae0ec47618fab24ee215a061c00903c627dc0448aab157a2afc0438ac30efe0f848fd949b10a61d5c474911b0e6502261628009157a27dc10580c2810b021c56183d707c62a8c040803183260b8c4864009833600c49ab80310012066c3cd838512b63e02018c0090062066c555808525c2021c561808107c602245f7400983362aac01889f703c62afc1b6932f10ae236c04280e10012468453540e183362aac0438ac325c202041f181e3157e1d6c0708d648013066c1b6808525c2020401881e3157e04ac543800901c3170c535400983362aac1b6803113ee078c55f932f10aa2044535804f04f208bc0cd8aab006227dc0f18abf243e2adc0438ac3010a4b8404083e304122fcc53d80e71aca187c30d87570bfe17f43bf806f0f361b349978851108621643f68855107621bc42d85471286251c96e84ed019a0024433889d0fee43a4340845708a635840d584e5084e12ec28580e1090a19aca4f82cd05aa07945518287046900260438ac31286251c410800926f2055c097923d152e144455186bf229a2aea037c06f019e4b72095caab010e2b0c1f186cd13ee078c55f836d265e215441d881104121dfc350839b009a4764535804f152e170c96e89cb09da09e40ee824301660d4498683d0810b00c44fb81e3157e066c555932f10ae236c42c87ed10aa23cc0438ac30efe250c4a38ac10b7e2d1ca2c863d010a1d6c30f861d0bf617fc08a86d90efa2aec33f872b0e522a1c3fc87f50fa204ac0d4855d036602cc447412b810204d429781470255066e3d0819b229e02020cdc03113ee5324061c1e3157e021c561877f057629aca548a7a806300c41628aaa8063078c55f8489156e1884200809d006202049708ac128b2238442d9357081100c604e83f10802078c55f8489156e18840438ac30efe07fc8c98d6510a216f42df8ac10f3625548f78abb0a161bfc0f080310cfa1aa4378409d810e2b0c1f083d707c62a1c5518081028e08aa043c0870d46066a043c23f018602749ab8aab0e96142c043890f1579021e0cd823f0e96142c061809d26ae078c55f8aab0f1a35241748fa701022aec55180cb010e102c428812d10864544111423f891608fa0cdc0c303c62afc04e93570756066c04081ff14d62b042e080bd0baa2af493c8264847f030c55581e3157e02749ab819b0102021c42b88db158229ac2fd9104813b) (ReplayFast.packedGroup 6 0xa1403440c782e2445c5e4409f8bc21afc03092e480930af410b82c50912070c0638129013e120c02483a121da4a5c4b483c5103d012610b81c3293e0b24094896f018e1af42448119013e120c08b856d2302255c60c804d0736242c10b81030952041c02484890f9e0af438c8ced0d660664111829f0dc22abc2d341298386085ca4f80c7058a539c25391232659031e10b81c3293e1e6c0638129013e120c27a80f90cc904a6244821703861e6ca4f80c7038e184441281290a55031e0e480c7038d072606381c30f36306415e8103042e12243088825087245c47c5800b1f59031e2de8957096604b40e192e123ba085ca4f850b06da0af41628489059200243008081018e072462c915b18fe13649d641c9851619046d188d916fa314c3ee8f7c83870b141d583a9057a12240e1832512d20b242ea81c7820e20d20e1c489020e0b1415e83ab07520b242ea81c3064e25a441a41c3858a041c60c8067075502a6a8580a9065106fe060880a837b302454841b98b1a08ea0dbc3550822104c7d741a9a3b2287a02ac055042a0d6a02ac39f073a0154030825b058a0e7c02a80610f3a104416381a92302004425b81b7037220fa0dbc4b7096646048ec8c190d9a00440ba81b70373166408d947f2902003c2ed86d10ef207b41e48b71092506de703829f263206dc0dc802d1cbe39ac72d849f1cb100b6016823a83730bf47628ed516aa39b20dbc7fb1002232446a81b71dea3b1428e8e951a3a3b920dbd3111e52156a0d4c2c523b20e7c60c805500c21b341488293107e3bdc0ba819d1cbe39ac7368e611c4a092c720419d8842217202ac0550351063ea3a928c80ab06dc1cf88ed033a018460c91d9073e16f432c82c505760a7c1d1805502ea37042268a0680ab00bc20186cd0372063c02a8a27141a289450e8a1713e21dfc3118277102e19020dccd011eaa3a649868ec4836f196492f8be6835703049ea41a99016085432c849280b301645c9419d80c21e740088599118a19648c0897e831f2f7c6018b5b175e408400441118222063c17e831d1c81063e18d831f1cd904460da83d10642397a07dcb93168628342788b5c817f0a244da40618f4e1964020c95700820b1407d40458c4603440884041808a0b2c08380410b2e17442d686a106de255c50f40418d421b8c4ab859712b20da40ad815f03ce3ce48ec86e900c24f4c02289e10e1a0f0c8b482cb017e01048bc822b247206a2020c041053d011637189570b2e063c02289591e720da40fa82b9050e0672022c045056a3c8a0d4c0c3001106860b68008831f165c15e8959031e05fc247418f92ae165c4ac818f033b1a844f0418fa3b20aec2cb82bd12b206744ab91d9031d06762cb85d10b5a1ba4043869d033a07c40df85490925066e4ab818e832b01341d54191a21e3a120c7c0a9143d062e04b8a1e83130fac0f441878ae215dc2b486731a6d02de06880b682ef05dc26f89d080ab01549248a2280ab151c249402b8f2200aca3194650d76015437a402b802233e4015417f850e32920b8c5c311f90106327804082d745bc41c80fe8203084408080c10c61053635c857b0ad215c4912847328ca05c207ec00b002a094438240eb81d61bdc5ca40c382d62c92031c2c505921d5415e842701fa29c45c28b53040a018c24482171e0e2e645b680d72446221442d803d02fe20943318ca320d22e540c4853f28c2030a031c2c9057a03f45c28a71273e2e8426f878f069a22d444a8063274a01a2031c2c914e21d5421393b31736055425f93bf0d522e540318b3f20d210f207ec2bd0bf6002407e8b49029a2b9c5c1414d801212240a68f0716c903f62fd82bd05921d5407e414d85921d542fd8489169a11845ca8ca30f3610dc63386110e7241a207ec427058a0024102939f01fa12245a68f0703fa47c207ec009029a08145a88623176a47c45678a6f01fa1afc8e18aef16ed053610284df0546228482b944f289622d45ca83790eb622545a291752766053425f8b4e81fb514c4a7862328a6238442d88df11721e341a6822121ea03f42448b6882fb0b2456641578e8a06843a341458f2e3e0a04cc3910b824c94207875b013104f6108819528e603040e4413789c63cc209ac90525020aaa097c6bf0d420e6c972412b92060ea40344113838e0faa060c1030226030416389da8183070c060925f225503060898ed9036e06f40608043092200442e781f90022010c3c9411383864b7c0118492820b306414f40f585762eba078ca591cc60c3c7f140eba102317c03440e780f60f044388456815b0e3c05640e187ca2482032c5c100c9036e26c80f481b31e14861400383da000a067c38f137502260f68088819b1a6c0be40638016018a016c03b0059031e0fd81fe818708141d740bb8cf61b1a056c20505d502762008aa0811306440c7408786da307a042c13d271101de050834480eb08a43da406d861a415c09b405980fe27ea014c781275d00260048abd010e00a495e808915562b0c20280808053021c5618089155601b402c83d715460a1c53d80290012083455e81e3157e250c4a3890f230e15cc04289f680db00a40448aab001248d455e4029810e2b0c0048abd126e142c02c827b033e02241068aab03c6250c4a3806d0e5e1c848fd885910a21f2c4218075015e28b4543807713ee)))) (q (q (q (ReplayFast.packedGroup 6 0x10425b80630a6a08ac02482c5020e002418c80c280db0124162808306de043c03480f9021212cc09282bd02060064083806d033e30ec2bb884503420222041c0f9021212cc09282bd0206042c0368bff18763544361406d896e142c03182c5009201040488069021e020c7c2806d2472271c6eb4091858a01241c24083a40601a2031c0490106018c6a6408380c60272033c04121b5018e34d82c50092018c1f5806700c60db462640678122018e00c948f058a006402480410106018c1e383ab1cde01a2031c083058a01049fb80630032012416480090102032c62c8067017a142c49e94b518b5020e031801929761d2a038c46908d6159c1204067921e254c62c81591865018e162804100ce006402482c90012315c6008c8b010243d41ef88590fda018c3a5406d8012035c60040678032523a031c50b1802002404081310366149c642404b812e20d200cc0190b2a0a5460c8049020e0b2449a896f12b20b140258113010e07b40f381f50ed20184a4883ce80970b2400c8755020e306450f401980320a6c08182951832041c07480631ace2de473180f10105006615e804b00920a6c1628c190bf6010408382c91cae3f84a7c806707d6006486a86bf04fa03c49fb8b3f00d9019e14d8c19020e019a025c04905360b1460c810706de012c033ce5729f23f8a025cc190092041c1b780631fc5012603886a300e2026460c8103009a0a7c16280490e96142c413836d0c56012c020810705920374a7d80671f8a519c065870d233a2bd41d4406781323064081807102120044315818701f20b243d8870d0baa0e6c09186cd058a041c026802f0e96142c1b6804b05f201047e28009019601fc0ce8e5e8093040c038809918321d2c02680970092033411c4049808202641628c19009a0db417c8107138626c403393ff064a012204cc09900e20276a3b82c90baa1c0c02089a300d10266038814d03ee1974038c04b010201c45cb81050a26101403882c516f901c615e81050096010416481290f1603140a182c527ee01c404e890f10ae236c0b288a10132441406c872914fd0596020929c80e31e2c02093f71c9a153c45a88b711e6236c0b7804118b613842e080710eb62dca0a1c0c5020a012c16281431c9a012c0828129018a0b140a1804127ee1e2c083854f116e236c0b78f71072a29f4637816502e213720b7ca7901b22aca0a1c391071e40ec4e69234818b041402580c502de0e3c0a18a7f242629320a1c0c502de0e3c094836d0096010416293f7020a188c95e81431b6505be062804b00820b149fb8129020a041c0b78191037230cc0408165001106460b780c5058a04a4082804b032206e61a48ab4832301049fb8e4d02e3188c1d6878b0a9e36cc458826922de227c5ba91d50552076413d887b1a76481462a416f818a0db40258041058a4fdc0948105020e2bc45e38a7906fa2edc0b282071779059692088b311d21f9c28983dd082a0804380854d0e6246542ff80af19522c3a062c04b058a04140948165018a1e2c02093f70a9e22dc46d88b50fba243c3178a79258a2eda062c0c500824fdc0b841658096010416293f7025204140b2816f02e305f455a817114fd05f61a484df298e2f1a0b7c04b0189059608281290f16012c02082c527ee153c45e885b116e236ca2a81650c5e29e20b2c1050736137c0344129820a012c02082c902de0b149fb81d10372153c45a87dd025206444878f7d258a31844db8c1a82530414164816f058a0744025804127ee06e42a788b30fce0db42fb81c318da2ac4590812909be071c0b28c1d025a1a8419d82cd05c605f20e3c6bf05922c5c9f682e30ec636ea0e1c2c9246a0e3c57441b985921dbc0dc838f22c629720dcc9bd032105f658b81d10aa245644588c6d164230dc421920c82df0b1416485d5008205f4082883d0096041c14081910372070c6358b870252095492c8eb302de19f409680668387499c4508b3c837331b44508ca683230b2452e8ad524ce2ac2082c2c5020905be60c91cd1d650416082804118ad041602081051721050e2de934a820b0414025804127ee00241c78171057a2f32082c0410592322a062c5130101022675a8ea9032238aa042c2f91d663bc471d8ee1009a2714734404b809603140a381cd0a1608ac16282bd00820b240048533054a49549288019121e0d245e0404b818a051c808822b009602240628107028e06d4654822b057a067c17c80e9028600640b7804d020a4b04042416fa0b63a9c2279054810b510c52980851f51050e0628041058a051c0e6850b036a00247a7816f1f8902260628147202208ac08382c50082306414d804b1fc205a4790408580021efc40181b913d23e8a025c2c92302041c0628143058a083c15e808501460224a3f9463009504160268104828708f40a141a989ce2b94286850f15d504a61648f9e8233134c64e8a72822f002406bc1310101031e0208bf88093010416480e9053e0af44e08b7f1e55010602482c500823e049ab85e100920b147c082c9013e1752054c5bf0b862e52020c049057a0b142448107059200240638c5916fa314403f85c31d66175405480411d560ca4a0c40c7840a031c5c98bcf18ee01fc06b8c6918fe045c41588832446109c0d44117a3aa38c412193b3184d031e10290f510ae236c0638b8b1696) (ReplayFast.packedGroup 6 0x500c03b849d027e22bc0d6831d1dba293a0a6c1a90386023460c85e1039205343838bc4829b06a404680830432194c0dd814c839319c495182270ade0532041c1a90106071e60c87a122d1020e0d4808d06be194c485906916c6020c02e8846810706a448581c32472020a0e1cc19013e25720ddc253027906ce18981b3180906e64e792d083672c642c390d10da6431a0d4c653012106863378715220d067617782f1002e33ba053c38b0b822dcc3ad877c80330064053409d80320272001c0190005018e00c806280b3006402c40fb803203ea0bac01902e9009e00c8b088023004401340078022001a0c8c01903d5063e00884c0831300447f7418780320b6a0bec0191f1905de008854a82e3004437e416f803235120b6c0190bd9059e00c8c3482cb006494241638032280a027c019009d056600c8a0082af00442a1414f803227ba0a6c0111035050e00c94c8827f00644ff413d80320b2a099c019144d04c600c8a0a8253006450941258032283a091c0191435044e00c8a18822300644fe410980322912083c019146d041600c8a288207006451e40f980322902078c019147103ae00c8a2081d3006450a40e5803228aa06ec0191495036600c8a4681af006452440d5803228fa066c019145d031e00c8a30818b006452140c38a5204f205fc1a9173e14345ce40bd9f4209c483f40419cae018405e8eb7008239b205ecfe5031d028e00c80a28087010c03a8ebd08963ae2021ceb90086018476287a7017a397c06180bf1d4d030e71680611d8a02f472f803b00aa1b3400c8c19260a3b0c099930d053e108474c82af07460442021c0611d8a02f472f803b0f4e1b3405f8ea7261a3a6421082f9064206d40608043261102fe0eb8317127d02f632c85d500aa00642c1848f014f0a445d540a38182336a04ecc19053e000e15780e505960e642088413056e16cc001401380221c2434c801326b216ec246409987060e1c5ca40978eee4e4a048c0190925023e00c848e811b306400c880881130f3c1e4832b15c1021e2278075a3b201d2041d1d9280501d68448ec1089a425a036c79502ad000e00181f303f1019e00887390e7a176c009860a80c7288410d8bf08097007400680be8093053c0a887b28083098474040198032020c0818cd080330af4162804900da010483b93b306de02340368049058a0af4020907727660dbc0348083033e012c03081090206018c00c810701d2025414891792382019c044810f02da015a020c06d0106067c0258061021203e408182c5003201240208107106a53e403a81890d261da404380692406395c3658291089a022203ac22b032615aa036c2c500920db4041804b00c20af4084810300c6041c0468075011e12b4115831900d9023e0e6863122f20c6409f8ebe80eb0b1402483a10756020c0258109020600642858693039a3f1c3d4917900ea39ca046c063058a010449d8fc4810701241628063247201b60258061020e500a033cf3f1f963c1466b8093014d012e15e82c500320124036808300ce0eac1d091710d7e024404681ed02c60d5c1e68099009639cc62389e3012d012e0418019020e0b140248067075601b41d086bf01220234025808f0206010486e850b01323e747e24099858a012403383a100da0eac35f8091011a058c0f6917b0aca025a046c10901f20dac0468d57131e1c42048d4f9020e020c41a404b858a012403383ab07421afc0419171021203e403683fd057a012c8bd8291233215942b492b10fa643b40f680968097012c162804900ce0e840418019075629a43bd808f00da04b415e810901f2040c0488041172229ac49c8b8c812f020c08481070d4e20d2046c2bd021203e40818019009207e41b589d71ce64a542bb80a28097012c162804900ce0e840418107075629a43bd86bf22e2023c08480f900da0ff40968063008210b48bd8291233227d42b492b10fa62e941ba80568097004400c8107058a012403383a101060af408480f90206018c020804b01220234a334091925a058c87689d703f102360bb872b0939012e08382c50092019c1d583a10d7e020c08480f900da0ff4081917b0522011c8cc85690fa64374025837e80cf01241628083011e042407c806d07fa0af408180190082041c07480690dee019c83b80911f9e077c3658267052249b48cc8cd70ace3344046846f0b39024675a907d1f8203aa033c0830dee0124162808f00ce01a2047c36d0dee0faa041c2bd058a012416485d5010602441b6836f010e1afc047409181060124036917d057a0b140838091125a0e84034901b012e3e5c22681ba812f012415e82c50592025c04c872b15ed026615e8063058a012402082c916c22a44605817d1819025e02482c500822a142de82bd0592059a048c08305921754366810702060124036917d005e0af416280c700d20e843738fd9133e43049868fb881070b244b7804900da45f408480f90206006408391bb0ed2275c0fc816306ae1d2450f8109009201b48be810300320b244b780f90ed2275c8dd81f902c61d2415e80d5058a01040838fb9010639e4860831716b5020e86a8f8505c2480a036c083057a0b14024806d074224b41b684b70a16010406383051ebd020e162804900da0e8425b84b3021203e4031804121c20d5c11590c903f101b6259806d0942)) (q (ReplayFast.packedGroup 6 0x8c30686530c6e013c02d848713463b3477482991cca00ec163829307563a3c17c902880b7183401182c7009e06541d582f9106a01dc05d85b91fda02d41ea4047808609c403a403588e23cf2014d44f0321007e548813300f22d82000cea900023ad414d80011d6a03242108e5c8003000475b802922f2016a000c0691c5600d40358eb1084a218446688631156235443387c10052016c023801f0b1617ec7ca8911097244342b086371d5a1eb4342804301560be418386cd035a3a5c2df80010a3e047c7598a090b061f5c354870505e501ae03580698532016e02d8e5d14b63adc4dc8867100a01a2035c18b1d5a17740148e2b095a43a475b8861119a43f40214069a27e010a014c06900520a64034c10f1cba3aa402d93ab1d6d016e0cd8eb31d52112c03440298522007e7428e2b1d5200d42c590e910c212f4021401d8cb2160a008d3dd0225001e00480c716fa01e4101801118a600a48ec80db18a2007c62d802b00b6316430094a91782001c69192e100e5001e063801118a6016c62c8b7d0b8613648ec80791dce031c0088c5301b63144101805b18b22df400f8c5b00561804a548bc11b9200a4970805b2302031c0088c5301b631441018c5916fa007c62d802b0c0252a45e0863300521e6c8ec807900e6090c2d7800700d6020c35f914d08de003400e941d02960d72041c01118a605540638c171f021adc041406b818e2df403c91d900d5020e76b8fba80e705fc035c0cb0085016e06380290022314c06d8072803f031c0088c5301b631445be80291bb6121c62c4011801201ac62c801118b64d5c02d4011a3b2031c5be807d003e004401580430196367491c406ba3b2031c5be807d003e0044014806b252e00ac2438f07073648e4021406b8052031c5be8c5b00d601ce2438c5080d7171400484e326ae01f406983c1024e039c3e388fb0fba204436e8a35275609e200fc02925c2007a02dc13f018d007e62d80290012031c9328c5926ae04fa008cc170052031c5be81150012020c7c0820302a601cc008801f00722f0402d87c31606210c62e8c55010201ac13d8287247a30ca02dc0c7182e2df40418f810012080c0a980391782016c04988a30fd2031c0148c1716fa045462a80831f020024039801118ba44e462d92e1010203842778bf1092a1a8425940938052305c5be80831f02002400f80730022024c5818080812700245be8f81018e305c0a987dd23da020c04981a723b2010a02dc2bf18b100e606880f3005b1f1c3e1883b22de03fa00fc0af00e6317400480830052045462a8b7d01261f1c3e287cb11e61f9c46f801f00b62fc200fc029022a020c0638009040602bc04987c3182e2df47c080730022054c62a83f5003e31440698039030a06340408c33042614bc949401f85f200245be8f81018e305c0a98029022a020c10180af01261f1c3ee91ed02f61f2c46f87c3113e2044039801118ba31548ec8487003e316462d91a10b864b8435085ff04f20204210802d09de09fc76a409381de031a035c185182e0fd4063889f0072481c069845921563142008cc5d02a6031c1018029022a0fd409681730fb21f6c3ef916f10721f9c87780ff1782004403580af17e203b40a381d901022b5c0d84073801200ac62d84e3025500460638203025a05cc3ec889f0052045462a8c5d00d62fc40a381490282020456b80df030a46342779207007230cc24a845901a606640088c5080d71f8447c87df11b61f6c3f38029022a315402dc0e1010249949708c59014e316a014c009018e315c10580830052316c9ab80968053020c00480c718ae082c0158c5d005222dc87780f301a22f0415f80908093188c06883f704164ef40dc905709e2016c45888bd00d601cc8b7918b120a177c049803d013604d4493403d807a00e41268049101904d60688183030204d209fc5bf0f0a138c09388e111f62be2093c7cd0fc60f040ee92a080b301f402c4111809e010a015c69b00562b8c3838709022205c404841118d360fca015cc190ca600aa07dc9eb1f45032617c805281770584094408d87260322041c3b7018d001e374800680db044403e8a7480b7016c2d24053835201b402986531832020c97286bb28c5020e4ae806d853601b4046805318321bdc3298083027e47644f3838d16be03ea041c08d010501b614d8c1900a601b47c4408da3b20a6c0298c190dee01b432982bb052a3e245af86f7106a017c2158a8f00d24514831405380a6019e09f81a880a7014c307859b1832019c0bb81a90ca6023c03687410e7a155c0f38363011a2a3c439408d8e721cf42cd847f02ae02ea029c6531a26166c3298c1903522d8c6bc92ef00a6328c0418359011d020e329813c80db0a6c036814d0106023417981270ae225b2093c083011a503460c82f30ad2194c0a689590dee049c0a68083011a0bcc33a85690ae20bbc0e786c10996097c0f682af177d0536041808d05e615c4a06865318320534a3186f6829b01b4041808d05e615c460c91d92362077c1b8806880db020c04682f3281a19e409f8c190cea4b945478653183201b45b14127951e07a2046c08d024e005c0418653033a097412b90bd20d104fe10c81c6810706a460c81c30bc2020c10c8213011a07248ec82950ca605345b1829d24160bd469d813f0aaa06ca09fcad71672) (ReplayFast.packedGroup 6 0x8c02d80f101ba0aec5ec80d124ea1f1c3e1881122de09e48c5822d063a0c6c181827b1de63944750829f24e606fc1f34023a3b2010c1d5801b07ca0f6c02f80a901ce008c055405f80360f941d587a104320e9c012805323b21e9c778872b0e5e3bcc77684a70a5e1484049912300be0382071c01b005e0094006807f01522e5407180070012138c03d893101d1038e03f8b95001a030c00d802f004a0aec00484e300f604c407486830395030e017836d10160faa03fc07f001100360068102817f0a1c05f407d80fa03ba059c15b02be063c808405f81c6017a058ccad0169025e4b580b480b31b3402c408986723e2400d4073828e006a038c31503690196111801a80af01549a540458b8639a201ec311067e006a011c52f0201007e0c98089053d006e03880eb003e006c5f88011012e03d200dcb5b00e203ac00d8c051dba002200dd1d902ea03ac011932f10b21f2c428916f10ae236c00d801f0f3610045d7800901ee033c121914f00e5008e1b6801f0802027c54a401f81d6008c05a80b1007a2a4402b80d100e230045b0801f00ca408402281b9180a2f942de879d073a03ca058c0570046300410580710f1606a40158c05016248fc032882323224b44540850b05663d2a058c071180225d44b88a6509c2012202bc03d004601c46008bb30056301453b8065168500f601e8023175d00f65ad803d1802082c038871b0f1648fc96892d513ce3004038820b0f1648fc8c891a3103a030c5f09021060100f601e80711802082c3c594a915b100f6600820b00e2188c06883f70f16144c92080ff2556246c6fe88b1117a48fc05980b10bfa45bc4ba8971026a241401e8a6480470aec02b802b004624a40118c0717e2015c03880231802082c3c58385265e513c42a87dd02ea4b7427681dd015e00242858c0109aa05cc096936b065e2ff202bcbf1180230144508008804701c46009191117a216c15d8bf1265e0fac600807105762fc48dc9191117a216c082932f06da015c9b98117189e008c7068120822f465c030949080af2fc40388b571c1a015a082cc0100e2464445e885b05762fc4997802b07d503ce6008a91037a138437c8c048037188c452801b04d62412066c0af01a2188c778829f1cd209ec815918b100220ac8b7884d0f96235c07988ff034a0fb2062d1d90001025e6028f9100110046008880a8127049c41a4039a1be42fc0d74011809e00248ec839f06da04ac10c802500aa010c008809325c2020408b81a3057603ac5ef8baf02a600e2049d2e11ad500461b6801102522d9c101815302e60aec3ef90e71695004604980c501d6041404b83db07ca170c066808103260aec346801081270db4099809302a647b415d87d902d601e2099cc1906da04cc2e18ef10576170c101813d18520d1c5dc413d82a640848f68bd3175e1f7c39588131de609e486f83031d4104ce2e18e5082570e7404f412780aa1e9a02cc5c500b10096012812710164764351869b07d601aa093c52d24be3c24012c52d0f2a020c29185d7229235dc2ab802503ce0b9207fc623092d034e11280d281e303c42e280fe822b0a8405a41078a8e00ba02cc0a9020500360068058813b003404e4003801a000a00cc00d0031040e0068b9281ff00345464027801a009a07bc00d030d03c60068ba881db00340be40e7801a252a070c00d02d9036e006816681b30034a3c40d7801a25ba06ac00d27e1034e0068232818f0034a4040bf801a2c5a05ac00d027902ae0068c4a814f003456940a5801a2f52050c00d01b1026e00680d6812f003406a4093801a309a048c00d1935023e0068c2c810b003459e4083801a023a03cc00d179d01c60068c0280d300346174063801a2f5a02dc00d194d00d60068055027900be006809080530c0c28e4015802a0944147402180423e72011c0bf0069008639580139f0614c40a2400d8052004c4d1800d002600a432c93a917f1004e004848700260afc0068fd1073e001c1cd80290cb2136435094e917962e346108c71046203c2009c00d23b2013c042848700123f441b68653058e001c041935b24f60e92006c2c7057e3f44014865923b2004c1b6800d0046194c31b802f009e008413e80a1014a389c05a8ed10cbe3b82009d1d9058e1964031864b0cb600a413e94031fa20e8432c848700523f44004805b17f2268c26f917100262fb434f81a124a1018e7e880290cb2008c246827d1682013c1d08f7f224645e425381da805300a403180f680530b1c0048fd106da001c0148007041a00247e8836d00e20eaca27806918020f840158c8e80e300347e891d905f201340384063809e3f44031804d05f24764006807080c7013c163819f00f2018c015923880c70afc16380070286067c0048fd106da053c0348855090e1f740bc8062810b19647e8836d001a008c3298129010a171407c4083820e3b7463c4079858e3f4400691d9032a0eac17c804f00e3008c32986371dd238dc76f8e650bba358a035c04f0001003632c800d23b211e441a4069880e21643e5944f076a4a44081405ba2960eaa006c02322160034929403b9a02010a006c2c71fa20134038803b001a11b438993ef07560e843cc84830d6a29a201dcfd1009a4d048bb82c707560e843cc8a688043001c0948b4b01a2224c0108b9500562e5a011d1d90cb2))) (q (q (ReplayFast.packedGroup 6 0xabc68b85af0c12025c02e910100160054208898f083100d601c82bb006900e60148047004a08b417c80a3053e001c05a83ab07a60f84143869b188900a600b85a10052255c1388308806709b401c4001a3b209bc1388000804302fc0ac80ad125d004e8ec804f0086003417c86cd045a37ec7ce80332056200c3ff88cd00260ccc4f28062802747641168f9d002600840e090fc806b001400b91d9045a00d4006804f008e0c0c9aa8ea108963a6a01ed1d900860c3c0004039860640b2014c01723b2010c18d83031c89009600b831d0051008e0b7804a802f003400b8023008200940118039002e014c116896b00c200f408f84a28083005c01180530036018411680410092047c02f4049a3b208b409c81b506420f42020d1d9045a075418e8040804b19143454017804a00e4024801705760ea200bc0250092008c192803900a20ad42d794cb24fe005c3684051804600940248061064a00e486b817f010501260288025804a003401c82bb0046019c3d3402585c6003401c91d90576001c0118061045a0cfc3d3802b1bd21afc04f80fd0352009403f804a804b0aec08f8049004a2dba033c02b000e4764116807f0086000458a83e302d246da025c04315060002011c04b004600e415d80670019011e8ec804680cf006c60c803923b208b41d0835528ce0c6c3148063023e49cc0d5821c80c7476411680628097019c011832700720aec1d49171217e0aec1928327241612cc09d8d7b26e64aa402584a503da45cca564067804601461cd8004804700e411682bb00a201bc08f805300ce49cc143829f00464f52033c01b000e476411686f7013200040068fe1063a02f2028c0710dee001201cc06700a230641168069023e00e402fc3a303560a7a01cc06700a201a408f81d3016a06dc209801b183208b401c807900f649cc86f81ab001a0a7c1e183fb23b208b47f684ad0956017c519925f2246046203dd1d90c52003201cc5e3007101a603480350009018e0318271043d01e68ec822d28ce0032034c0670036014405a80690822476411680052002178c0418481192101a68ec822d0272297c043804280cf0144076800480ab4764799405180a2476411680b51016468c0068127071a4764116809521b501468ec822d00f202d4405807b00aa437c03085e3001a01441c6405580f201ec05a880b00ce4764116806900fa015469b91bb252a042c6088961001a04649078e7f00821cac0ea407d845a01a440586f700a347644b0800d00a24e7c9ff825680f702d4093807b00f20cb405a91d9001a014412c85b7000901ee03c832d016a049c05a89a9000901e6116803d00c201c4037d1d9003601bc000810f0636021c82a40718d420012037c30f00e1015e00d839f00ad016602b801a806f0164017400d805e016401b80bb25c200348ec8110801b001c00683e3010100360068b96804f0b8c15381ed0791007e0d4829f003e065c05a823d004e007201bc10717210096059835f006e0622006c06f00562e54004802509c20aec4c0800c804b00945c8406f804a00ac790406da696006a034cd2d0035018e79d8f4104c6394202fcde3095a008202dc02f016a2d2c0088bd1001201e40898395027d01660088004809702d405881ef2551012633b896a807f036c0414037809602d2018ca9f1532484c528401d818e0a4400e82b8805b0f8c8db40218042519a011c293031e05740e280fc801b040c4be812900922d2a002c02f0f4e008c016800d00fe02a45ca8005000e01fc5ca800d0152003409b8008800b00343c2807f004a0aec40580752a0a0db4018800901d2049409884e30d62188c00287230c7100c6006878500fe01ec0368a6314ce0fdca4c86230d62236401f88f30e3d00b60178031101600c415d803701f24764018804300b21e9c60c8023073201340178037005a10045ca82f9004a016c71d80cd17a1016e057807d0f8645bc5e880d122be2a7410194a920421dfc618402d972a028405382030576202ca8280a506da01340478153048a00b473e80b7015e027202cc031006e2e54011802f0152036415d880b014a0284a82836d01a2023c0a9802d078100c601b8b95004647640178025016a001c004838f00020ea402c80a901e2010c1f183d7010a00c40554059a3b200dc5ca8007005e00241c7800107520d04011804d1832081401283a5016a0a8417c87a713963bc4734824300c6017c02d805901b9018e1c78205081e21543ee8f7d02120164048405f98323bc4588832700861cac7794059840a0e3c4e5933500de13b42d1902b0ffa093a01bc02323b21e9c02c80371de6017c000804d1cd2018c05a800707520a8400483410f120004271808d040a23bc11b87fb10aa201c41787dd11e626bc0bd86df1d4205443568355049e39f2031c0590f4e476402f800118323bc401b8ef3004600bc012839900861cac15d800900d2018c101809b01d2022c091406380b2138c0348153017205ec3a887850fb2018c04d916f120a0914081406980d203947c88bba80bf017c0174037805e00dc02fc00906da0e4c4058006806f016401182f923b21e9c0008c19009a0ccc1938ef11cd23944750858d006e043411d88030faa115499f4023a3b21e9c07180090046016422a40238012038c8ec80c300020eac021802f004a014c00d87a7172a) (ReplayFast.packedGroup 4 0xa7c009800d000e0084088400b805e00043d386ef229e000403080650f4e005c09381150036002c01dc03b0105006e60c8001024e025c08e8d188017002c00d40218042016a00fc01f0035007600e805a804f009c00d403b82fe016a01cc12f003500de17c80a2806b05a400d4033832e006a014d1e10035009606f805a80330ac402d40178736006a00ac23d0035004e143805a8023001c1c1800c8003476401b8000800700440174001805e004c970800305f20db4009802b0002001c006804f0086058c1ef83e101aa298490f80cf166a090c00c40018002004c015800301f60004003800d009e011406a4013869e000e8ec80028017435c11140038002006c02680768003000c06480008007006c0008c19002e08b403880888003002c0018017045a00040308f88800300340058003002e000401e803300e9002e00d8071045a000c00b80888007002c00d8003052600140768013194a020a009c39b002e476446080130182088c4ab88348027476408e94cb1069000e005801b001a005c116829f000600141cf80ed00560a1c00a801312ae091a009c01300350056003801b002e00944ab8223025a008400a40258196011a00ad1d9045a010c02a844d2781002e006801723b208b417c802901460a7c01a895701a6009401d82631826)) (q (ReplayFast.packedGroup 3 0xddc1c7800f003e041c5528ad0800700140018001002600440054013800a000402c8007005600348ec800100fe0314021801300724b840168b1480270034003800100fe03141c7837723b2010c08a8035001f00ac49780310026009a005c04f0189000600081270f4e045400588c50236031c6c4801d001e16b40fa94ad0da1002e0178017001600dc00b8c1900021e9c015812700164c84373811501ae025c14f83a30032004c1b5848303ce24747ee40178002049c0059321022a018441f8355096600ec56e400b801601cc005801b052600043d38017024e059401f401b801604b460c80010f4e00ac09391d9022a) (q (ReplayFast.packedGroup 1 0xa4006800500ae04540038003002a476403f804300560a440008023006601b4012801c8017000c8ec800d00fe010c002802b05220a640008007022a) (ReplayFast.packedGroup 0 0x23b20004035800d00060e2400440038006001414c80570016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29142 : (runProg 6 (evenMask 217) (s29142,get4 s29142 0) p29142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h76 h84 h86 h88 h94 h98 h102 h104 h106 h108
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29142 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R Z7412 u94 94),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z4756,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1606,(R (R Z5555 u38 38) u102 102),Z1606,Z1606⟩,⟨(R Z2775 u22 22),Z6659,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z162,Z3683,Z7687,Z162⟩,⟨(R Z1044 u22 22),(R Z4966 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2010 104),(R (R Z5805 u38 38) u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2972,Z6778,Z2972,Z2972⟩⟩,⟨⟨(R u104 Z394 104),Z3873,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1292,Z5110,Z1292,Z1292⟩,⟨Z2342,(R Z6062 u98 98),Z2342,Z2342⟩,⟨(R u63 Z3128 63),Z6914,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4219 u38 38) u84 84) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1404,(R Z5262 u84 84),Z1404,Z1404⟩,⟨(R u49 Z2542 49),(R Z6310 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3267 63),Z7186,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,(R Z7481 u108 108),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4817 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5619 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),Z6710,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R Z7730 u94 94),(R u65 Z227 65)⟩,⟨Z1129,(R Z4991 u76 76),Z1129,Z1129⟩,⟨(R u106 Z2110 106),Z5869,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3007 106),Z6815,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z441 65),Z3994,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1308,Z5145,Z1308,Z1308⟩,⟨(R u106 Z2375 106),Z6122,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3185,(R (R Z6996 u98 98) u108 108),Z3185,Z3185⟩⟩,⟨⟨Z676,(R (R Z4434 u38 38) u102 102),Z676,Z676⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5307 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2598 49),Z6463,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3300 127),Z7237,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,(R Z7595 u98 98),(R u65 Z64 65)⟩,⟨(R Z914 u84 84),(R (R Z4874 u38 38) u102 102),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u36 Z1821 36),(R (R Z5677 u38 38) u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6731,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z281 86),Z3769,(R Z7790 u108 108),(R u86 Z281 86)⟩,⟨(R u88 Z1216 88),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2230,Z5970,Z2230,Z2230⟩,⟨(R u127 Z3056 127),(R Z6836 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4078 u76 76),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1341,Z5192,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6190 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3220,Z7065,Z3220,Z3220⟩⟩,⟨⟨Z712,Z4542,Z712,Z712⟩,⟨Z1490,(R (R Z5455 u38 38) u102 102),Z1490,Z1490⟩,⟨Z2665,(R Z6534 u98 98),Z2665,Z2665⟩,⟨Z3380,Z7287,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R (R Z7647 u98 98) u108 108),(R u65 Z128 65)⟩,⟨Z972,(R Z4920 u76 76),Z972,Z972⟩,⟨(R Z1896 u38 38),Z5740,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6754 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3832,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1260,(R Z5067 u84 84),Z1260,Z1260⟩,⟨Z2261,Z6018,Z2261,Z2261⟩,⟨Z3097,Z6860,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z556 79),Z4146,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1382,(R Z5234 u84 84),Z1382,Z1382⟩,⟨(R u49 Z2518 49),Z6230,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),(R Z7134 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4698,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1513,Z5516,Z1513,Z1513⟩,⟨(R u49 Z2713 49),Z6579,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3437,Z7340,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z7431,(R u1 Z18 1)⟩,⟨(R u15 Z766 15),Z4767,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1628 u24 24),Z5576,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6674 u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3699,(R (R Z7694 u94 94) u98 98),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u86 Z1052 86),(R Z4973 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u104 Z2065 104),(R (R Z5810 u38 38) u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2988 u42 42),(R Z6783 u98 98),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3879,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1296,Z5115,Z1296,Z1296⟩,⟨Z2347,Z6078,Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R Z6935 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4242 u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1408,(R Z5267 u84 84),Z1408,Z1408⟩,⟨(R u49 Z2546 49),Z6338,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3271 63),Z7215,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,(R Z7568 u98 98),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4829 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1770 36),(R (R Z5624 u38 38) u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2840 127),Z6718,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3745,(R Z7739 u98 98),(R u65 Z238 65)⟩,⟨(R Z1151 u24 24),(R Z5001 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2169 106),Z5875,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3018,(R Z6819 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4014 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1322,(R (R Z5159 u38 38) u102 102),Z1322,Z1322⟩,⟨(R u106 Z2381 106),Z6135,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3194,Z7006,Z3194,Z3194⟩⟩,⟨⟨Z689,Z4466,Z689,Z689⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5311 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2621 113),(R Z6475 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3320,(R Z7245 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3595,Z7609,(R Z87 u98 98)⟩,⟨Z936,Z4902,Z936,Z936⟩,⟨(R u36 Z1828 36),Z5704,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u88 Z2892 88),(R Z6737 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z295 u102 102),Z3794,(R Z7845 u108 108),(R Z295 u102 102)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5046 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2237 u108 108),(R Z5986 u94 94),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6840 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z505 106),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1356,(R Z5211 u84 84),Z1356,Z1356⟩,⟨(R Z2475 u40 40),Z6198,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R Z3227 u94 94),(R Z7102 u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4606 u38 38) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1494 u94 94),(R (R Z5473 u38 38) u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2678,(R Z6546 u98 98),Z2678,Z2678⟩,⟨Z3395,Z7292,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z7657,Z141⟩,⟨Z979,(R (R Z4926 u76 76) u84 84),Z979,Z979⟩,⟨(R Z1918 u102 102),Z5749,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2932 49),Z6761,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z3847,Z353,Z353⟩,⟨Z1267,(R Z5071 u84 84),Z1267,Z1267⟩,⟨Z2300,Z6026,Z2300,Z2300⟩,⟨Z3108,(R Z6876 u108 108),Z3108,Z3108⟩⟩,⟨⟨Z577,Z4166,Z577,Z577⟩,⟨Z1392,(R Z5239 u84 84),Z1392,Z1392⟩,⟨(R u113 Z2527 113),Z6246,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),(R Z7165 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4718,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1522 u22 22),(R (R Z5523 u38 38) u102 102),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2731 113),Z6590,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3454,(R Z7344 u94 94),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R Z7444 u98 98),(R u65 Z22 65)⟩,⟨(R u79 Z787 79),(R Z4773 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u88 Z1649 88),(R (R Z5589 u38 38) u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2790,(R Z6682 u108 108),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z199 1),Z3706,(R Z7701 u94 94),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4978 u76 76),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5814 u38 38) u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2992,Z6790,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z420 1),Z3883,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1300,Z5127,Z1300,Z1300⟩,⟨Z2358,Z6091,Z2358,Z2358⟩,⟨(R u127 Z3163 127),(R Z6977 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4374,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1412,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1412,Z1412⟩,⟨(R u49 Z2550 49),(R Z6410 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3291 127),Z7224,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3557,(R (R Z7578 u94 94) u98 98),(R u1 Z40 1)⟩,⟨Z879,(R (R Z4850 u38 38) u102 102),Z879,Z879⟩,⟨Z1808,Z5652,Z1808,Z1808⟩,⟨(R u127 Z2850 127),Z6722,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z249,Z3758,(R (R Z7760 u98 98) u108 108),Z249⟩,⟨(R u88 Z1159 88),(R Z5009 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5943,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u63 Z3025 63),Z6825,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z471,Z4038,Z471,Z471⟩,⟨Z1329,(R (R Z5163 u38 38) u102 102),Z1329,Z1329⟩,⟨Z2390,Z6155,Z2390,Z2390⟩,⟨Z3198,Z7034,Z3198,Z3198⟩⟩,⟨⟨Z693,Z4498,Z693,Z693⟩,⟨Z1454,Z5423,Z1454,Z1454⟩,⟨(R u113 Z2632 113),Z6483,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3324,(R (R Z7252 u98 98) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,Z7630,(R u1 Z100 1)⟩,⟨Z960,(R Z4908 u76 76),Z960,Z960⟩,⟨(R u36 Z1838 36),(R (R Z5717 u38 38) u102 102),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u104 Z2899 104),Z6745,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3816,Z7850,(R u15 Z308 15)⟩,⟨Z1238,(R Z5053 u76 76),Z1238,Z1238⟩,⟨(R u36 Z2247 36),Z5994,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3086,(R Z6845 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z517 15),(R Z4106 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1364,(R Z5218 u84 84),Z1364,Z1364⟩,⟨(R Z2479 u40 40),Z6210,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3234 63),(R Z7108 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4618 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1499,(R (R Z5479 u38 38) u102 102),Z1499,Z1499⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6555 u98 98),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3412,(R Z7321 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3660,(R Z7678 u108 108),(R u36 Z150 36)⟩,⟨Z986,(R (R Z4934 u76 76) u84 84),Z986,Z986⟩,⟨Z1923,(R (R Z5790 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u113 Z2947 113),Z6766,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3858,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1283,Z5091,Z1283,Z1283⟩,⟨Z2319,Z6035,Z2319,Z2319⟩,⟨(R Z3118 u108 108),Z6881,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z585,(R Z4197 u84 84),Z585,Z585⟩,⟨Z1396,(R Z5246 u84 84),Z1396,Z1396⟩,⟨(R u113 Z2531 113),Z6270,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),Z7171,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4737 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5533 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2739 113),(R Z6610 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3460,(R Z7352 u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,(R Z7452 u98 98),(R u65 Z26 65)⟩,⟨(R u79 Z794 79),(R (R Z4804 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5604,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2800 u102 102),Z6695,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z207 1),Z3729,(R (R Z7725 u94 94) u108 108),(R u1 Z207 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z4987 u76 76),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R Z2104 u42 42),Z5859,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3002,(R Z6807 u94 94),Z3002,Z3002⟩⟩,⟨⟨Z429,(R (R Z3939 u38 38) u102 102),Z429,Z429⟩,⟨Z1304,Z5136,Z1304,Z1304⟩,⟨(R Z2371 u42 42),Z6102,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3175,(R (R Z6987 u94 94) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),Z4406,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1421,(R Z5289 u84 84),Z1421,Z1421⟩,⟨(R u113 Z2571 113),(R Z6450 u94 94),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3295 127),(R Z7233 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R Z7588 u98 98),(R u1 Z44 1)⟩,⟨Z888,(R (R Z4870 u38 38) u102 102),Z888,Z888⟩,⟨(R Z1813 u100 100),Z5661,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2880 u40 40),Z6727,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3762,(R Z7767 u98 98),(R (R Z271 u22 22) u38 38)⟩,⟨Z1181,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1181,Z1181⟩,⟨Z2189,Z5959,Z2189,Z2189⟩,⟨(R u127 Z3045 127),(R (R Z6829 u94 94) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4054 u76 76) u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1336 u94 94),Z5180,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6174,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,(R Z7043 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z704,(R (R Z4518 u38 38) u102 102),Z704,Z704⟩,⟨Z1465,(R (R Z5434 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2636 113),(R Z6503 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3357,(R Z7260 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R Z7639 u94 94),(R u65 Z117 65)⟩,⟨(R Z965 u84 84),(R Z4915 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1871,(R (R Z5722 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6749,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3828,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1254,(R Z5059 u84 84),Z1254,Z1254⟩,⟨(R u36 Z2251 36),Z6007,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3093,Z6853,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z529 15),(R Z4122 u84 84),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1371,(R Z5224 u84 84),Z1371,Z1371⟩,⟨(R u49 Z2510 49),Z6219,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3239 63),(R (R Z7123 u94 94) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4686,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1506,Z5508,Z1506,Z1506⟩,⟨Z2700,(R Z6563 u98 98),Z2700,Z2700⟩,⟨Z3432,Z7331,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z158,Z3666,Z7682,Z158⟩,⟨(R Z996 u24 24),(R Z4955 u76 76),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u104 Z2004 104),(R (R Z5794 u38 38) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),(R Z6774 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3863,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1288,Z5103,Z1288,Z1288⟩,⟨Z2329,Z6054,Z2329,Z2329⟩,⟨(R Z3122 u108 108),Z6886,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z589,(R Z4206 u84 84),Z589,Z589⟩,⟨Z1400,(R Z5255 u84 84),Z1400,Z1400⟩,⟨(R u113 Z2536 113),Z6286,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),(R Z7177 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4747 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5541,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2750,Z6623,Z2750,Z2750⟩,⟨Z3467,(R Z7389 u108 108),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z7420,(R u1 Z5 1)⟩,⟨(R u15 Z763 15),Z4757,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1618,(R (R Z5556 u38 38) u102 102),Z1618,Z1618⟩,⟨(R (R Z2776 u22 22) u38 38),Z6662,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3686,(R (R Z7688 u94 94) u98 98),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1046 u22 22),(R Z4967 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2013 104),(R (R Z5806 u38 38) u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2978,Z6780,Z2978,Z2978⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3874,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1293,Z5111,Z1293,Z1293⟩,⟨Z2343,(R Z6063 u98 98),Z2343,Z2343⟩,⟨(R u63 Z3137 63),Z6920,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4230 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1405,(R Z5264 u84 84),Z1405,Z1405⟩,⟨(R u49 Z2543 49),(R Z6311 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3268 63),Z7187,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R Z7482 u108 108),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4822,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5620 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2815 63),Z6713,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,(R Z7733 u98 98),(R u65 Z232 65)⟩,⟨Z1141,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1141,Z1141⟩,⟨(R u106 Z2113 106),Z5870,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3010 106),Z6816,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z446 65),Z3998,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1316,Z5146,Z1316,Z1316⟩,⟨Z2377,(R Z6126 u94 94),Z2377,Z2377⟩,⟨Z3186,(R Z6998 u98 98),Z3186,Z3186⟩⟩,⟨⟨Z683,Z4454,Z683,Z683⟩,⟨(R Z1442 u84 84),(R Z5308 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2607 49),Z6470,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3316,(R (R Z7238 u94 94) u98 98),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R Z7596 u98 98),(R u65 Z66 65)⟩,⟨Z917,(R (R Z4875 u38 38) u102 102),Z917,Z917⟩,⟨(R u36 Z1822 36),(R (R Z5678 u38 38) u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6732,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z285 86),Z3771,Z7795,(R u86 Z285 86)⟩,⟨(R u88 Z1217 88),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2231,Z5982,Z2231,Z2231⟩,⟨(R u127 Z3057 127),(R Z6837 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z502,(R (R (R Z4085 u38 38) u76 76) u102 102),Z502,Z502⟩,⟨Z1343,(R Z5208 u84 84),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6191 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3224,(R Z7072 u98 98),Z3224,Z3224⟩⟩,⟨⟨Z715,Z4546,Z715,Z715⟩,⟨Z1491,Z5458,Z1491,Z1491⟩,⟨(R u36 Z2666 36),(R Z6535 u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3392,Z7289,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R Z7649 u98 98),(R u65 Z129 65)⟩,⟨Z973,(R (R Z4922 u76 76) u84 84),Z973,Z973⟩,⟨Z1897,Z5743,Z1897,Z1897⟩,⟨(R u49 Z2921 49),Z6755,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3841,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1262,(R Z5068 u84 84),Z1262,Z1262⟩,⟨(R u36 Z2262 36),Z6019,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3099,Z6861,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4153 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1388,(R Z5235 u84 84),Z1388,Z1388⟩,⟨(R u49 Z2524 49),Z6234,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),(R Z7135 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4702,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1516,Z5519,Z1516,Z1516⟩,⟨(R u49 Z2718 49),(R Z6582 u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3439,Z7341,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R (R Z7434 u94 94) u98 98),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R Z4769 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1629,Z5583,Z1629,Z1629⟩,⟨Z2781,(R Z6675 u108 108),Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3701,(R (R Z7695 u94 94) u98 98),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u86 Z1057 86),(R Z4974 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R Z5811 u38 38) u102 102),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R Z2989 u42 42),Z6784,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z406,Z3880,Z406,Z406⟩,⟨Z1297,Z5116,Z1297,Z1297⟩,⟨Z2348,(R Z6082 u108 108),Z2348,Z2348⟩,⟨(R u127 Z3153 127),(R Z6941 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4246 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1409,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1409,Z1409⟩,⟨(R u49 Z2547 49),Z6339,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3272 63),(R Z7216 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,(R Z7573 u108 108),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4837,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1771 36),Z5643,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u127 Z2846 127),Z6719,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3746,(R Z7740 u98 98),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5003 u38 38) u76 76) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2172 106),Z5879,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3019 63),Z6820,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4026,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1323,(R (R Z5160 u38 38) u102 102),Z1323,Z1323⟩,⟨Z2384,Z6139,Z2384,Z2384⟩,⟨Z3195,(R Z7028 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z690,Z4470,Z690,Z690⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5312 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2622 113),(R Z6476 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3321,(R Z7246 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3598,(R Z7624 u108 108),Z88⟩,⟨Z937,Z4903,Z937,Z937⟩,⟨(R u36 Z1832 36),Z5705,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6738 u98 98),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z300,Z3810,(R Z7846 u108 108),Z300⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5047 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2238 u108 108),(R Z5987 u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3068,(R Z6842 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R Z506 u76 76),(R Z4098 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1357,(R (R (R Z5213 u38 38) u84 84) u102 102),Z1357,Z1357⟩,⟨(R Z2476 u40 40),Z6199,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3228 u94 94),Z7104,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4610 u38 38) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1495 u94 94),(R (R Z5475 u38 38) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2684,(R Z6547 u98 98),Z2684,Z2684⟩,⟨Z3397,Z7294,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z146,Z3644,(R Z7662 u108 108),Z146⟩,⟨Z980,(R (R (R (R Z4928 u38 38) u76 76) u84 84) u102 102),Z980,Z980⟩,⟨(R Z1919 u102 102),Z5750,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2935,Z6762,Z2935,Z2935⟩⟩,⟨⟨Z354,Z3848,Z354,Z354⟩,⟨Z1268,(R Z5072 u84 84),Z1268,Z1268⟩,⟨Z2301,Z6027,Z2301,Z2301⟩,⟨Z3110,(R Z6877 u108 108),Z3110,Z3110⟩⟩,⟨⟨Z579,Z4174,Z579,Z579⟩,⟨Z1393,(R Z5243 u84 84),Z1393,Z1393⟩,⟨(R u113 Z2528 113),(R Z6250 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),(R Z7166 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4722,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1525 u22 22),Z5528,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2732 113),Z6591,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3455,(R (R Z7348 u94 94) u108 108),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R Z7445 u98 98),(R u65 Z23 65)⟩,⟨(R u79 Z788 79),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u88 Z1650 88),Z5596,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u86 Z2792 86),(R Z6683 u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,(R Z7702 u94 94),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4979 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R (R Z5815 u38 38) u102 102),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u106 Z2994 106),Z6791,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z423 1),Z3884,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1301,(R (R Z5129 u38 38) u102 102),Z1301,Z1301⟩,⟨Z2364,Z6094,Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z6979,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4378,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1413,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1413,Z1413⟩,⟨(R u49 Z2551 49),(R Z6411 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3292 127),Z7226,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,(R (R Z7583 u94 94) u108 108),(R u1 Z41 1)⟩,⟨(R Z885 u22 22),Z4855,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1809,(R (R Z5654 u38 38) u102 102),Z1809,Z1809⟩,⟨(R u127 Z2852 127),Z6723,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z258,Z3759,(R (R Z7761 u98 98) u108 108),Z258⟩,⟨(R u88 Z1161 88),(R Z5010 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z5954,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u63 Z3031 63),Z6826,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z480,Z4042,Z480,Z480⟩,⟨Z1330,(R (R Z5164 u38 38) u102 102),Z1330,Z1330⟩,⟨(R u106 Z2393 106),Z6158,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3199,Z7040,Z3199,Z3199⟩⟩,⟨⟨Z694,Z4502,Z694,Z694⟩,⟨Z1455,Z5430,Z1455,Z1455⟩,⟨(R u113 Z2633 113),Z6490,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3325,(R Z7254 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,Z7631,(R u1 Z104 1)⟩,⟨Z961,(R Z4909 u76 76),Z961,Z961⟩,⟨(R (R u36 Z1841 36) u40 40),(R (R Z5719 u38 38) u102 102),(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6746,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3817,Z7852,(R u15 Z309 15)⟩,⟨Z1241,(R Z5054 u76 76),Z1241,Z1241⟩,⟨Z2248,Z5995,Z2248,Z2248⟩,⟨Z3087,(R Z6846 u98 98),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z518 15),(R Z4110 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1366,(R Z5219 u84 84),Z1366,Z1366⟩,⟨(R u104 Z2494 104),(R Z6214 u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3235 63),(R Z7113 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4674,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1501,(R (R Z5480 u38 38) u102 102),Z1501,Z1501⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6558 u98 98),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3417,(R Z7322 u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z152,Z3661,(R Z7679 u108 108),Z152⟩,⟨Z990,(R (R Z4935 u76 76) u84 84),Z990,Z990⟩,⟨Z1977,(R (R Z5791 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z6767,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3860,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1285,(R (R Z5093 u38 38) u102 102),Z1285,Z1285⟩,⟨Z2326,Z6038,Z2326,Z2326⟩,⟨Z3119,Z6882,Z3119,Z3119⟩⟩,⟨⟨Z586,(R Z4198 u84 84),Z586,Z586⟩,⟨Z1397,(R Z5247 u84 84),Z1397,Z1397⟩,⟨(R u113 Z2532 113),(R Z6275 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3259 127),Z7173,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4738 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5538,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2743 113),(R Z6611 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3463,(R Z7358 u98 98),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,Z7458,(R u65 Z27 65)⟩,⟨Z811,Z4812,Z811,Z811⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5605,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2806,Z6702,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z211 1),Z3730,(R (R Z7726 u94 94) u108 108),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4988 u76 76),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R Z2105 u42 42),Z5860,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3003 106),(R Z6808 u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3974 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1305,Z5137,Z1305,Z1305⟩,⟨(R Z2372 u38 38),Z6103,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3177,(R Z6989 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),Z4410,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1424,(R Z5300 u84 84),Z1424,Z1424⟩,⟨(R u113 Z2572 113),(R Z6451 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3296 127),Z7234,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R Z7589 u98 98),(R u1 Z45 1)⟩,⟨(R Z889 u22 22),(R (R Z4871 u38 38) u102 102),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1814 u100 100),Z5662,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2881 u24 24),Z6728,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3763,(R Z7768 u98 98),(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2191,Z5962,Z2191,Z2191⟩,⟨(R u127 Z3049 127),(R Z6830 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4066 u76 76),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1337 u94 94),Z5189,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6182,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3211,Z7050,Z3211,Z3211⟩⟩,⟨⟨Z706,(R (R Z4519 u38 38) u102 102),Z706,Z706⟩,⟨Z1469,Z5442,Z1469,Z1469⟩,⟨Z2645,(R (R Z6514 u94 94) u108 108),Z2645,Z2645⟩,⟨Z3372,Z7262,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R Z7640 u94 94),(R u65 Z118 65)⟩,⟨(R Z966 u84 84),(R Z4917 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1892 u38 38),(R (R Z5723 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6751,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3829,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1256,(R Z5061 u84 84),Z1256,Z1256⟩,⟨Z2252,(R Z6010 u108 108),Z2252,Z2252⟩,⟨Z3094,Z6854,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z550 79),Z4134,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1375,(R (R (R Z5226 u38 38) u84 84) u102 102),Z1375,Z1375⟩,⟨(R u49 Z2511 49),Z6222,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),(R Z7125 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4690,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1507,Z5509,Z1507,Z1507⟩,⟨(R u49 Z2701 49),(R Z6566 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3433,(R Z7332 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3668,Z7684,(R u36 Z159 36)⟩,⟨Z1023,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1023,Z1023⟩,⟨(R u104 Z2006 104),(R (R Z5802 u38 38) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2958 113),Z6775,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3864,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1289,Z5104,Z1289,Z1289⟩,⟨Z2330,Z6055,Z2330,Z2330⟩,⟨(R Z3123 u108 108),Z6888,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z590,(R Z4210 u84 84),Z590,Z590⟩,⟨Z1401,(R Z5257 u84 84),Z1401,Z1401⟩,⟨(R u113 Z2538 113),Z6290,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3264,(R Z7183 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z759 15),(R Z4748 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5551 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2753,Z6626,Z2753,Z2753⟩,⟨Z3488,Z7392,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R Z7423 u94 94),(R u1 Z9 1)⟩,⟨(R u15 Z764 15),(R (R Z4759 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1619,(R (R Z5557 u38 38) u102 102),Z1619,Z1619⟩,⟨(R (R Z2777 u22 22) u38 38),Z6663,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3688,(R (R Z7689 u94 94) u98 98),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1048 u22 22),(R Z4968 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2029,(R (R Z5807 u38 38) u102 102),Z2029,Z2029⟩,⟨(R Z2986 u42 42),Z6781,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u88 Z396 88),Z3875,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1294,Z5112,Z1294,Z1294⟩,⟨Z2344,Z6067,Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R Z6921 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4234 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1406,(R Z5265 u84 84),Z1406,Z1406⟩,⟨(R u49 Z2544 49),Z6326,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3269 63),(R Z7191 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,Z7486,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4823,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5621 u38 38) u102 102),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2826 63),Z6714,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R (R Z7736 u98 98) u108 108),(R u65 Z233 65)⟩,⟨Z1142,(R Z4998 u76 76),Z1142,Z1142⟩,⟨Z2135,Z5871,Z2135,Z2135⟩,⟨(R u106 Z3011 106),Z6817,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4002,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1317,Z5147,Z1317,Z1317⟩,⟨Z2378,(R Z6130 u98 98),Z2378,Z2378⟩,⟨Z3188,(R Z6999 u98 98),Z3188,Z3188⟩⟩,⟨⟨Z685,Z4458,Z685,Z685⟩,⟨(R Z1443 u76 76),(R Z5309 u84 84),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2609 49),(R Z6473 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3317,(R (R Z7243 u94 94) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R Z7600 u108 108),(R u65 Z67 65)⟩,⟨Z922,Z4892,Z922,Z922⟩,⟨(R u36 Z1826 36),(R (R Z5679 u38 38) u102 102),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2886,Z6735,Z2886,Z2886⟩⟩,⟨⟨(R u86 Z287 86),Z3773,(R Z7809 u108 108),(R u86 Z287 86)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5031 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2235,Z5983,Z2235,Z2235⟩,⟨(R u127 Z3061 127),(R Z6838 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1349,(R Z5209 u84 84),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6194 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3225 u94 94),(R Z7096 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4598 u38 38) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1492,Z5462,Z1492,Z1492⟩,⟨(R u36 Z2667 36),(R Z6538 u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3393,Z7290,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R Z7651 u98 98),(R u65 Z130 65)⟩,⟨Z974,(R (R Z4923 u76 76) u84 84),Z974,Z974⟩,⟨Z1911,Z5747,Z1911,Z1911⟩,⟨(R u49 Z2927 49),(R Z6759 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3842,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1264,(R Z5069 u84 84),Z1264,Z1264⟩,⟨(R Z2265 u42 42),Z6022,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3101,Z6862,Z3101,Z3101⟩⟩,⟨⟨Z568,(R (R Z4154 u38 38) u102 102),Z568,Z568⟩,⟨Z1389,(R Z5236 u84 84),Z1389,Z1389⟩,⟨(R u113 Z2525 113),Z6242,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),(R Z7136 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4710,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1519,Z5520,Z1519,Z1519⟩,⟨(R u49 Z2719 49),(R Z6583 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3451,Z7342,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z7441 u94 94),(R u65 Z20 65)⟩,⟨(R u15 Z768 15),(R Z4770 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1630 u24 24),Z5585,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u86 Z2783 86),(R Z6678 u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z194,Z3703,(R (R Z7696 u94 94) u98 98),Z194⟩,⟨(R u86 Z1058 86),(R Z4975 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R Z5812 u38 38) u102 102),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R Z2990 u42 42),Z6785,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1298,(R (R Z5118 u38 38) u102 102),Z1298,Z1298⟩,⟨Z2351,(R Z6083 u108 108),Z2351,Z2351⟩,⟨(R u127 Z3154 127),(R Z6961 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4334 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1410,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1410,Z1410⟩,⟨(R u49 Z2548 49),Z6346,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3273 63),(R Z7217 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3543,Z7575,(R u1 Z38 1)⟩,⟨Z864,Z4838,Z864,Z864⟩,⟨Z1783,Z5650,Z1783,Z1783⟩,⟨(R u127 Z2847 127),(R Z6720 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z244,Z3749,(R Z7742 u98 98),Z244⟩,⟨(R Z1154 u24 24),(R Z5006 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2181 106),(R Z5915 u98 98),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3023 63),Z6821,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z459,Z4030,Z459,Z459⟩,⟨Z1324,(R (R Z5161 u38 38) u102 102),Z1324,Z1324⟩,⟨(R u106 Z2386 106),(R Z6150 u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3196,(R Z7029 u108 108),Z3196,Z3196⟩⟩,⟨⟨Z691,(R (R Z4478 u38 38) u102 102),Z691,Z691⟩,⟨Z1447,Z5420,Z1447,Z1447⟩,⟨(R u113 Z2623 113),Z6479,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3322,(R Z7247 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,(R Z7625 u108 108),(R u1 Z91 1)⟩,⟨Z941,(R Z4906 u76 76),Z941,Z941⟩,⟨(R u36 Z1833 36),Z5706,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u104 Z2897 104),Z6739,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z302 15),Z3813,(R Z7847 u108 108),(R u15 Z302 15)⟩,⟨Z1235,(R Z5051 u76 76),Z1235,Z1235⟩,⟨(R Z2240 u108 108),(R Z5990 u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3071,(R (R Z6843 u98 98) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z512,(R Z4100 u76 76),Z512,Z512⟩,⟨Z1362,(R Z5214 u84 84),Z1362,Z1362⟩,⟨Z2477,Z6202,Z2477,Z2477⟩,⟨(R Z3229 u94 94),Z7106,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4614 u38 38) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1496 u94 94),(R (R Z5477 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2694 u100 100),(R (R Z6550 u98 98) u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3399,(R Z7296 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z147,Z3645,Z7664,Z147⟩,⟨Z984,(R (R Z4929 u76 76) u84 84),Z984,Z984⟩,⟨(R Z1920 u102 102),Z5751,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2940 113),Z6763,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3849,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1273,Z5088,Z1273,Z1273⟩,⟨Z2312,Z6030,Z2312,Z2312⟩,⟨Z3112,Z6878,Z3112,Z3112⟩⟩,⟨⟨Z580,Z4178,Z580,Z580⟩,⟨Z1394,(R Z5244 u84 84),Z1394,Z1394⟩,⟨(R u113 Z2529 113),(R Z6254 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),Z7168,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4726,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1526 u22 22),Z5529,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2733 113),Z6595,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3456,(R Z7350 u94 94),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3514,(R Z7450 u98 98),(R u65 Z24 65)⟩,⟨(R u79 Z792 79),(R Z4783 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1655 u94 94),Z5597,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u86 Z2794 86),(R Z6686 u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u1 Z201 1),Z3719,(R Z7709 u94 94),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4980 u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2083,(R (R Z5816 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u106 Z2997 106),Z6792,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z424 1),Z3885,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1302,Z5134,Z1302,Z1302⟩,⟨(R (R Z2369 u38 38) u42 42),Z6095,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3165 127),(R (R Z6982 u94 94) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4386 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1414,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1414,Z1414⟩,⟨(R u113 Z2568 113),(R Z6430 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3293 127),(R Z7227 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,(R Z7585 u94 94),(R u1 Z42 1)⟩,⟨(R Z886 u22 22),Z4858,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1810,Z5659,Z1810,Z1810⟩,⟨Z2855,Z6725,Z2855,Z2855⟩⟩,⟨⟨(R Z268 u22 22),Z3760,(R (R Z7762 u98 98) u108 108),(R Z268 u22 22)⟩,⟨(R u88 Z1162 88),(R Z5011 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5955,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u63 Z3036 63),Z6827,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z482 u42 42),Z4046,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1334,Z5171,Z1334,Z1334⟩,⟨(R Z2398 u102 102),Z6159,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3200,Z7041,Z3200,Z3200⟩⟩,⟨⟨Z695,Z4506,Z695,Z695⟩,⟨Z1456,Z5431,Z1456,Z1456⟩,⟨(R u113 Z2634 113),(R (R Z6494 u94 94) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3326,(R Z7255 u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R (R Z7633 u94 94) u98 98),(R u65 Z115 65)⟩,⟨Z963,(R Z4910 u76 76),Z963,Z963⟩,⟨(R (R u36 Z1843 36) u40 40),(R (R Z5720 u38 38) u102 102),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u104 Z2902 104),Z6747,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z317 15),Z3823,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1242,(R Z5055 u76 76),Z1242,Z1242⟩,⟨Z2249,Z5999,Z2249,Z2249⟩,⟨Z3091,(R Z6847 u98 98),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z519 15),(R Z4114 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1369,(R Z5222 u84 84),Z1369,Z1369⟩,⟨(R u104 Z2495 104),(R Z6215 u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3237 63),Z7117,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4678,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1503,Z5506,Z1503,Z1503⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6559 u98 98),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3418,Z7324,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z153,Z3663,(R Z7680 u108 108),Z153⟩,⟨(R Z991 u24 24),(R (R Z4936 u76 76) u84 84),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z2001 u40 40),(R (R Z5792 u38 38) u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),(R Z6768 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3861,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1286,Z5096,Z1286,Z1286⟩,⟨Z2327,Z6039,Z2327,Z2327⟩,⟨(R Z3120 u108 108),Z6883,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z587,(R Z4199 u84 84),Z587,Z587⟩,⟨Z1398,(R (R (R Z5249 u38 38) u84 84) u102 102),Z1398,Z1398⟩,⟨(R u113 Z2533 113),Z6279,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3260 127),Z7175,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4740 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5539,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),Z6615,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3464,(R Z7360 u98 98),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3522,(R Z7463 u108 108),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4813,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5606,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2808 63),Z6703,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3732,(R Z7727 u94 94),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4989 u76 76),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2107 u42 42),Z5862,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3004,Z6809,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z437 65),Z3978,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1306,(R (R Z5139 u38 38) u102 102),Z1306,Z1306⟩,⟨(R (R Z2373 u38 38) u42 42),Z6106,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3182,(R Z6990 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z669,Z4422,Z669,Z669⟩,⟨Z1427,(R Z5303 u84 84),Z1427,Z1427⟩,⟨(R u113 Z2576 113),(R Z6454 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3297 127),Z7235,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3577,(R (R Z7592 u98 98) u108 108),(R u65 Z62 65)⟩,⟨(R u86 Z907 86),(R (R Z4872 u38 38) u102 102),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R Z1815 u100 100),(R (R Z5674 u38 38) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6729,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3764,(R Z7788 u108 108),(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2203,Z5963,Z2203,Z2203⟩,⟨(R u127 Z3050 127),(R (R Z6834 u94 94) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z491,(R Z4070 u76 76),Z491,Z491⟩,⟨(R Z1339 u94 94),Z5190,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6186,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3214,Z7052,Z3214,Z3214⟩⟩,⟨⟨Z708,Z4530,Z708,Z708⟩,⟨Z1470,Z5443,Z1470,Z1470⟩,⟨Z2647,(R Z6519 u94 94),Z2647,Z2647⟩,⟨Z3375,(R Z7284 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R Z7642 u94 94),(R u65 Z126 65)⟩,⟨(R Z967 u84 84),(R Z4918 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1893 u38 38),(R (R Z5724 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2912,Z6752,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z335 79),Z3830,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1257,(R Z5062 u84 84),Z1257,Z1257⟩,⟨(R u36 Z2259 36),(R Z6011 u108 108),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3095,Z6855,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z551 79),Z4138,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1376,(R Z5231 u84 84),Z1376,Z1376⟩,⟨(R u49 Z2512 49),Z6223,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3244 63),(R Z7127 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4693,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1510,Z5510,Z1510,Z1510⟩,⟨(R u49 Z2706 49),(R Z6567 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3434,(R Z7333 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3670,Z7685,(R u36 Z160 36)⟩,⟨Z1037,(R Z4964 u76 76),Z1037,Z1037⟩,⟨(R u104 Z2007 104),(R (R Z5803 u38 38) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2965,Z6776,Z2965,Z2965⟩⟩,⟨⟨(R u104 Z392 104),Z3866,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1290,(R (R Z5106 u38 38) u102 102),Z1290,Z1290⟩,⟨Z2331,(R Z6058 u94 94),Z2331,Z2331⟩,⟨Z3124,Z6901,Z3124,Z3124⟩⟩,⟨⟨Z591,(R (R (R Z4217 u38 38) u84 84) u102 102),Z591,Z591⟩,⟨Z1402,(R (R (R Z5259 u38 38) u84 84) u102 102),Z1402,Z1402⟩,⟨(R u113 Z2540 113),Z6303,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3265 63),Z7184,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4750 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5553 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2755,(R Z6654 u108 108),Z2755,Z2755⟩,⟨Z3489,Z7395,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R Z7429 u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z765 15),Z4766,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1627 u24 24),(R (R Z5558 u38 38) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6670,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3697,(R (R (R Z7692 u94 94) u98 98) u108 108),(R (R Z190 u84 84) u100 100)⟩,⟨(R u86 Z1051 86),(R (R (R Z4970 u38 38) u76 76) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u104 Z2064 104),(R (R Z5808 u38 38) u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2987,(R Z6782 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3877,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1295,Z5114,Z1295,Z1295⟩,⟨Z2345,Z6071,Z2345,Z2345⟩,⟨(R u127 Z3151 127),Z6929,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4238 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1407,(R Z5266 u84 84),Z1407,Z1407⟩,⟨(R u49 Z2545 49),(R Z6330 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3270 63),Z7199,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3539,(R Z7567 u94 94),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4825,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1765,(R (R Z5622 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u127 Z2834 127),Z6715,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3742,(R Z7738 u98 98),(R u65 Z237 65)⟩,⟨Z1145,(R Z5000 u76 76),Z1145,Z1145⟩,⟨(R u106 Z2168 106),Z5872,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3013,(R Z6818 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z449 65),Z4006,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1318,(R (R Z5157 u38 38) u102 102),Z1318,Z1318⟩,⟨(R u106 Z2380 106),(R Z6131 u98 98),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3190,(R Z7000 u98 98),Z3190,Z3190⟩⟩,⟨⟨Z688,Z4462,Z688,Z688⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5310 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2610 49),(R Z6474 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3318,(R Z7244 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,Z7604,(R u65 Z69 65)⟩,⟨Z934,Z4901,Z934,Z934⟩,⟨(R u36 Z1827 36),Z5697,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u104 Z2891 104),Z6736,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u86 Z290 86),Z3774,(R Z7843 u108 108),(R u86 Z290 86)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5043 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2236 u108 108),(R Z5985 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6839 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z504 106),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1350,(R Z5210 u84 84),Z1350,Z1350⟩,⟨Z2454,(R Z6195 u98 98),Z2454,Z2454⟩,⟨(R Z3226 u94 94),(R Z7097 u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z719,(R (R Z4600 u38 38) u102 102),Z719,Z719⟩,⟨Z1493,Z5463,Z1493,Z1493⟩,⟨Z2669,(R Z6539 u98 98),Z2669,Z2669⟩,⟨Z3394,Z7291,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z139,Z3641,(R Z7655 u108 108),Z139⟩,⟨Z978,(R (R Z4924 u76 76) u84 84),Z978,Z978⟩,⟨Z1912,Z5748,Z1912,Z1912⟩,⟨(R u49 Z2930 49),Z6760,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3845,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1265,(R Z5070 u84 84),Z1265,Z1265⟩,⟨Z2295,Z6023,Z2295,Z2295⟩,⟨Z3106,(R Z6875 u108 108),Z3106,Z3106⟩⟩,⟨⟨Z569,(R (R Z4155 u38 38) u102 102),Z569,Z569⟩,⟨Z1390,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1390,Z1390⟩,⟨(R u113 Z2526 113),Z6243,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),Z7142,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4714,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1521 u22 22),Z5521,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2727 113),Z6587,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3452,(R (R Z7343 u94 94) u98 98),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R Z7443 u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R Z4771 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1631 u24 24),Z5587,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u86 Z2788 86),(R Z6679 u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u1 Z195 1),Z3704,(R (R Z7700 u94 94) u108 108),(R u1 Z195 1)⟩,⟨Z1075,(R Z4977 u76 76),Z1075,Z1075⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R Z5813 u38 38) u102 102),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R Z2991 u42 42),(R Z6788 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z3882,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1299,Z5126,Z1299,Z1299⟩,⟨Z2352,Z6087,Z2352,Z2352⟩,⟨(R u127 Z3162 127),Z6968,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4370,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1411,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1411,Z1411⟩,⟨(R u49 Z2549 49),(R Z6406 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3274 63),(R Z7222 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,Z7577,(R u1 Z39 1)⟩,⟨Z878,(R (R Z4840 u38 38) u102 102),Z878,Z878⟩,⟨Z1791,Z5651,Z1791,Z1791⟩,⟨(R u127 Z2849 127),(R Z6721 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z247,Z3756,(R Z7746 u98 98),Z247⟩,⟨(R u88 Z1156 88),(R Z5008 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z5935 u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u63 Z3024 63),(R Z6824 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z465,Z4034,Z465,Z465⟩,⟨Z1328,(R (R Z5162 u38 38) u102 102),Z1328,Z1328⟩,⟨(R u106 Z2387 106),(R Z6151 u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3197,(R Z7030 u108 108),Z3197,Z3197⟩⟩,⟨⟨Z692,Z4490,Z692,Z692⟩,⟨Z1452,(R (R Z5422 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u113 Z2624 113),Z6482,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3323,(R Z7248 u98 98),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R Z7626 u108 108),(R u1 Z92 1)⟩,⟨Z943,(R Z4907 u76 76),Z943,Z943⟩,⟨(R u36 Z1834 36),Z5707,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u88 Z2898 88),Z6744,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z305 15),Z3814,(R Z7848 u108 108),(R u15 Z305 15)⟩,⟨Z1236,(R Z5052 u76 76),Z1236,Z1236⟩,⟨Z2241,(R Z5991 u98 98),Z2241,Z2241⟩,⟨Z3085,(R Z6844 u98 98),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z513 15),(R Z4102 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1363,(R Z5216 u84 84),Z1363,Z1363⟩,⟨(R Z2478 u40 40),Z6203,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3233 63),(R Z7107 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4616 u38 38) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1497 u94 94),(R (R Z5478 u38 38) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2695 u84 84),(R (R Z6551 u98 98) u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3405,Z7304,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3654,(R Z7673 u108 108),(R u36 Z148 36)⟩,⟨Z985,(R (R Z4933 u76 76) u84 84),Z985,Z985⟩,⟨(R Z1922 u102 102),Z5752,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2943 113),Z6764,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3854,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1282,Z5090,Z1282,Z1282⟩,⟨Z2318,Z6034,Z2318,Z2318⟩,⟨Z3115,Z6880,Z3115,Z3115⟩⟩,⟨⟨Z581,Z4182,Z581,Z581⟩,⟨Z1395,(R Z5245 u84 84),Z1395,Z1395⟩,⟨(R u113 Z2530 113),(R Z6255 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3256 127),Z7170,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4733 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1553,Z5531,Z1553,Z1553⟩,⟨(R u113 Z2738 113),Z6607,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3458,(R Z7351 u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3515,(R Z7451 u98 98),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),Z4799,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5599 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u86 Z2797 86),(R Z6687 u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u1 Z206 1),Z3722,(R (R Z7724 u94 94) u108 108),(R u1 Z206 1)⟩,⟨(R u86 Z1108 86),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2096,Z5853,Z2096,Z2096⟩,⟨(R u106 Z3001 106),Z6806,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z426 1),Z3886,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1303,Z5135,Z1303,Z1303⟩,⟨(R (R Z2370 u38 38) u42 42),Z6098,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3166 127),(R Z6983 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4402,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1416,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1416,Z1416⟩,⟨(R u113 Z2569 113),(R Z6431 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3294 127),(R Z7228 u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,(R Z7587 u94 94),(R u1 Z43 1)⟩,⟨(R Z887 u22 22),(R (R Z4868 u38 38) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1812 u100 100),Z5660,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2859,(R Z6726 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3761,(R Z7766 u98 98),(R (R Z270 u22 22) u38 38)⟩,⟨Z1167,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1167,Z1167⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z5958,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u63 Z3037 63),Z6828,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4050 u76 76),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1335 u94 94),Z5179,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6170,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3201,(R Z7042 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z702,(R (R Z4517 u38 38) u102 102),Z702,Z702⟩,⟨Z1464,Z5432,Z1464,Z1464⟩,⟨(R u113 Z2635 113),(R (R Z6495 u94 94) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3327,(R Z7256 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R (R Z7638 u94 94) u108 108),(R u65 Z116 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u36 Z1844 36) u40 40),(R (R Z5721 u38 38) u102 102),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u88 Z2903 88),Z6748,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3826,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1247,(R Z5056 u76 76),Z1247,Z1247⟩,⟨(R u36 Z2250 36),Z6006,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3092,(R Z6851 u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z524 15),(R Z4118 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1370,(R Z5223 u84 84),Z1370,Z1370⟩,⟨(R Z2503 u108 108),Z6218,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3238 63),(R (R Z7118 u94 94) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4682,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1504,Z5507,Z1504,Z1504⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6562 u98 98),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3420,Z7329,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3665,(R Z7681 u108 108),(R u36 Z154 36)⟩,⟨(R Z995 u24 24),(R Z4952 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2002 u40 40),(R (R Z5793 u38 38) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),(R Z6769 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3862,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1287,Z5100,Z1287,Z1287⟩,⟨Z2328,Z6043,Z2328,Z2328⟩,⟨(R Z3121 u108 108),Z6884,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z588,(R Z4202 u84 84),Z588,Z588⟩,⟨Z1399,(R Z5254 u84 84),Z1399,Z1399⟩,⟨(R u113 Z2534 113),Z6282,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3261 127),Z7176,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5540,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),Z6618,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3465,(R Z7361 u98 98),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3524,(R Z7480 u108 108),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4815,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5607,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2811 63),Z6706,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R Z7729 u94 94),(R u65 Z226 65)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z4990 u76 76),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z2108 u42 42),Z5863,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3005 106),(R Z6813 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3982 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,Z5144,Z1307,Z1307⟩,⟨(R (R Z2374 u38 38) u42 42),Z6118,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3184,(R Z6992 u98 98),Z3184,Z3184⟩⟩,⟨⟨Z671,Z4426,Z671,Z671⟩,⟨Z1433,(R Z5306 u84 84),Z1433,Z1433⟩,⟨Z2594,(R Z6455 u98 98),Z2594,Z2594⟩,⟨(R u127 Z3298 127),Z7236,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R Z7594 u98 98),(R u65 Z63 65)⟩,⟨(R u86 Z908 86),(R (R Z4873 u38 38) u102 102),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u36 Z1820 36),(R (R Z5676 u38 38) u102 102),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6730,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z276 86),Z3765,(R Z7789 u108 108),(R u86 Z276 86)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2214,Z5967,Z2214,Z2214⟩,⟨(R u127 Z3051 127),(R Z6835 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4074 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1340 u94 94),Z5191,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6187,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3217,(R Z7057 u94 94),Z3217,Z3217⟩⟩,⟨⟨Z710,Z4538,Z710,Z710⟩,⟨Z1471,(R (R Z5445 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u36 Z2664 36),(R Z6522 u94 94),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3378,(R Z7286 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R Z7643 u98 98),(R u65 Z127 65)⟩,⟨Z969,(R Z4919 u76 76),Z969,Z969⟩,⟨(R Z1894 u38 38),Z5739,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2917 49),(R Z6753 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3831,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1259,(R (R (R Z5064 u38 38) u84 84) u102 102),Z1259,Z1259⟩,⟨(R u36 Z2260 36),Z6015,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3096,(R Z6858 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z555 79),Z4142,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1381,(R Z5232 u84 84),Z1381,Z1381⟩,⟨(R u49 Z2515 49),Z6226,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3245 63),(R Z7128 u98 98),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4694,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1512,(R (R Z5512 u38 38) u102 102),Z1512,Z1512⟩,⟨(R u49 Z2707 49),Z6571,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3436,(R Z7338 u108 108),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3680,Z7686,(R u36 Z161 36)⟩,⟨Z1038,(R Z4965 u76 76),Z1038,Z1038⟩,⟨(R u104 Z2009 104),(R (R Z5804 u38 38) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2966,Z6777,Z2966,Z2966⟩⟩,⟨⟨(R u88 Z393 88),Z3868,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1291,Z5109,Z1291,Z1291⟩,⟨Z2339,(R Z6059 u94 94),Z2339,Z2339⟩,⟨(R u63 Z3127 63),(R Z6907 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,(R (R (R Z4218 u38 38) u84 84) u102 102),Z618,Z618⟩,⟨Z1403,(R Z5260 u84 84),Z1403,Z1403⟩,⟨Z2541,(R Z6307 u94 94),Z2541,Z2541⟩,⟨(R u63 Z3266 63),Z7185,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4754,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5554 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2764,(R Z6655 u108 108),Z2764,Z2764⟩,⟨Z3491,Z7396,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29142 ok29142)
