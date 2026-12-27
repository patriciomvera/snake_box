import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s32737 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 1062930883168141332) (lf 57349)) (node (lf 51131384569877) (lf 878304193461829676) (lf 51131384569877) (lf 51131384569877)) (node (lf 1116994424628641944) (lf 7822194192156302082076) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 12987084341976450596896) (lf 1098953083654496264) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 40134926082057) (lf 3424567) (lf 7674737337554715590692) (lf 40134926082057)) (node (lf 3020234789) (lf 119859854393416) (lf 3020234789) (lf 3020234789)) (node (lf 1035945575865442498) (lf 1008898681950765096) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117020816129425576) (lf 127556905590858) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13892722831) (lf 3195245) (lf 129749620326448) (lf 13892722831)) (node (lf 6862972516324592599178) (lf 6715317483540607893520) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033618231379) (lf 927836088755142700) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 7748461248061741924360) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 878296495538143256) (lf 127556636950588) (lf 954848892909928580)) (node (lf 133603213598867) (lf 1116971880479064080) (lf 133603213598867) (lf 133603213598867)) (node (lf 1117015867253227672) (lf 1117009263874179144) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16846315707) (lf 936825693676208140) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335435) (lf 3358995) (lf 9002947938064399990804) (lf 1335435)) (node (lf 990879889489084556) (lf 1116999921515298860) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8389107771) (lf 9150422815860589019164) (lf 8389107771) (lf 8389107771)) (node (lf 1876163) (lf 81370236289044) (lf 1876163) (lf 1876163))) (node (node (lf 756688309946753158) (lf 3162439) (lf 91263492030502) (lf 756688309946753158)) (node (lf 96218610196615) (lf 16913031292) (lf 96218610196615) (lf 96218610196615)) (node (lf 129207314800843) (lf 9298113868637915480104) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 7674476113383164837896) (lf 16846250155) (lf 16846250155))) (node (node (lf 82209907356971112272592904) (lf 3473785) (lf 127557442355248) (lf 82209907356971112272592904)) (node (lf 26941055082509) (lf 6420241635954756255760) (lf 26941055082509) (lf 26941055082509)) (node (lf 8929206032956583854226) (lf 8264961095818015064110) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1117027414004498644) (lf 9002902895471056437256) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7896026202252887867526) (lf 107212585173016) (lf 1044949475913236548) (lf 7896026202252887867526)) (node (lf 4094107685) (lf 6420241640352802766872) (lf 4094107685) (lf 4094107685)) (node (lf 120410684874907) (lf 119860995244116) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 1062977064804384780) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 9463472261) (lf 3522845) (lf 801730896981262372) (lf 9463472261)) (node (lf 1319055) (lf 107214598111286) (lf 1319055) (lf 1319055)) (node (lf 1597507) (lf 1134992876326748188) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 1062939679261450276) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 3211601) (lf 1044950573411614758) (lf 11476885643)) (node (lf 31339370061861) (lf 1117010368419266646) (lf 31339370061861) (lf 31339370061861)) (node (lf 131405666967751) (lf 8264925065921484406828) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135037413930598572) (lf 1044916486537379848) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1812111379) (lf 3539327) (lf 9002902918560800620594) (lf 1812111379)) (node (lf 129753983303820) (lf 8264925050528321617936) (lf 129753983303820) (lf 129753983303820)) (node (lf 14295916693) (lf 1135002771931398190) (lf 14295916693) (lf 14295916693)) (node (lf 2039929) (lf 7674512144379207122956) (lf 2039929) (lf 2039929))) (node (node (lf 101715631349909) (lf 954870333855924252) (lf 1044949476047454278) (lf 101715631349909)) (node (lf 93696104730989123407757334) (lf 100065759117336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 138553498501216) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 765693304540315668) (lf 974959) (lf 974959)))) (node (node (node (lf 10134560903) (lf 3522857) (lf 7674674287159932289060) (lf 10134560903)) (node (lf 1319069) (lf 927848738104918074) (lf 1319069) (lf 1319069)) (node (lf 116561454579844) (lf 783718698971414568) (lf 116561454579844) (lf 116561454579844)) (node (lf 6912794663) (lf 127555697631288) (lf 6912794663) (lf 6912794663))) (node (node (lf 6346382602072256233604) (lf 3490139) (lf 1044943976610185258) (lf 6346382602072256233604)) (node (lf 828755251310133384) (lf 1135043458626453624) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62127843434513) (lf 9150422824656682041388) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323242032) (lf 6789149491433807593480) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 46731190542357) (lf 927848735286345744) (lf 7748524324844804292664) (lf 46731190542357)) (node (lf 26941189365801) (lf 79172353982480) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134423) (lf 136351925076026) (lf 14430134423) (lf 14430134423)) (node (lf 136905641238713) (lf 7674611223571009454092) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537361547) (lf 107213658587176) (lf 9003002014245277368400) (lf 10537361547)) (node (lf 8120639543) (lf 8043708241229526974488) (lf 8120639543) (lf 8120639543)) (node (lf 1135030266232520860) (lf 1008926170815397978) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 7748434233061047418900) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 8117450179329202356244) (lf 155659)) (node (lf 85837127663781805736280084) (lf 927848737165393964) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665754) (lf 9297933718055750565916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821457) (lf 909804096918732812) (lf 17248821457) (lf 17248821457))) (node (node (lf 79791760605869320014209030) (lf 3391803) (lf 1044946175230820388) (lf 79791760605869320014209030)) (node (lf 125905424130181) (lf 136352529055816) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466157489704943750) (lf 113260972589096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 1062964968028889170) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892706439) (lf 3408241) (lf 945863679390810160) (lf 13892706439)) (node (lf 8633913991695749628042) (lf 702640714223419408) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 8265105209906579554348) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121131093) (lf 936823494652952584) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838675991) (lf 107212584845336) (lf 1062963868517138492) (lf 5838675991)) (node (lf 1089973376418857106) (lf 6862891440528599253016) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1794139) (lf 123152819290184) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 7674728317161321299980) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 9003001981259928535060) (lf 7158066364012550996100)) (node (lf 270351) (lf 878301994572759086) (lf 270351) (lf 270351)) (node (lf 4094009373) (lf 113260167282716) (lf 4094009373) (lf 4094009373)) (node (lf 1892547) (lf 945837291984273428) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 3375433) (lf 7674647266661679644710) (lf 2885787659)) (node (lf 6715398561535624495238) (lf 1008919579315667022) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053955576127045770) (lf 981877085260431400) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722712109) (lf 6051198663690790535176) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 114908697059469) (lf 3219847) (lf 1062970465587003440) (lf 114908697059469)) (node (lf 59926672416781) (lf 94567664025616) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132995624981) (lf 8264979110216524578862) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 1044949471886704648) (lf 8121147479) (lf 8121147479))) (node (node (lf 84626873552489231146975240) (lf 1135014318682636312) (lf 1044950575424880708) (lf 84626873552489231146975240)) (node (lf 7852204069) (lf 94568200896536) (lf 7852204069) (lf 7852204069)) (node (lf 9224371956933029675162) (lf 138552693194836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653533) (lf 6789140490831622602772) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 127554355068964) (lf 10000375941)) (node (lf 1826971) (lf 963877534855512118) (lf 1826971) (lf 1826971)) (node (lf 680003) (lf 6862963506918730334248) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 127554758107178) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957921293) (lf 3227987) (lf 93462515286058) (lf 24740957921293)) (node (lf 10920724719606218145800) (lf 119859854573658) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 131405532717199) (lf 6863008545114027376684) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584210991) (lf 6272631650169745866760) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 756694357259911184) (lf 1044956071775141938) (lf 10134659219)) (node (lf 26941189349415) (lf 819734301850910736) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443482325) (lf 117659958689846) (lf 16443482325) (lf 16443482325)) (node (lf 1693419988264583224) (lf 6789140486433576091660) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12416393365) (lf 1008913529384468508) (lf 9002956972751445442630) (lf 12416393365)) (node (lf 101717107859607) (lf 102264782405656) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890978005) (lf 8043735292514105196622) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105595) (lf 81367887380500) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355835527) (lf 3326251) (lf 882795691481989156) (lf 13355835527)) (node (lf 15100813465) (lf 1008908582051905594) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 9150368779262130241576) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 945863680263340100) (lf 15638257863) (lf 15638257863))) (node (node (lf 774704907278172292) (lf 3318163) (lf 1062977066817650730) (lf 774704907278172292)) (node (lf 1044936279962468488) (lf 6420151563962208682000) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192721) (lf 981879282807144492) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679251) (lf 74770817613832) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980732527781374738436) (lf 1008895936393117712) (lf 8707800052675719594040) (lf 83418980732527781374738436)) (node (lf 62125695688745) (lf 117657408552976) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101255893) (lf 9298276008120105762874) (lf 15101255893) (lf 15101255893)) (node (lf 17249018041) (lf 76969840869388) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698111123) (lf 954870334661230632) (lf 1044956073922625618) (lf 14698111123)) (node (lf 3825541145) (lf 8265123213309972791320) (lf 3825541145) (lf 3825541145)) (node (lf 794719) (lf 9298276029010826690656) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 7231952420594004721684) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 1044943975133790228) (lf 1204357)) (node (lf 121506572230805) (lf 981891932693938220) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001260044443) (lf 6863008536317934354460) (lf 138001260044443) (lf 138001260044443)) (node (lf 876645) (lf 1062926485121916940) (lf 876645) (lf 876645))) (node (node (lf 84122371432581) (lf 3350935) (lf 9002947946860493013028) (lf 84122371432581)) (node (lf 1026913085091496068) (lf 14362894422) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535120437257) (lf 123156577386536) (lf 44535120437257) (lf 44535120437257)) (node (lf 7181262891) (lf 129757942218847) (lf 7181262891) (lf 7181262891))) (node (node (lf 26939175854093) (lf 3506545) (lf 936857579513495600) (lf 26939175854093)) (node (lf 26941055131661) (lf 6715371526736136437776) (lf 26941055131661) (lf 26941055131661)) (node (lf 118211795902611) (lf 9150566939844758159404) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641320661) (lf 1098953083654209544) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10268893319) (lf 954870333587488792) (lf 129757942218812) (lf 10268893319)) (node (lf 3825623061) (lf 6346436649659320827928) (lf 3825623061) (lf 3825623061)) (node (lf 67626206978075) (lf 116562057658446) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727329366077) (lf 1044943974596919308) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483101701) (lf 3473689) (lf 1044926384021225508) (lf 2483101701)) (node (lf 778267) (lf 927848737299611694) (lf 778267) (lf 778267)) (node (lf 516155) (lf 123155772080156) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 1098959680724262932) (lf 1925283) (lf 1925283))) (node (node (lf 5033517067) (lf 3195211) (lf 127554489384998) (lf 5033517067)) (node (lf 8486322024707295297670) (lf 963886881576763476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028331806795) (lf 1116985074618597416) (lf 61028331806795) (lf 61028331806795)) (node (lf 13429788191944845590572) (lf 6567707497755597504520) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114909770817677) (lf 3441021) (lf 1099008059235991600) (lf 114909770817677)) (node (lf 59927477723149) (lf 8043555114444149587984) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327672045637) (lf 123156980039726) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 1044950571398348808) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428900450345598984) (lf 878297595318222876) (lf 1062977068562481220) (lf 10330428900450345598984)) (node (lf 7852236821) (lf 8264916047727113371672) (lf 7852236821) (lf 7852236821)) (node (lf 53332555817045) (lf 136353804124246) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606910172) (lf 7674584206371291693076) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 801730897652367396) (lf 13221666949)) (node (lf 2214830105) (lf 1008913531129298998) (lf 2214830105) (lf 2214830105)) (node (lf 1728707) (lf 7822194198753371848744) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 120952655151152) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887652997286160605188) (lf 3359063) (lf 1098971775351783466) (lf 9887652997286160605188)) (node (lf 128104447402149) (lf 1117015865977405536) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125265038) (lf 7896026213243641315372) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 738665109706276872) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 878297594512916496) (lf 1062950674377441336) (lf 12013723795)) (node (lf 91277957943849737030778894) (lf 9150404794865009737744) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443416725) (lf 138550679928886) (lf 16443416725) (lf 16443416725)) (node (lf 16712130805) (lf 8707601870102859120652) (lf 16712130805) (lf 16712130805))) (node (node (lf 6789122479188201341064) (lf 1116999920441557020) (lf 1099005865715728454) (lf 6789122479188201341064)) (node (lf 828762948696850582) (lf 1134990677303164952) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733455517) (lf 8265123242996786741326) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056439) (lf 990873288056373268) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7305658333200028598407) (lf 3506479) (lf 990882084149493796) (lf 7305658333200028598407)) (node (lf 303139) (lf 1116994973108994106) (lf 303139) (lf 303139)) (node (lf 56630687948871) (lf 9150404808059149271080) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 909835982755938374) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301739535) (lf 3473761) (lf 127555294609456) (lf 5301739535)) (node (lf 90068884532267570048622626) (lf 83572547584016) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12396716473473078771728) (lf 113261241024556) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846332147) (lf 127552476020744) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321931657349) (lf 1116982327450206224) (lf 9003002001051137835064) (lf 86321931657349)) (node (lf 62125695672337) (lf 136349106503696) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101255833) (lf 14630469704) (lf 15101255833) (lf 15101255833)) (node (lf 8389615707) (lf 127552744456204) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 1008913530189774888) (lf 1099005867192123484) (lf 8043618171440365453450)) (node (lf 12416639145) (lf 756690504137375772) (lf 12416639145) (lf 12416639145)) (node (lf 1843423) (lf 738665112055087112) (lf 1843423) (lf 1843423)) (node (lf 2105593) (lf 9002839851673342902292) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1204359) (lf 3440913) (lf 7748569341049868779540) (lf 1204359)) (node (lf 121506572181645) (lf 1008913530458210348) (lf 121506572181645) (lf 121506572181645)) (node (lf 137451504222362) (lf 837755297430192156) (lf 137451504222362) (lf 137451504222362)) (node (lf 106994141370981130044981282) (lf 81370236190740) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6198790635083801870468) (lf 3227973) (lf 1062977066414997540) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 15033983072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500754599946) (lf 8265069178910537269288) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726059) (lf 6051162634893771505672) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361882121) (lf 3375481) (lf 990906273405468720) (lf 44531361882121)) (node (lf 59926403964965) (lf 8264898028930557345808) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410953375891) (lf 1116987273641852972) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664461525) (lf 1044942874816839688) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429642899) (lf 981891931351760920) (lf 1044943978355015748) (lf 14429642899)) (node (lf 7852236851) (lf 92369177608216) (lf 7852236851) (lf 7852236851)) (node (lf 121510733439179) (lf 13825343566) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 8117504218126684389388) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 765702100633337892) (lf 4630618117)) (node (lf 778255) (lf 107214061568046) (lf 778255) (lf 778255)) (node (lf 2097336) (lf 8043708243428550230044) (lf 2097336) (lf 2097336)) (node (lf 1876069) (lf 909817291058266148) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3440975) (lf 7674737338654227218470) (lf 11476770955)) (node (lf 22542605918217) (lf 1135023667417153620) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929432590) (lf 6862972516317008347180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554371817700) (lf 7453151213295266594824) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 936836693155233932) (lf 3383707) (lf 127555294691378) (lf 936836693155233932)) (node (lf 130303739076749) (lf 9297933711458680799248) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308438262509879316) (lf 1008901981559586862) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781975) (lf 1099005861554978824) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893333) (lf 878304192388087836) (lf 7748542346939895201862) (lf 10268893333)) (node (lf 1499191) (lf 6715398552731947221016) (lf 1499191) (lf 1499191)) (node (lf 51133398294557) (lf 136354072559706) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 9002749779680795328532) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 1044932981091090468) (lf 2617319431)) (node (lf 6509830169) (lf 1135007172595253302) (lf 6509830169) (lf 6509830169)) (node (lf 11953940559313576148996) (lf 774711502401011752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 134148203995184) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321394720901) (lf 3490135) (lf 127554757820458) (lf 86321394720901)) (node (lf 101716168319113) (lf 136352529055856) (lf 101716168319113) (lf 101716168319113)) (node (lf 62127843434569) (lf 9297978762848117375020) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946225) (lf 8117306057544056471560) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161436819) (lf 878304191582781456) (lf 7748515317645549535288) (lf 14161436819)) (node (lf 96218677297294) (lf 837748703044780048) (lf 96218677297294) (lf 96218677297294)) (node (lf 12618104422856248672278) (lf 12482838586) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283625) (lf 1044926382410612748) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3959644179) (lf 819747502097350696) (lf 9003074068540780544074) (lf 3959644179)) (node (lf 1107986125593821334) (lf 123155503644696) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103322218653) (lf 1117005965339525198) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058960071049438) (lf 801722101559345172) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 40133852209157) (lf 3391797) (lf 7674728330355460833316) (lf 40133852209157)) (node (lf 1368227) (lf 1597512) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 11274879016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899561) (lf 127556637155398) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5301985295) (lf 3162467) (lf 1098979471933243440) (lf 5301985295)) (node (lf 96218878664843) (lf 9150269686876188377104) (lf 96218878664843) (lf 96218878664843)) (node (lf 123159329751184) (lf 11543642156) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315731) (lf 828737102253850632) (lf 16846315731) (lf 16846315731))) (node (node (lf 702645114753925252) (lf 734172511369134104) (lf 936856480001851452) (lf 702645114753925252)) (node (lf 3959873587) (lf 8265123208911926280208) (lf 3959873587) (lf 3959873587)) (node (lf 16711852185) (lf 16912449608) (lf 16711852185) (lf 16711852185)) (node (lf 16980599019) (lf 828739301277106188) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237069837) (lf 1135014319756378152) (lf 51129237069837) (lf 51129237069837)) (node (lf 136901614297257) (lf 756690506821730332) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843297) (lf 990866691188293640) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 936830091722719252) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1098959680723976212) (lf 90117)) (node (lf 51131384569869) (lf 94568939323436) (lf 51131384569869) (lf 51131384569869)) (node (lf 1531963) (lf 8264916049926136627228) (lf 1531963) (lf 1531963)) (node (lf 15101305041) (lf 666609717040283660) (lf 15101305041) (lf 15101305041))) (node (node (lf 79790579942186610048679940) (lf 3506487) (lf 1044943976207532068) (lf 79790579942186610048679940)) (node (lf 88255274378863047984037892) (lf 123156241842248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 963883583311200390) (lf 92366493515816) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355080093864) (lf 1062960569982378058) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 11745222795) (lf 3244397) (lf 134148203708464) (lf 11745222795)) (node (lf 8633913991695816810658) (lf 6862891436130552741904) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020456222141603906) (lf 9150512896649229615148) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389566579) (lf 1044936277746974728) (lf 8389566579) (lf 8389566579))) (node (node (lf 954848893111279748) (lf 878297595049787416) (lf 1062958370958917692) (lf 954848893111279748)) (node (lf 837769598262853778) (lf 1134986279256981520) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136353804877976) (lf 1135023662652096584) (lf 136353804877976) (lf 136353804877976)) (node (lf 16846250203) (lf 127552744554508) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1597579) (lf 3424531) (lf 8117513229723985657876) (lf 1597579)) (node (lf 990878240020267148) (lf 1135001675037114412) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 33539064438813) (lf 10469572636) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876131) (lf 882786897200971796) (lf 1876131) (lf 1876131))) (node (node (lf 756688309946753156) (lf 3211591) (lf 936839987327270950) (lf 756688309946753156)) (node (lf 127005338443943) (lf 954876383787122766) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410416439435) (lf 8265105207707556298792) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 8117197971152999383048) (lf 15772246187) (lf 15772246187))) (node (node (lf 82209907429036952849072140) (lf 3506553) (lf 1062964968028782640) (lf 82209907429036952849072140)) (node (lf 59926672416805) (lf 6715389541134645952528) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 819750797209681966) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 1044946173351772168) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1253401) (lf 1116982327987077144) (lf 8707800059272789360708) (lf 1253401)) (node (lf 4094107669) (lf 6715389545532692463640) (lf 4094107669) (lf 4094107669)) (node (lf 138003407790235) (lf 123159530176596) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180253) (lf 1099005861823414284) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10000343173) (lf 3359007) (lf 828752495148138532) (lf 10000343173)) (node (lf 1826977) (lf 13087719478) (lf 1826977) (lf 1826977)) (node (lf 565315) (lf 9298275991627431346204) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1098968476817285156) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624369291) (lf 3244369) (lf 1044956070969835558) (lf 13624369291)) (node (lf 26940786647049) (lf 1135024766928781398) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858267791) (lf 783720900679024684) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554371768492) (lf 8707529810309797806088) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 5570207763) (lf 878285499884830736) (lf 8117504239017405317170) (lf 5570207763)) (node (lf 1062944631225090188) (lf 783705507516235792) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330785941) (lf 102266795671606) (lf 121510330785941) (lf 121510330785941)) (node (lf 1693423836756623476) (lf 9002677717688710758412) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10805780629) (lf 963877533110681628) (lf 9002947965552190685254) (lf 10805780629)) (node (lf 101717107957927) (lf 8043600154838469885976) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718556701) (lf 16643981424) (lf 68725718556701) (lf 68725718556701)) (node (lf 974943) (lf 9002776801278559600660) (lf 974943) (lf 974943)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 1044936279626022948) (lf 11208302727)) (node (lf 15100813469) (lf 954870335869190202) (lf 15100813469) (lf 15100813469)) (node (lf 125357547602052) (lf 95668786282536) (lf 125357547602052) (lf 125357547602052)) (node (lf 13208400242012120989734) (lf 1098979471933562936) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 702640716170477700) (lf 3244381) (lf 1044946175633473578) (lf 702640716170477700)) (node (lf 1044936279962468516) (lf 5756068777307456864272) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62128917192777) (lf 11543314476) (lf 62128917192777) (lf 62128917192777)) (node (lf 111225898279995991998988336) (lf 747672308961034248) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1677893637) (lf 954870333050617872) (lf 1044943977549709368) (lf 1677893637)) (node (lf 26941189365777) (lf 1116971880478736400) (lf 26941189365777) (lf 26941189365777)) (node (lf 16577650887) (lf 138550948364346) (lf 16577650887) (lf 16577650887)) (node (lf 16712114361) (lf 1044928581433901068) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550643867) (lf 11275624488) (lf 1062977069367787600) (lf 12550643867)) (node (lf 31339772715033) (lf 927825093638864920) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135028616763703452) (lf 9150593986731289870426) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034801) (lf 1044932980017348628) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 1044942875622146068) (lf 77978150488493595035746308)) (node (lf 85837127663781805736280076) (lf 963864889196724268) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124558541550600218) (lf 95667980976156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101206689) (lf 945832893937762316) (lf 15101206689) (lf 15101206689))) (node (node (lf 79791760605869320014209028) (lf 3440955) (lf 8117504231320823922724) (lf 79791760605869320014209028)) (node (lf 774711505958748292) (lf 138551552344136) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535120453701) (lf 116559507521576) (lf 44535120453701) (lf 44535120453701)) (node (lf 8255283307) (lf 1098993765584724050) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892968591) (lf 3441009) (lf 990899676335603760) (lf 13892968591)) (node (lf 1417261) (lf 9150287701274697891856) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222074355730) (lf 963864885774172204) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389566549) (lf 990866690986704904) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838921751) (lf 10939990040) (lf 1098992666072973372) (lf 5838921751)) (node (lf 8929061901273685835922) (lf 85772107743256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 1135030259721961544) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558125) (lf 1044942875085275148) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1089541) (lf 3375385) (lf 1099005862360285204) (lf 1089541)) (node (lf 778273) (lf 107214061240366) (lf 778273) (lf 778273)) (node (lf 8389107757) (lf 116558702215196) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 990873288258060308) (lf 1892515) (lf 1892515))) (node (node (lf 5033271307) (lf 3457353) (lf 1044932981225308198) (lf 5033271307)) (node (lf 8486322024707362447522) (lf 113262784806990) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053962173196812426) (lf 1008898683024703528) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930605) (lf 6124985639985762959368) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697059465) (lf 3375485) (lf 1098999263142838320) (lf 114908697059465)) (node (lf 33538124849165) (lf 7600833256674315042832) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135158341) (lf 11677532206) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 8707800026287440527368) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330320810210796666888) (lf 878294296783290396) (lf 9002956971651933814852) (lf 10330320810210796666888)) (node (lf 7852204053) (lf 7600833261072361553944) (lf 7852204053) (lf 7852204053)) (node (lf 9224371956933029609626) (lf 119861129461846) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131228) (lf 738671706776043540) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074117765) (lf 3522847) (lf 1062939679261065252) (lf 11074117765)) (node (lf 1237135) (lf 981884785264377910) (lf 1237135) (lf 1237135)) (node (lf 1614019) (lf 774711499716657192) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1062942977796333610) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887652990688889487364) (lf 3277139) (lf 936842186350526506) (lf 9887652990688889487364)) (node (lf 10920724719606218129416) (lf 1117012567442522202) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8781650092566125297862) (lf 819749695013699628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449731119) (lf 738665108900970504) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 878294295977984016) (lf 1099005864373551154) (lf 10403094675)) (node (lf 26941189316623) (lf 100065222246416) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832803989) (lf 123157516910646) (lf 14832803989) (lf 14832803989)) (node (lf 1693423836756623416) (lf 738667308729532428) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10805780617) (lf 89620667564060) (lf 1044956073117319238) (lf 10805780617)) (node (lf 135802102669479) (lf 9297996766251510611992) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218715) (lf 8265096221399022469198) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 882786895388868628) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 891802890870947876) (lf 11208417415)) (node (lf 1319057) (lf 1008913531397734458) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 9297942731852075089960) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 990899676537126980) (lf 15638257831) (lf 15638257831))) (node (node (lf 774704907479523460) (lf 3375457) (lf 1099005863836680234) (lf 774704907479523460)) (node (lf 1044936279962452104) (lf 6715299469142098378768) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12396716473473078771784) (lf 1008900880974020652) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7852679219) (lf 882780298319101960) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321931657363) (lf 1008913528579162128) (lf 9002947957855609290808) (lf 86321931657363)) (node (lf 62125695688721) (lf 119856431841296) (lf 62125695688721) (lf 62125695688721)) (node (lf 16711868629) (lf 13825065032) (lf 16711868629) (lf 16711868629)) (node (lf 16712016057) (lf 882782497342357516) (lf 16712016057) (lf 16712016057))) (node (node (lf 12550627467) (lf 963877533915988008) (lf 9003002015344788996178) (lf 12550627467)) (node (lf 8120639529) (lf 1008889886931681304) (lf 8120639529) (lf 8120639529)) (node (lf 778331) (lf 630578720997998600) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 7674674278363839266836) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 9002902902068126203924) (lf 1335429)) (node (lf 121506572230797) (lf 1008900880973791267) (lf 121506572230797) (lf 121506572230797)) (node (lf 102816283967642) (lf 100066027552796) (lf 102816283967642) (lf 102816283967642)) (node (lf 876647) (lf 1098955282677751820) (lf 876647) (lf 876647))) (node (node (lf 92918464454789) (lf 3547567) (lf 9002956954059747770404) (lf 92918464454789)) (node (lf 1026915284114751620) (lf 14631067738) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477224663142154248) (lf 11275206696) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16040960235) (lf 134155988795487) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854089) (lf 3539313) (lf 127556636950576) (lf 26939175854089)) (node (lf 59926672416811) (lf 6862945479326081286160) (lf 59926672416811) (lf 59926672416811)) (node (lf 133605361361107) (lf 1008900882047959084) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664576213) (lf 7674728314962298044424) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282175639) (lf 963859940656201752) (lf 134155988795452) (lf 12282175639)) (node (lf 7852204083) (lf 6420223625954293252120) (lf 7852204083) (lf 7852204083)) (node (lf 67626072694859) (lf 117661569302606) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329235005) (lf 8707754992490189996044) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630585349) (lf 3490073) (lf 9002758795676143108132) (lf 4630585349)) (node (lf 188431) (lf 954870335063883822) (lf 188431) (lf 188431)) (node (lf 516151) (lf 10469900316) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 90166329212964) (lf 1990851) (lf 1990851))) (node (node (lf 80396297311661228071944203) (lf 3244363) (lf 1062940778772791334) (lf 80396297311661228071944203)) (node (lf 1384489) (lf 1008922877850550356) (lf 1384489) (lf 1384489)) (node (lf 61028197556295) (lf 1134999473396514856) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788193594314358828) (lf 6789068426640514777096) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 114909770817673) (lf 3506557) (lf 828760191998033970) (lf 114909770817673)) (node (lf 95119232770189) (lf 8264916043329066860560) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995510293) (lf 11677859886) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 9002956938666584981512) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330428900450345582600) (lf 819744752848519196) (lf 1099005865581510724) (lf 10330428900450345582600)) (node (lf 7852040213) (lf 774702706307989528) (lf 7852040213) (lf 7852040213)) (node (lf 68725987057755) (lf 138552827412566) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054703836) (lf 8117306064141126238228) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221798021) (lf 3260709) (lf 7231925407792333471780) (lf 13221798021)) (node (lf 2214830097) (lf 100066497790006) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 7895981175048344272936) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 15569772592) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720907) (lf 3408215) (lf 801734196187250730) (lf 86321394720907)) (node (lf 101716168335497) (lf 1135030262339436640) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092016033906830) (lf 8264961094718503436332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 7305649318299359805448) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 819744752043212816) (lf 1098979471933276216) (lf 14161207443)) (node (lf 96218744414351) (lf 9297978747454954586128) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 8265123229802647207990) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554745) (lf 9002749775282748817420) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1044949476315889738) (lf 1269787)) (node (lf 1107986675685277862) (lf 116558433779736) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 139103053766813) (lf 9150566958536455831630) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 127553281327124) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1122313) (lf 3178801) (lf 127554355167268) (lf 1122313)) (node (lf 319523) (lf 1116999922454822970) (lf 319523) (lf 319523)) (node (lf 47834057990151) (lf 102265856147496) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 945864778902454335) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154239499) (lf 3490145) (lf 1098976173398310960) (lf 3154239499)) (node (lf 90068884478223274941366282) (lf 7600743184681767469072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085573265) (lf 116559775957036) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662547) (lf 801715504489578504) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525703317) (lf 1116999919636250640) (lf 1062977067757174840) (lf 117108525703317)) (node (lf 62125695639569) (lf 138548129792016) (lf 62125695639569) (lf 62125695639569)) (node (lf 16711868569) (lf 15033172040) (lf 16711868569) (lf 16711868569)) (node (lf 8389615675) (lf 1062926485121531916) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 92369916395560) (lf 9003074078436385194076) (lf 1286173)) (node (lf 12416639129) (lf 92369446043676) (lf 12416639129) (lf 12416639129)) (node (lf 1827035) (lf 891787499385962504) (lf 1827035) (lf 1827035)) (node (lf 2105569) (lf 882786895388966932) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1335431) (lf 3457297) (lf 8117504222524730900500) (lf 1335431)) (node (lf 720662262378037388) (lf 94568939651116) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1126002723126591642) (lf 102265050841116) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892581) (lf 801722103908155412) (lf 1892581) (lf 1892581))) (node (node (lf 684626317392527492) (lf 3260741) (lf 1099005863434027044) (lf 684626317392527492)) (node (lf 88859811120682653817520134) (lf 1335408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328513094792527882) (lf 927833889731887144) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943819) (lf 630578717843881992) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398541) (lf 3408249) (lf 127557308121136) (lf 44533509398541)) (node (lf 59927477723179) (lf 756683909751963664) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605092909203) (lf 1135001672419770412) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618513108) (lf 9002893888271801679880) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12282159239) (lf 1008895936929988632) (lf 9002902928456405270596) (lf 12282159239)) (node (lf 3422855189) (lf 8264898033328603856920) (lf 3422855189) (lf 3422855189)) (node (lf 138003542139091) (lf 136353267253326) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 1044949472155140108) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2483200005) (lf 3391773) (lf 7674611236765148987428) (lf 2483200005)) (node (lf 86441664369572614215221262) (lf 1116999921649516590) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 17181376672) (lf 1008892085954936860) (lf 17181376672) (lf 17181376672)) (node (lf 7852630117) (lf 945846088077295652) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 3457359) (lf 1044946175365038118) (lf 13624254603)) (node (lf 31339370061863) (lf 981902379597906006) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912858300615) (lf 783720897994670124) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135037413930598572) (lf 7674512142180183867400) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 936836693155233928) (lf 3441023) (lf 1062947375842558002) (lf 936836693155233928)) (node (lf 95119165653132) (lf 6715398548333900709904) (lf 95119165653132) (lf 95119165653132)) (node (lf 14832804051) (lf 9150593962542034059310) (lf 14832804051) (lf 14832804051)) (node (lf 16577781943) (lf 6051198665889813790732) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893321) (lf 107212853280796) (lf 9002920943954426413126) (lf 10268893321)) (node (lf 31339772796967) (lf 95667712540696) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 138553095848026) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 747678906030800916) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4764803079) (lf 3227943) (lf 8707664933691781955620) (lf 4764803079)) (node (lf 6509830161) (lf 1135014320695902262) (lf 6509830161) (lf 6509830161)) (node (lf 97926681115941660810297348) (lf 9150359772062875484200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 127555294978098) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95117487743109) (lf 3539287) (lf 1062942977796046890) (lf 95117487743109)) (node (lf 128105521160357) (lf 138549404860528) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523123217) (lf 102266124582956) (lf 44535523123217) (lf 44535523123217)) (node (lf 70926084186161) (lf 1044925282630533128) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7748434236364146507923) (lf 107212047974416) (lf 1044942878038065208) (lf 7748434236364146507923)) (node (lf 130853629149350) (lf 9150422809263519252496) (lf 130853629149350) (lf 130853629149350)) (node (lf 12618104422856248573974) (lf 1135009369000837178) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018101) (lf 8707610877302113878028) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107389979) (lf 878301994170105896) (lf 8117513262709334491216) (lf 6107389979)) (node (lf 1515577) (lf 10201464856) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 8265123246295321624660) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105473) (lf 7231925398996240449556) (lf 2105473) (lf 2105473)))) (node (node (node (lf 22541666230281) (lf 3424565) (lf 1044942876695887908) (lf 22541666230281)) (node (lf 1400995) (lf 113262784528456) (lf 1400995) (lf 1400995)) (node (lf 127008023109831) (lf 927833887450136616) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355080093924) (lf 1062958370959122502) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9731956875) (lf 3342691) (lf 114354578489392) (lf 9731956875)) (node (lf 129204361732267) (lf 9297843639466133225488) (lf 129204361732267) (lf 129204361732267)) (node (lf 123159329751184) (lf 136350985551916) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315699) (lf 7231952413996934955016) (lf 16846315699) (lf 16846315699))) (node (node (lf 7822122132367603810436) (lf 878287699444989976) (lf 127556502716476) (lf 7822122132367603810436)) (node (lf 3691405331) (lf 1008885488885170192) (lf 3691405331) (lf 3691405331)) (node (lf 16711950489) (lf 963883575726948424) (lf 16711950489) (lf 16711950489)) (node (lf 16980599003) (lf 8707691942095406694412) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537319477261) (lf 819749701120606252) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416524441) (lf 6715389547731715719196) (lf 12416524441) (lf 12416524441)) (node (lf 12987084341976450695248) (lf 127552476405768) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3227907) (lf 945837291111677972) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 7674728321559367811092) (lf 155653)) (node (lf 85835946946058649289785356) (lf 11544059948) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 94902964506261946789871642) (lf 774704905331245084) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 17248821469) (lf 738667311078342668) (lf 17248821469) (lf 17248821469))) (node (node (lf 79791760605864921497911300) (lf 3522871) (lf 8707755005684329529380) (lf 79791760605864921497911300)) (node (lf 95119098552453) (lf 123158389325896) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035941177349128326) (lf 1116985074618269736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080077480) (lf 990907373118521426) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 13892706443) (lf 3285391) (lf 891820483057057840) (lf 13892706443)) (node (lf 8633859947400709554314) (lf 85771570872336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102157552558725185994768402) (lf 8265096202707324796972) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 882780298319200264) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 878301993096364056) (lf 990906273405468732) (lf 1237015)) (node (lf 1089973376620322978) (lf 9298275985030361579536) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 136354475983000) (lf 1117010363385823304) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846119099) (lf 1062926485121630220) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335443) (lf 3490067) (lf 9002956945263654748180) (lf 1335443)) (node (lf 990879889489035404) (lf 1135014320024813612) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 68723570860077) (lf 1008892084880998428) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925351) (lf 891794096455729172) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3227975) (lf 127554489286694) (lf 1138699)) (node (lf 100617059360903) (lf 963883583041880142) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173398212802) (lf 963862686750916648) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1941613) (lf 1044912088490803208) (lf 1941613) (lf 1941613))) (node (node (lf 82209907429036952849072136) (lf 3539321) (lf 1098993765584617520) (lf 82209907429036952849072136)) (node (lf 33538393350157) (lf 6862963493724590800912) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132995625029) (lf 9150404811357684154414) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982748884) (lf 9002920909869565952008) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 31337759301641) (lf 1116999920173121560) (lf 9002947964452679057476) (lf 31337759301641)) (node (lf 7852236857) (lf 6862963498122637312024) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956933029675210) (lf 14227996756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719085) (lf 738671705970737172) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074084997) (lf 3408159) (lf 90163980402724) (lf 11074084997)) (node (lf 1269911) (lf 927848737836482614) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 6420241649148895789096) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1098969576328912934) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3342673) (lf 1062977066549215270) (lf 13624500363)) (node (lf 31338833158153) (lf 1008926176385433690) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717255) (lf 9150368781461153497132) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 9002677715489687502856) (lf 1957999) (lf 1957999))) (node (node (lf 5570453523) (lf 734172510832263184) (lf 9002947954557074407474) (lf 5570453523)) (node (lf 129753983254668) (lf 9150368766067990708240) (lf 129753983254668) (lf 129753983254668)) (node (lf 134704470319253) (lf 12214403126) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259515448) (lf 6272631652368769122316) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 101715094446217) (lf 981891931620196380) (lf 8117513257211776352326) (lf 101715094446217)) (node (lf 101717107957911) (lf 819738702581776408) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492374438441861204) (lf 16912449648) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 909407) (lf 801722100888240148) (lf 909407) (lf 909407)))) (node (node (node (lf 13355786375) (lf 3244331) (lf 8707691955289546227748) (lf 13355786375)) (node (lf 10805780625) (lf 963877535123947578) (lf 10805780625) (lf 10805780625)) (node (lf 1026937276495052932) (lf 8264925063722461151272) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 107758515421244) (lf 16040927463) (lf 16040927463))) (node (node (lf 774698310208405636) (lf 3277149) (lf 1044949474168406058) (lf 774698310208405636)) (node (lf 1044928033423917192) (lf 6198790635077291409424) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750363153) (lf 927836086473392172) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577380161132323012656) (lf 1044926382142177288) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 5704458261) (lf 963877532305375248) (lf 8117504242315940200504) (lf 5704458261)) (node (lf 62125695688749) (lf 113259361976336) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430036119) (lf 9150566947541339553850) (lf 14430036119) (lf 14430036119)) (node (lf 17249018089) (lf 8707628891700623392780) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698127515) (lf 13087604776) (lf 1099005866386817104) (lf 14698127515)) (node (lf 66524279136297) (lf 8265096191712208519192) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135030266232471708) (lf 1117015860944175200) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658034785) (lf 9002812830075578630164) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 9002893894868871446548) (lf 1106053)) (node (lf 85837127663781805736230924) (lf 963877534184423468) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 102816351084699) (lf 783712104586002460) (lf 102816351084699) (lf 102816351084699)) (node (lf 9445746397716005126304) (lf 990868890211549196) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 84122371432583) (lf 3506491) (lf 1044949473765752868) (lf 84122371432583)) (node (lf 1026915284316102818) (lf 13826023502) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 40136939708425) (lf 117659019165736) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 127558113550428) (lf 7315742795) (lf 7315742795))) (node (node (lf 7600842263877932630150) (lf 3457393) (lf 127556502716464) (lf 7600842263877932630150)) (node (lf 26941055131685) (lf 6346436645261274316816) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410953392339) (lf 9150548925446248644652) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 127552476119048) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 84023517546404981246148614) (lf 13087473688) (lf 127558113525820) (lf 84023517546404981246148614)) (node (lf 4094107699) (lf 702645112269930520) (lf 4094107699) (lf 4094107699)) (node (lf 51133398278171) (lf 136347495825480) (lf 51133398278171) (lf 51133398278171)) (node (lf 70926889492541) (lf 8707745985290935238668) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 872488965) (lf 3408153) (lf 9003074038853966594068) (lf 872488965)) (node (lf 221207) (lf 11678277678) (lf 221207) (lf 221207)) (node (lf 8389107741) (lf 117658213859356) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 127553281712148) (lf 1990891) (lf 1990891))) (node (node (lf 2885902347) (lf 3490121) (lf 9002812839971183280166) (lf 2885902347)) (node (lf 8486285992611741450374) (lf 1117005970372755534) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 9150593959243499175976) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144620) (lf 6272559592575707807752) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 88520417976457) (lf 3391869) (lf 129757942218800) (lf 88520417976457)) (node (lf 59927477723173) (lf 7822194185559232315408) (lf 59927477723173) (lf 59927477723173)) (node (lf 46734814781461) (lf 95665028399150) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 9002947931467330224136) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345598996) (lf 774708756574732316) (lf 1044956072983101508) (lf 10330428900450345598996)) (node (lf 4093943829) (lf 7895981166252251250712) (lf 4093943829) (lf 4093943829)) (node (lf 9224371956382669815962) (lf 123159664394326) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975724) (lf 7231862348601457147924) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 1098968476816900132) (lf 13221601413)) (node (lf 999887088542466190) (lf 981891933365026870) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1630403) (lf 94569274638376) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1098971775352168490) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887652997286160605194) (lf 3293523) (lf 127554757722154) (lf 9887652997286160605194)) (node (lf 101716168335525) (lf 1135026965952036954) (lf 101716168335525) (lf 101716168335525)) (node (lf 8191291231262545068174) (lf 100067101294636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943823) (lf 6567779555349635563528) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013707411) (lf 774708755769425936) (lf 990893079265771576) (lf 12013707411)) (node (lf 91277957943850287122169870) (lf 8264961079325340647440) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443416773) (lf 12214730806) (lf 16443416773) (lf 16443416773)) (node (lf 1693423836756607032) (lf 7674584201973245181964) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 12416458905) (lf 107212853608476) (lf 9003002008747719229510) (lf 12416458905)) (node (lf 100617327796375) (lf 10201137176) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890977949) (lf 8043744299713359953998) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 936830091722620948) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355901063) (lf 3440943) (lf 909817289648865316) (lf 13355901063)) (node (lf 15100813457) (lf 102265521045562) (lf 15100813457) (lf 15100813457)) (node (lf 56630151028807) (lf 100066832859176) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911047) (lf 127556502937668) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3408225) (lf 97860561813552) (lf 1171471)) (node (lf 1400875) (lf 6862873421732043227152) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 94565516771372) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7718199347) (lf 891787497708060680) (lf 7718199347) (lf 7718199347))) (node (node (lf 117108257235091) (lf 89619862257680) (lf 9002956965054864048184) (lf 117108257235091)) (node (lf 26941055115281) (lf 123154966773776) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430150809) (lf 14227767368) (lf 14430150809) (lf 14430150809)) (node (lf 9445854497302812360888) (lf 936825693676109836) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698111115) (lf 981891932425502760) (lf 1099005866521034834) (lf 14698111115)) (node (lf 8120639513) (lf 1116976278525575192) (lf 8120639513) (lf 8120639513)) (node (lf 778327) (lf 666607518017028104) (lf 778327) (lf 778327)) (node (lf 2105597) (lf 7748461254658811691028) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 7748542319452104507412) (lf 1597573)) (node (lf 88521223348365) (lf 1008900885470511148) (lf 88521223348365) (lf 88521223348365)) (node (lf 137451504287914) (lf 819740901605031964) (lf 137451504287914) (lf 137451504287914)) (node (lf 942183) (lf 738671709124853780) (lf 942183) (lf 942183))) (node (node (lf 92919001325701) (lf 3178821) (lf 1044956070835617828) (lf 92919001325701)) (node (lf 1368103) (lf 14631329882) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 136350717116456) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 1099008059235991647) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398543) (lf 3277173) (lf 127556905418800) (lf 44533509398543)) (node (lf 33538124898341) (lf 756683907067609104) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410819158163) (lf 9150593961442522431532) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028069) (lf 7748515291257270468616) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429659287) (lf 963877532842246168) (lf 1099008059235991612) (lf 14429659287)) (node (lf 4094058533) (lf 6715371531134182948888) (lf 4094058533) (lf 4094058533)) (node (lf 67626072629275) (lf 119860592590926) (lf 67626072629275) (lf 67626072629275)) (node (lf 68726792364093) (lf 1044946173620207628) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409392645) (lf 3522841) (lf 765702099828031524) (lf 1409392645)) (node (lf 516119) (lf 963877534318641198) (lf 516119) (lf 516119)) (node (lf 516143) (lf 136349911810076) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 882795693293994020) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3342667) (lf 1098969576328626214) (lf 9597722763)) (node (lf 26940786663461) (lf 116561319690324) (lf 26940786663461) (lf 26940786663461)) (node (lf 43435743043599) (lf 9298275998224501112872) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639725) (lf 666607515668217864) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 720655664502898824) (lf 3539325) (lf 9002839868166017318962) (lf 720655664502898824)) (node (lf 130303739125925) (lf 774698308261478416) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327672045589) (lf 136351119769646) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 1044956068956569608) (lf 16712130743) (lf 16712130743))) (node (node (lf 84122774184073) (lf 878301993364799516) (lf 9003074065242245660740) (lf 84122774184073)) (node (lf 11363464596172407341076) (lf 9150359763266782461976) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 53332555816989) (lf 123159932829786) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609204256988) (lf 1044925283435839508) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1105927) (lf 3309861) (lf 7305712384087305895972) (lf 1105927)) (node (lf 6509830173) (lf 107214598438966) (lf 6509830173) (lf 6509830173)) (node (lf 11953940565910847266882) (lf 8043555127638289121320) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16443547845) (lf 15570034736) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743115) (lf 3424599) (lf 828755793951522858) (lf 95117487743115)) (node (lf 128105521160359) (lf 1135030264486920288) (lf 128105521160359) (lf 128105521160359)) (node (lf 1712209) (lf 819749697698054188) (lf 1712209) (lf 1712209)) (node (lf 16040714415) (lf 7453223270889304653832) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 878301992559493136) (lf 7305793459875714990136) (lf 12013756563)) (node (lf 131403384971431) (lf 102264245534736) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002017000365523092) (lf 9298167919530025418806) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130793) (lf 747674507984289804) (lf 16712130793) (lf 16712130793))) (node (node (lf 3959660571) (lf 774711505823563816) (lf 1062977068965134410) (lf 3959660571)) (node (lf 1107986675685277846) (lf 117657945423896) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 139103322218709) (lf 9150593980134220103758) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023663) (lf 1062930883168043028) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13745036271623) (lf 3244337) (lf 1062939679261163556) (lf 13745036271623)) (node (lf 352291) (lf 1135009371618508858) (lf 352291) (lf 352291)) (node (lf 98530627489893313900199942) (lf 8264979106917989695528) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 945864779774967878) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301723147) (lf 3514795) (lf 936849882931986480) (lf 5301723147)) (node (lf 90068884532266470469812234) (lf 8264825971336519286800) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15034097870) (lf 117659287601196) (lf 15034097870) (lf 15034097870)) (node (lf 16443662515) (lf 1044932979212042248) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108257235077) (lf 1134996725959720976) (lf 9003074058645175894072) (lf 117108257235077)) (node (lf 11215841098488869093392) (lf 927820695592353808) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711950549) (lf 917576) (lf 16711950549) (lf 16711950549)) (node (lf 8255135803) (lf 7674647252368028483596) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944730714125) (lf 107213658914856) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622839) (lf 7822176177757792567324) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 909801897895477256) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 891794094777925652) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597575) (lf 3490065) (lf 1044949472692011028) (lf 1597575)) (node (lf 8117288054694580748428) (lf 107213927350316) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094124077) (lf 8264979100320919928860) (lf 4094124077) (lf 4094124077)) (node (lf 1925349) (lf 828743701672427540) (lf 1925349) (lf 1925349))) (node (node (lf 756683911430455428) (lf 3293509) (lf 9003074047650059616292) (lf 756683911430455428)) (node (lf 88859811120685952352403462) (lf 1597552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328519691862294538) (lf 8265096200508301541416) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943787) (lf 630578718649188360) (lf 16040943787) (lf 16040943787))) (node (node (lf 26940249612297) (lf 3424633) (lf 1062963868517138480) (lf 26940249612297)) (node (lf 59926403964941) (lf 9150341744470226436112) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056162730178) (lf 9298276000423524368428) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982863588) (lf 7748524298456525225992) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642887) (lf 1008913529116033048) (lf 9002920942854914785348) (lf 14429642887)) (node (lf 7852154917) (lf 756688307798474776) (lf 7852154917) (lf 7852154917)) (node (lf 138003542139083) (lf 138552290541646) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792886373586534460) (lf 8707800028486463782924) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630683653) (lf 3440925) (lf 1044928583044513828) (lf 4630683653)) (node (lf 1319067) (lf 837769597188259894) (lf 1319067) (lf 1319067)) (node (lf 2097312) (lf 9298167905236374257692) (lf 2097312) (lf 2097312)) (node (lf 7315693637) (lf 990882084351082532) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3490127) (lf 1044949473899970598) (lf 11476787339)) (node (lf 26940786663433) (lf 1008923977362178134) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405666967755) (lf 95669054717996) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307833233580) (lf 7748299118475156291592) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936836693155217544) (lf 3473791) (lf 1098976173398392882) (lf 936836693155217544)) (node (lf 129753983303844) (lf 783705504831881232) (lf 129753983303844) (lf 129753983303844)) (node (lf 14295916741) (lf 9298167915131978907694) (lf 14295916741) (lf 14295916741)) (node (lf 16577650871) (lf 666609713886167052) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393367) (lf 13087506460) (lf 7748569368537659473990) (lf 12416393367)) (node (lf 93694038668630720082395158) (lf 783709905562746904) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057749) (lf 15033303136) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007727) (lf 1044926382947483668) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 9002812838871671652388) (lf 4765048839)) (node (lf 10805813401) (lf 107214866546746) (lf 10805813401) (lf 10805813401)) (node (lf 11953940565910645915652) (lf 9297933724652820332584) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 1098976173398679602) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 3359067) (lf 1098971775351881770) (lf 95118293082253)) (node (lf 128104447385737) (lf 138551552344176) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192783) (lf 8264979109117012951084) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 8707601867903835865096) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1220629) (lf 10939924496) (lf 9002893914660080746552) (lf 1220629)) (node (lf 130853629149326) (lf 9664266256) (lf 130853629149326) (lf 130853629149326)) (node (lf 14430134471) (lf 123157785346106) (lf 14430134471) (lf 14430134471)) (node (lf 141303956283577) (lf 765688905688498188) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85232590957988797898440714) (lf 878304193193394216) (lf 1044950576230187088) (lf 85232590957988797898440714)) (node (lf 3825655849) (lf 136349643374616) (lf 3825655849) (lf 3825655849)) (node (lf 1135030266232520916) (lf 8265123247394833252438) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658067577) (lf 7305712375291212873748) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 40133852274697) (lf 3359031) (lf 8707745998485074772004) (lf 40133852274697)) (node (lf 1466531) (lf 116561319460936) (lf 1466531) (lf 1466531)) (node (lf 118211393151111) (lf 954855485617012776) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117020816129425576) (lf 1098987168514957382) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9731956871) (lf 3424615) (lf 120952453562416) (lf 9731956871)) (node (lf 102815948431499) (lf 6198808649475800924176) (lf 102815948431499) (lf 102815948431499)) (node (lf 15034097808) (lf 138550008840236) (lf 15034097808) (lf 15034097808)) (node (lf 16309182643) (lf 7305739390291907379208) (lf 16309182643) (lf 16309182643))) (node (node (lf 954848893111279762) (lf 878294296514854936) (lf 1062957271447273532) (lf 954848893111279762)) (node (lf 102816619585683) (lf 9150593946049359642640) (lf 102816619585683) (lf 102816619585683)) (node (lf 136354475983060) (lf 1117005965339246664) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980598971) (lf 882782497342455820) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 878301994438541356) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622825) (lf 774704902646890524) (lf 16711622825) (lf 16711622825)) (node (lf 12987084341976450695200) (lf 1062924286098661384) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3285391) (lf 990873288056471572) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90119) (lf 3211529) (lf 7748515297854340235284) (lf 90119)) (node (lf 85837127537679366701088780) (lf 13087637548) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 94905178124558541550665770) (lf 9150359765465805717532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101304993) (lf 891789698409218060) (lf 15101304993) (lf 15101304993))) (node (node (lf 79791760605869319544422404) (lf 3359035) (lf 9002902910864219226148) (lf 79791760605869319544422404)) (node (lf 125905692598437) (lf 13087146056) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575395639430) (lf 1134999473396187176) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 127557442461778) (lf 1925227) (lf 1925227))) (node (node (lf 11745222791) (lf 3375473) (lf 936856480001851440) (lf 11745222791)) (node (lf 8633913990596238000266) (lf 8264843985735028801552) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438002440724053245970) (lf 954857686519414828) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389599349) (lf 891787497708158984) (lf 8389599349) (lf 8389599349))) (node (node (lf 3691192343) (lf 878304192119652376) (lf 127557308121148) (lf 3691192343)) (node (lf 1089971177395601554) (lf 6346382606463792283672) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 136354475966616) (lf 1008926169741606984) (lf 136354475966616) (lf 136354475966616)) (node (lf 2072701) (lf 1098955282677465100) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3326229) (lf 1044956069761875988) (lf 1597587)) (node (lf 270359) (lf 819750800632234030) (lf 270359) (lf 270359)) (node (lf 68723570860061) (lf 1134992876326420508) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 909808494965243924) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3293511) (lf 801731997163995174) (lf 1006739467)) (node (lf 127005875364007) (lf 981897981551394894) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982089117834) (lf 8265123222106065813544) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930667) (lf 8707493781512778776584) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 79724190736521) (lf 3187075) (lf 127558113525808) (lf 79724190736521)) (node (lf 59927477755949) (lf 774698305577123856) (lf 59927477755949) (lf 59927477755949)) (node (lf 64327672045651) (lf 102266258800686) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 8117504215927661133832) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 1134996726496591896) (lf 8117513256112264724548) (lf 31337759285257)) (node (lf 3825508373) (lf 774702703623634968) (lf 3825508373) (lf 3825508373)) (node (lf 8191345281055680184474) (lf 136353669906516) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 6567779561946705330196) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221568645) (lf 3440927) (lf 936838887815643172) (lf 13221568645)) (node (lf 1269903) (lf 954870335600754742) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 6715389554328785485864) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 909820589593149482) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3162451) (lf 1099005863568244774) (lf 1155085)) (node (lf 31339370061833) (lf 119857707090010) (lf 31339370061833) (lf 31339370061833)) (node (lf 113813078204559) (lf 9297942734051098345516) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 6125057697579801018376) (lf 7584211023) (lf 7584211023))) (node (node (lf 82814444134824463330082835) (lf 878287698908119056) (lf 9002956961756329164850) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 9297942718657935556624) (lf 1433647) (lf 1433647)) (node (lf 14832804037) (lf 1135007169977581622) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259515448) (lf 738667307924226060) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268876937) (lf 1008895937198424092) (lf 1044950575559098438) (lf 10268876937)) (node (lf 135802102669491) (lf 9150404799263056248856) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839366271999406669852) (lf 138555109113976) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 115457138689183988937637950) (lf 828743699055116308) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11208351879) (lf 3309867) (lf 9002839860469435924516) (lf 11208351879)) (node (lf 1319065) (lf 981891933633462330) (lf 1319065) (lf 1319065)) (node (lf 1026937276495052932) (lf 783718701655769128) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 134148203995196) (lf 16577798375) (lf 16577798375))) (node (node (lf 774704907479523466) (lf 3293533) (lf 8707800044979138199594) (lf 774704907479523466)) (node (lf 8560118005452542083208) (lf 6346364587667236257808) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 62127843385361) (lf 954857684640268332) (lf 62127843385361) (lf 62127843385361)) (node (lf 1990771) (lf 1044928581165465608) (lf 1990771) (lf 1990771))) (node (node (lf 5704491029) (lf 981891930814890000) (lf 1044949475107930168) (lf 5704491029)) (node (lf 26941189333009) (lf 116557896908816) (lf 26941189333009) (lf 26941189333009)) (node (lf 9076798001593970114710) (lf 9298167921729048674362) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 801717702841729036) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 927848736896958504) (lf 9003074071839315427408) (lf 12550627475)) (node (lf 66524279136281) (lf 963853890657894424) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 1135030259722092640) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 828743699323617300) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1138821) (lf 3440907) (lf 7748524305053594992660) (lf 1138821)) (node (lf 86322065875085) (lf 981879287706239020) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001260109979) (lf 9150368772665060474908) (lf 138001260109979) (lf 138001260109979)) (node (lf 843877) (lf 127552744841228) (lf 843877) (lf 843877))) (node (node (lf 92918464454791) (lf 3522875) (lf 8707800041680603316260) (lf 92918464454791)) (node (lf 8412490009117514285188) (lf 14228676692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453641) (lf 119858042454056) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742763) (lf 1098999263142862940) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 3482023) (lf 1098986069003108400) (lf 1187857)) (node (lf 33538393350187) (lf 6420223621556246741008) (lf 33538393350187) (lf 33538393350187)) (node (lf 133605092925651) (lf 8265123224305089069100) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028083) (lf 1062924286098374664) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268893331) (lf 927848735823216664) (lf 1098999263142838332) (lf 10268893331)) (node (lf 3825623077) (lf 9297861658262689251352) (lf 3825623077) (lf 3825623077)) (node (lf 67626206978123) (lf 1135043453861691464) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366109) (lf 7674737324360576057356) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1409359877) (lf 3424537) (lf 747687702123823140) (lf 1409359877)) (node (lf 221199) (lf 13087653934) (lf 221199) (lf 221199)) (node (lf 68723570745373) (lf 119857237147676) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925315) (lf 1062930883168428052) (lf 1925315) (lf 1925315))) (node (node (lf 5033385995) (lf 3162443) (lf 1044936279760240678) (lf 5033385995)) (node (lf 8486322021408760414342) (lf 1135020368882270286) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523139655) (lf 9298167911833444024360) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788193594314407980) (lf 666607514862911496) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 114908697043081) (lf 3416479) (lf 134155988795440) (lf 114908697043081)) (node (lf 59926403915789) (lf 7895981161854204739600) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158293) (lf 117659421818926) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 8117513223126915891208) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428896601853558792) (lf 878296495806578716) (lf 9003002007648207601732) (lf 10330428896601853558792)) (node (lf 7852236837) (lf 8043555118842196099096) (lf 7852236837) (lf 7852236837)) (node (lf 1810525) (lf 14362214486) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 7305649324896429572116) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 6789203550022498926628) (lf 11074183301)) (node (lf 1318945) (lf 1008906383028650038) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 7600833269868454576168) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 115455096930352) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887652997285959254020) (lf 3424597) (lf 1062942977795948586) (lf 9887652997285959254020)) (node (lf 92919941079177) (lf 123158389456992) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125297806) (lf 7600878308063751618604) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943791) (lf 6789140484234552836104) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 878296495001272336) (lf 127555697344568) (lf 14161191059)) (node (lf 91277957943850287122137102) (lf 819734304535265296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295802005) (lf 136351656640566) (lf 14295802005) (lf 14295802005)) (node (lf 136905775554793) (lf 1044925282898968588) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416393353) (lf 1116982328255512604) (lf 1062977068696698950) (lf 12416393353)) (node (lf 135801968418983) (lf 83570400493592) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766869) (lf 8265105228598277226574) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105567) (lf 945837291111579668) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 936838887815741476) (lf 13356032135)) (node (lf 1843361) (lf 107214866874426) (lf 1843361) (lf 1843361)) (node (lf 43435608825863) (lf 819747498674798632) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040911015) (lf 1098986069003329604) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154255887) (lf 3440993) (lf 936846584397054000) (lf 3154255887)) (node (lf 32438747504683) (lf 684626313029550096) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396716465226540187664) (lf 1116987273641525292) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577896691) (lf 936823494652854280) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670547) (lf 107212048302096) (lf 8707854095871248138296) (lf 117108525670547)) (node (lf 62125695672361) (lf 9664593936) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711950551) (lf 14362001480) (lf 16711950551) (lf 16711950551)) (node (lf 2056315) (lf 990868890009862156) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 1008898686447255592) (lf 9003074072938827055186) (lf 14698373275)) (node (lf 66524279021593) (lf 6346436651858344083484) (lf 66524279021593) (lf 66524279021593)) (node (lf 778319) (lf 1004384089891045384) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 8707691946493453205524) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 9002920916466635718676) (lf 1138823)) (node (lf 121506840682637) (lf 1008900880973979692) (lf 121506840682637) (lf 121506840682637)) (node (lf 137451504287898) (lf 9297978754052024352796) (lf 137451504287898) (lf 137451504287898)) (node (lf 942187) (lf 747678908379611156) (lf 942187) (lf 942187))) (node (node (lf 92919001391241) (lf 3195205) (lf 9003001990056021557284) (lf 92919001391241)) (node (lf 30239724216359) (lf 15033720928) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328519692063694914) (lf 138549740404776) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906726091) (lf 5460866824533992112136) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175837705) (lf 3252619) (lf 1062960569982206000) (lf 26939175837705)) (node (lf 24741897609229) (lf 92368640737296) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361377491) (lf 9298167914032467279916) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641205973) (lf 8117450172732132589576) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282159251) (lf 981874339165716504) (lf 7748524331441874059332) (lf 12282159251)) (node (lf 4094058517) (lf 756688305114120216) (lf 4094058517) (lf 4094058517)) (node (lf 104576584825608357357961242) (lf 123159127523406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419772) (lf 7748569336651822268428) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483134469) (lf 3244315) (lf 6789167521225479897124) (lf 2483134469)) (node (lf 778263) (lf 1008913530592428078) (lf 778263) (lf 778263)) (node (lf 1507488) (lf 138548935098396) (lf 1507488) (lf 1507488)) (node (lf 8929278100447367282850) (lf 891802892548751396) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403029131) (lf 3359055) (lf 1044942876830105638) (lf 10403029131)) (node (lf 31338833174565) (lf 1117009268907638868) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929465358) (lf 6715398563727063498796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 7231790284410349322248) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7674566190327676371080) (lf 3359103) (lf 936846584397135922) (lf 7674566190327676371080)) (node (lf 130303739125901) (lf 9150359758868735950864) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135043605) (lf 138550143057966) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 1062977064535949320) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462613) (lf 837759151358033948) (lf 7674755370644922777670) (lf 101715094462613)) (node (lf 11363716799950966112276) (lf 9297933715856727310360) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 68725718605909) (lf 14630649946) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056887) (lf 8707601874500905631764) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1006706695) (lf 3326245) (lf 7674647265562168016932) (lf 1006706695)) (node (lf 2214797329) (lf 1116999922186387510) (lf 2214797329) (lf 2214797329)) (node (lf 11953868501719538221060) (lf 8264916056523206393896) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16443547813) (lf 129749620613168) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049483) (lf 3473751) (lf 936842186350624810) (lf 95118293049483)) (node (lf 128104447402121) (lf 136350381572208) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412361) (lf 9150404810258172526636) (lf 53331750412361) (lf 53331750412361)) (node (lf 1076488969238724782) (lf 7674584199774221926408) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14161240211) (lf 837759150552727568) (lf 7674728341350577111096) (lf 14161240211)) (node (lf 131403384971407) (lf 8264979093723850162192) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 1116992771199991862) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 7674593209172499939340) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107144219) (lf 878296496611885096) (lf 1099005865984163914) (lf 6107144219)) (node (lf 1107986675685179542) (lf 119856968712216) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123709890928797) (lf 9298167932724164952142) (lf 123709890928797) (lf 123709890928797)) (node (lf 1958111) (lf 1098959680723877908) (lf 1958111) (lf 1958111)))) (node (node (node (lf 22541129293831) (lf 3309873) (lf 1098968476816998436) (lf 22541129293831)) (node (lf 1351843) (lf 1135014320964337722) (lf 1351843) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 837761897184313384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 990900776048754758) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301723143) (lf 3539297) (lf 127555697311792) (lf 5301723143)) (node (lf 102816082665643) (lf 684626315713904656) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027440272) (lf 123156845821996) (lf 14027440272) (lf 14027440272)) (node (lf 16577880243) (lf 9002812823478508863496) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670533) (lf 1135014318145765392) (lf 891820483057057852) (lf 117108525670533)) (node (lf 1466419) (lf 9150512881256066826256) (lf 1466419) (lf 1466419)) (node (lf 15101239449) (lf 16643981384) (lf 15101239449) (lf 15101239449)) (node (lf 16980599027) (lf 1044932979480477708) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537051025421) (lf 1116999921246863400) (lf 33537051025421) (lf 33537051025421)) (node (lf 101717107875993) (lf 8264898035527627112476) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827023) (lf 945830694914506760) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 909808493555843092) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 3522833) (lf 8707800032884510294036) (lf 1204363)) (node (lf 990879889489084564) (lf 1116987276527599660) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4094124061) (lf 837755300114546716) (lf 4094124061) (lf 4094124061)) (node (lf 1990885) (lf 81368088805396) (lf 1990885) (lf 1990885))) (node (node (lf 756688309476966532) (lf 3342661) (lf 1044928583178731558) (lf 756688309476966532)) (node (lf 100617059377319) (lf 16644595832) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233317385788735498) (lf 9150539916047970631720) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 7231754255613330292744) (lf 16846250187) (lf 16846250187))) (node (node (lf 44533509398537) (lf 3449251) (lf 1098992666072973360) (lf 44533509398537)) (node (lf 33538393350181) (lf 9297915697060171284496) (lf 33538393350181) (lf 33538393350181)) (node (lf 8929188018558074372242) (lf 100067235512366) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982863572) (lf 1044943974328483848) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429905047) (lf 89620399128600) (lf 8117504248913009967172) (lf 14429905047)) (node (lf 7852154901) (lf 9150341748868272947224) (lf 7852154901) (lf 7852154901)) (node (lf 121510733373595) (lf 117661971955796) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245805) (lf 9002947933666353479692) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 8707628904894762926116) (lf 4630814725)) (node (lf 1319063) (lf 878304194132918326) (lf 1319063) (lf 1319063)) (node (lf 17181376672) (lf 1116978477548830748) (lf 17181376672) (lf 17181376672)) (node (lf 7315693605) (lf 127554355453988) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3178833) (lf 8707800042780114944038) (lf 13624270987)) (node (lf 31338833174537) (lf 117660831318102) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858300559) (lf 7895990184446622285868) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554371817644) (lf 8117233999950018412552) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1204243) (lf 3506559) (lf 9002893911361545863218) (lf 1204243)) (node (lf 1062944631225090188) (lf 95667175669776) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16443416787) (lf 1116988373153480750) (lf 16443416787) (lf 16443416787)) (node (lf 9150697582724241866934) (lf 666609714691473420) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88520954912905) (lf 927848736091652124) (lf 8117504250012521594950) (lf 88520954912905)) (node (lf 93696104730989123407855638) (lf 9150368770466037219352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767837) (lf 136354475212896) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007711) (lf 9002758786880050085908) (lf 1007711) (lf 1007711)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 828752495416639524) (lf 9597689991)) (node (lf 10805813393) (lf 13087752250) (lf 10805813393) (lf 10805813393)) (node (lf 125358554259650) (lf 6715398561528040243240) (lf 125358554259650) (lf 125358554259650)) (node (lf 7986798631) (lf 945857083193573432) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049477) (lf 3391835) (lf 1044942877098541098) (lf 95118293049477)) (node (lf 128105521160329) (lf 1135043456478969976) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412305) (lf 837764096207568940) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323242064) (lf 9002749773083725561864) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1946361877) (lf 13087408144) (lf 7674737348549831868472) (lf 1946361877)) (node (lf 130853629116558) (lf 1008885487811231760) (lf 130853629116558) (lf 130853629116558)) (node (lf 16577650899) (lf 12483166266) (lf 16577650899) (lf 16577650899)) (node (lf 16712114409) (lf 765688906493804556) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537361555) (lf 92369916067880) (lf 1044956073788407888) (lf 10537361555)) (node (lf 3825655833) (lf 138548666662936) (lf 3825655833) (lf 3825655833)) (node (lf 1008927827197329564) (lf 1117010363386036310) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658067569) (lf 7674647256766074994708) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 40134926016521) (lf 3408183) (lf 9002893903664964468772) (lf 40134926016521)) (node (lf 1351717) (lf 117660831105096) (lf 1351717) (lf 1351717)) (node (lf 127007486173319) (lf 963862685005971496) (lf 127007486173319) (lf 127007486173319)) (node (lf 128108541542568) (lf 945866978798223434) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11745239183) (lf 3506535) (lf 15569748016) (lf 11745239183)) (node (lf 129205167038635) (lf 6346382602065745772560) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 8265069181109560524844) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 7674674271766769500168) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954846693886673028) (lf 774708756306296856) (lf 936857579513495612) (lf 954846693886673028)) (node (lf 133603213631667) (lf 9298167898639304491024) (lf 133603213631667) (lf 133603213631667)) (node (lf 123159665344664) (lf 981901273039798344) (lf 123159665344664) (lf 123159665344664)) (node (lf 16846315739) (lf 891789696731414540) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 837764099630121004) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622809) (lf 94568469331996) (lf 16711622809) (lf 16711622809)) (node (lf 106390194929471084095471648) (lf 1098953083654234120) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293443) (lf 127553281425428) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p32737 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ec12648d38fca17b4990850111ba237c49c892f11d6234c2fe82270ab14c8e12a88f7041221064498840a643076c3ba85010b2d4c7e13281d0a63b1df420a46018bd21802232c04708c94c6e0c983d0a63309542df85e90fca17f43a1931791de247648f891ca62b17a412a85bf0bf93c2e06e82229d473c3475281fd1d813a5e7858ea30402080c74b4ea39d7e07f475153138cd619f2785ceb51d3a07fc78551afa05246bc29691eaa6231f2c3e887aa8a3f1bf428f5125a21e3f5c29691248a3f056428f530f93ee269403d8972a61b113c3518636a617012c19c80eaa61308f412281d090d322444345307829e1482982c015003a0262981c063055d4c06339866f0fb14bfe12e81d0a5fb0c9c1988f46a5f711440a7851ea5f31df420b52f78fda10ea97ac4510a3d202e474880aa5e7010c0e3809ea5e311343348484a337466c8ce84af2349232e372886b919621aa977c0ef069d4bb63be8418a5d7078c11052e98d46031418352e78fba1c1c3cc52e584be037409c52e384c210da149c2770cae0a4a8fbd2e323ee3d7c1898f84a3ef47dc1878f64a5c73d747b4831b1ee5481e1929206a5c30d6c96fc6d30d9e18da22bc44308ad4b7613a80a905e94b6e5ae8c230192338a431c31d10c54b663f9843ea5af0f845ee52d5809e05e2969cdb71b8a16cc6de52d1857a3d62967c03925954b3637886f508294b2e31e845c90c718f4347844304ea02a401c82f510c6117244ec8e911394b2632c805305214b1e32b871ca58b012c14552c380960a4a960c5490e3d4afe44f88279122209a909c67524254af60b38208a577191c3358776a4d31fcc93452b98fda1ec295bc4e90fce1b2495ac8f1121e243437252b38fe64ac6137843ca55f1b2421a836b01de0d32484c92d125e2422956c0ff02714aae3f6843ca55317a43f384e90bfd4a9e135843c8f6b037406b87b500ce00a2952c4430c7a1162951c11916d94a86054925aa53f18ec3c886b0a53b1934323907c9e273c4c36e8eeaa5371ddc3f487d8a53309b414747578eae1d9c3ec529781620bca94ac277009e0a42949c101026d0efe21983be900f201c44b52918c9a03aa947c03308b14a361e19212a51707940f084a6a51317d435f92878052077c126528589d213745b25283927221aa103c5e90bfe081c940c8ed0ef324bc41d47778ef21ddc31b527f84d60a3e07f813a81d709dc14740e781ce003c07542ad84f20ab293ec0bb0951484e13c9212a4f71fc41fa843ea4f319243b0867c89131134135813b00d20404244413d84d604f293bc6c906d21b9293ac6c9052e0d3a267c5f70216133a939c0bb0955144e3bf85130b5123ce47a88f2a4e309ac09d526f809249b69168028a4d71dd40ed840888c70144231526984de10fa933c6fd02b20e1a932c0ff044b09ac09a4223844608f411244798cc2017423c5263871e0214427c84f100f24a440352619206214292fc8d1127220aa92ec78f0d61496e016811901954966310861b0909495e3c886aea4ab038410782150499494e22c86b1249f2264481c9171205218e9278862a4a31cf40cf83d4a49f249c44a48af915e249c42642838046003c23141bf807209d418b8645050506d60df81b504994936320803d0a6e1172925c6fb0f0a0e22924c255047617f4421893911d51d3e3a787590fb1491e0ff80d0a48b06243949243836249063a5923f906623d4491523d8aa205f291dc241047e0d7c3ea83d6a47310cc0c3872b07821d2c43e8939123148de3bd85a883071934146417d830600440be40a381720382050c0a3001a028291ac67b24671d54917c7650fb11ace227922e8d5f1acc30886ae838348cc0e08178a46748b412681b702f148c634686b0a45f1a8c06284a8a45b052c0a4824c899f1b5426751f98daa0d7a483c5f70daa134a3dac20f042a035c1268149120d1ece3d987c90f69241e13c80e30052083c10a91f890bf17dc26748039006217a453c8e9114d232e49c89069143249c45747f78fee22822a9c44b0aa522c649388628ff31fe445848a3832a09323fec7fd11951fe63fc88a2a457112c2a78460a453112c32c8462a44f1924325907e8aa719542a952258896192c23145538aa61192911c54f2443112c2324859924e216290fc44b08c5219648b8864a43b09dc149521b829e15040c052198e961c3240dc8f10d87243c40d46bf83320674014419b8d86187435f41978336065c01452178322063c01452158ef607942d4521380de0aba908c2610879483e4438939125548360a683868e4b023c04980288e3f1c9430f871ea41748247ae832f219d48261918321061a3d9281acf4720960c7481a520786520c4486d51738dba45ca899c1e103ca12aa1c9c241048e08821c7c27105050dfe13c862706fe0ac21c6c38d22660e4c83b838f2279413e3e482fd08310e3682783a5071a0e8482e5205952a140454852038f92078c20b439387260ea482851358b162a52899d133209f44d41cc83af209d44d68338395226944ce82f9133073a454a8fed1fd23fe48066b984e916b947fe27184d91b2d47f66de8b6f09ca35d28fdc06723f301ac1264f3b859a0d1274cc7cf0f9207bc2d4403b80763a6401680311e753a6601d8ea9006e3a5a01dc02f006a00ec74c51f786620c9c18d8f5ca3eb0c6c193832d2069) (ReplayFast.packedGroup 6 0x4e8e300934303614a3e3f3928f25514e860268460a73f0d641af86cf060d20664178818a73b215c44f538f812e09949c7939b849607429ccc09301b604f29cbc7850b594e5613383fb087d4da612a84e906e20324954936911e208bc3618122a727036c06a8028a7231cb40c5855aa71f025c9c6c26502694e2e0088386a7130124071538781fa04ea9c2c2f706b921163bc8844926b210449a5383820204ea7b0c32f1ec14e0607f92e4a6ff018c156537da51e0f029bdc66b05594de6328845ea6ef098c2ec85f0a6eb194c14653738cea121a930d2610d614da612a9368a6b74d6c371537182c208229b7c8f30c014db607f835ca6d701141485369a5524d9e940820aa6cb1b0c0925363817603a29b0c6c708d612e29afc04524a94d763bc882ca6b74d4c300535988d6124a9abd2470139165e0eb87710a02165a9aac6c70dc94d4e4798910903f207c09253418daa0d72990c569090d4bf63359302a5df19a4340491390c2244a965c64b08bd4aee09292a1903e1b9294bc7fd11354a3e3cd927591f623b240dc81b024920a64348828a4bb013c92ac64d0521494e41088eaa493098421f524780be01841265239847621224a0c1230dc6207e40f8912927f0114145493d8b824d4249dc52b1f9524e647e86e2926f223c47b492f910e1022496c1590dfa0e223dac0490f6924a60249254924f17a4924491f8886494a48bc2792681234e39488d2840f095410345fd8fca17f248ac035248d243e31d925c921b0da493a490587ce48e246fc5f311bd23fe2f5932088cf113c23348f5865a4bf2474c43525dd238613c92ba9127110c96545ff88864a3a283c691252d127e18e92a0869b10d41a642f184ea0bc217ac27505e90bce13a82f2888f111c24f43c18bd217fa14dc433078109ce139829a853309cc14c429d84e60a721a7c435069d126e223849a877b10cc1de44078862101a1a8c43506a11166221845888ab110c22a445d8886117223ac4490a0d1116222847488ef111423b45038892140a285c4490a1514162248504896f17bc25b482591262092447c893111d2216449888490c3224c4304835912620d240fc893103d08ee47a823a828f23d40a3483f91ea20fa45ec8f5117922b647a88e0903b23d440e489191ea22b2419c8f510650636448818c8017224400548579122215a40bc891102d2036448880c8fff23a43ff48e791d2239a40ac8e91029233647488cc91fb243c48648bb921e22ea455c90f115521be487886e8cc7247c331480f923e203a467c91f119d21ee48f887a91ab247c46a48fb925e24b2444c92f111121e64978878908724e4421482192722082400c9391001237649c88dc91a324e446848b7927222da443c939110d21f649c887c91f3241448a48e5920a23920eec91703b9238e48b88e29187245c46148b3922e22ca43ac91710e9204e48b8812918324a44604619924e18623fac9270fe9231e49388c68f8f24f43e3484b92821f1a424c93f0f8d211e49d87c6908724dc3e3466391fa198a41bc8ff0cc5186647c8618905323ec30c423b909208ea412c84b0475208e423823a9043210c11d41dd906e07720c6c8290319051e4128146901f208c0a348019042051a059c80f0165002e400800a8fff1ffc00547fb8ff6002a3fac7f5001520ee12a85e90bfe23b4497883b03aa082449687730f3223ac49c8887073e1022202c431080910262188408881710c420545978bd6165a2acc5ed0ab1156e2f6855a897317bc25c4499888e126224ec4470939125e22384968a13112428453518bd217f22fdc5e90bf511962258464a46f17cc91b530384f24c0a986c27b26194c1e2289306a53b192c94e528d8cea4a32961c27725854b1613b92c4a553096c95452ad84d64ab2945c44f251549ce2279272a49b110c926525980ca4962925c27d249549ae218926a830709dc0c1527d889e49f223cc44508f1118e22584628a2717cc289522b809a487a911c64b244548562e99214a44f1934913520d80a248aa148c27705210a2e13b828a851b09dc14644d38bee134a180c27b06010c1613d8304860709ec18145a58be61692230c44b08c1117e225845e894f113c25344a5889e1292899c27d241913362fb84cc899717dc26544d18bee134228ec4510a390abe13c82ae855709e415542b184f20ac2183c27b060d0e0e13e8382870f09f41c342a984f20aa2243c44d090d159e2fa8566871709f41c5438584fa0e121c4c27d07110c2613d8308890b11342424481889a1202241c44d090512a622784a88957113c255452188a214822d6c5f30b5916a62f985a88b4f17cc2d345ab8be616aa306c44f226517c62f8860ca617194c98552e984f64ba29a7c65725294b2613b92c8a69b0984955526784fa499a9a5c04d2449154e0288552a693192438e53478276019c1565345835a4d0e477882f923e20ba9a0c2a9055e19bc1ae533f86b2041c07f8098908b211411d533d8c9219f499dc6270e39236647a88d89103247c440533984ca04ea99bc1e304354cd615482ab001a186c14853338a9605f2998c26708794cbe083810300514cb6940931488b7110c22d532b802a188407553298c52007415650fd83260f527b7cfd121fa07f47b7504f83d6413a28fc4510a3d4c9e0ea8208a34f14bc8d353258a6e14bc8d448df83da)) (q (ReplayFast.packedGroup 6 0x12a274fc03700623a7aa8cc0490302545e00f80e8aa2b0ad41c755138b324c1aa88c9190e95543e00f80e4aa1b1d8c390550b923a1d32a84c54b1271200e401889ea9fb0aeca7e55078d1e1ab2a82c01701c9540e008801f01c5540622e924f0d5953fe323867aa9fb0d241ba54fb897613daa7cc32f071d243e347890ea9ef162c24e54f5902253ce450849a8ff31fe424d54f18c92153491054ef8c5a0c22a76c75f0cf553ae1a2833b0d320c22a74c61b2585539e31286c09047220441154e58c4a1ae2a71c043038e026aa70c189288e537e91f81aca9bb189c15554db8c5a1c72a6cc00d003205faa68d4d10951535e02d81a7010d53561c283830c4e006415854d381720c22a68c4ad08ed533e05480caa99b180c27e54cb8d46031418454c98d22126aa63c2cd2529531631284a8a6df4dbc44154c3895a043c27b54c18cea01bc15854bf802e0ac2a5ec69724e552ee00b80e2a973213442a885111422054481849b0196138435654b78156215440a80cea96b12ec35954b38b3249caa58c55d295f019424354ad8caa117aa55c6970d7152a63259494a447014491154a78f0e1ae2a52c0530cb24882a51c65306724b0aa50c81310a1527e3248720a5f7157497d549d8aba526e3348486a933051423a5497829e05fa232c6550a9a1192a4ac047243d524e02294918cae0a42a0dc6c92835523e218877310854e769ce838ea91b189c242851a8df709ec13c835a8a37146c2b346f78df61bda3cdc7730f35522e7f5916b0766418217dc7130e324b7a151c35d06be0bec1518636a9131ca43a154878d92139c1b586e4a90b1ca40c4855aa80f16cc3b887e104aa4edc2169406a82b096c07894150c01520e1338436a90301640198087100e115aa3fc1ef0f0a16a2a04c7e1281151f612c807d09ca4f12a3dc0fb01fa00a20f0c1e103be51e6048808d005151de0ea877308114fde13793f6a8eb1cec1ec54738fc216cc1e041f584a623ac47888210d8607d4090547184b61394300546f8e5a062c14d546d84d651861fe9460a8d70d7ca34c7cd2421337e217842719bd082e2e0820aa8cf06243948558a8cb22044455463a22612348865275858a41223ced2750f3951863f8843ea8bf3c0c83182c321ed517647788f1123a23f43a587c10dbd516e3009453110a23daa2cc53f0acd515e0408ef0a4df02e413d926ea8ab02e407447458e560f9c3a25367a6ce4d420abc3e702ad514e1f381870e560a6aa28d451065e0ca482454519ee20c8c7a7544fa13244b41908fa0a89b2ec44828cd2a897067c2b3544984b206c2a23c7290e8d50f60c3818919a1055e0c3943c82a7055c0a9824ca88b14342c25443808e027aa20c4d309e950fe0078017013d50f63f293a384b24e8aa1dc00d002e03a2a1cc1e3049935f60f1841896ef2ddca1c8d8d09c235f2a1cc4db09ce37625bbcb8116ee13645b153d380fa4f4a9e6c37f27994f7618286cd27b950de36a810b09a150d68228f69062e43229ffc18b27fd50ce05c94318d320c12a17cdc3285b138c6bb5429a8522dc2a15c1e325f150a66df84e91b851a1637a87208d070db40648f4682eb1a0c30d868482db05b40ba80289d331f2474c52538082038241ec5e90312494c300411183aa10c4129883d040a044408b9427904620bc0d4483d907a20e44178821022606a2a12c64f0e39500636a9400a84701f40d8542189ee17c2a0fc15f04a20822a0ec7710f35506e1b586e2a7df4fbc10454199b7e170461a524b8fa2492c1ea54178086026aa0ac4b7282722ec478541186f249aaa07c5bd04b250227c3d1031f0e045c788540d86420482a05c37306e2316aa04d351280f49d43cc537d8fc24df2152c35f05420a94200540588a2113c2d3540386f243b2a00c10b06bd4ffe39683bea74b13949d253fd8d8607e409053fb803205e29d5c70b02ce40a29aed35d040925063ef82530d5603244a048b9a75622e29fcc1e904994fde3f985f0a7eb1f243e685ab27e7091c42f4d658ee61dc46b253af87e210fc3e587cd275d4fc649a820aa7df20fc446481983662064090528f905e208a49cc1c902f91ef6355837109d21f84954928f11e21ef449c53ed8092038241dc5c11075206e03d881aa7d7091c2d553af853e0d7c12583d69d3307bc9d78e98a683042c9a053e9902e227a9d2c3df27494f9e021924700514f960e28043248e02629f1d27526a14f86123813aa7bf011c23053dd8d46217a9a1c25502c24d0c98a53b38cae0a322a2c545246d4dde3f59376a7634ecc17b843d047a09049d853db848210f29ecc8d111d61802944c1df03c21c92486c0d92511102e0ea840a90d71b24486886b0dc54f5e0ef81e100514f560f3824c8817109c20553d3830e06c29e8c26b25554f3e0f28220a79b0f341c353cb80fe4aea9e4c81902494f1e0ef816f043d4f163009343a68606ca9dfc6c901de23ac47892830d8623f495793bf02454f0e1689312a7831cdc3ec46f78dee1f629dfc31d0dc54ef6027921ca7771f341af53b981de1b244a0538585ee4e1412392eca76f17043f083c0a76b1fb499853b385ee1f243e68419048e4e1293bc8f111fa49da95bc36b256d4ec69c287d30831102e3b9840aa75f499c20b48a38bea228a9d6c8ab11e14eae46a855aa7531fcc9ca53a791e617ea9d2c25b00fa) (ReplayFast.packedGroup 6 0x130492c55e58c3a186caf255ef86e210f41358b1f085e2bf2af6c04f051557ae12f8134abd310b49088c04abcf210c48c8746abcb0d5415680170609578e3e98415082e0d54af0c0c10609337e21e921119be0dcc13595df95fe2c942138b38abab0da46764cdf980a337c68d556b8c3e186c1e1952700320e2a3dac2790f690a8e96f82a2a78b09649e2483d84b220f2152c10705494ee61b593b8a77f0dc49df491f8c7a247aa9bc63b2ad537be3ee8deea8a300b4a9b541589be50529e6c06b2799513ea28944e84170954105540f8fc2503a9e9c25727a54eae2e193aa9077108441d4949abaa25224cac255132953e601b94f8abbb00e422e52318c7a48c29b0c4d926c1165e2dc8596a66b09dc99a45fd8bd217f2aedc7e51209576632295d8aba30c74ae855c785ae571aa25c73d28953a7e01f8e9e8a371cdc28d5477884e51da97dc54125f54ede12a93b6a59f110c967450784ea141aaddc0452b7550ce19b9432a42b17cc90a55d9807e1162aebc23d048e04e286bc31f061a435aaeac36706c627524a4c94906c225329b1c04d26c5574ea2f82c11db55746054868f05e5573e2cc84aaab9b4e7c1804181a45a0602ae5c043038e05faae4c06525e5571e324875f2625571633286670fb156f62e895bcab871cac1df55c1817202d41ae55bf8782504c25c55bd8a1a56e2addc2dd252156e60f285a8ab6f18a4310867aab6b01b424155b3848a08fc10e548d80320664a4655b185be0282ad7c66d090956b6034824c96cb2d945b684db1b2d2d9627284d716c956aead584e509c62dbaad5cb6d09ce36f293ac2c724e956a612f80fd0499568e2988537204d5686ad195a11e31569616c80a0ab475694ad191a0ab4b1244ad255a7a3a2122c8f25141a2820e6c1d99144a28340841ce8fde9fbb3f741ce839b20253f767ee83b32281452ead3914b07663f8aad3c39d073640aaad2c48d2381568e2479198ab433ca42458f1ea6bf0b749af559f8dee0e222fbc5f702020932a25c53f289526562da93509327264c4ca8636ab3b238c464559b84ae09645be55998a0216e4811559786f20edaacad01b21160ecc8f055938d9a18daac8c5f1047a09042d587d310bd563e07884e10d8e12e2ac6c0c30b3e12aa427c0370586045ca7c884f0105562e05c8306a8f31f343e987aa91bf099446f93f928f156260ea841f0fca09542da935111de23ac476891d110e1de43a6926b073e08229fcc5f327f13ac63f88eb0a71f09749c7809701b2034cac3d21703a1561612a8208ab07096c26f9472a8cf1f94a2353d98fca09649ec9466ab03162c617557f86e60492abec6f52a4155ee32b82cd0521553e167809c9d5b162caa78eacaaf30b6404f55778c3e0a42a86c6572a19535e01794d6aaeb0b4c03181cf013d55ce65584d719354c0e1699302aae302e418255498a4a5522ab7c3c3070955b63fb8478aad71e3c3865569829a05e2ab3c4af08ed55963958842aac71a641835561a51e06aaaafc063013d557634c86baa6a74d4c371555b829a0e22aacc0452439555e48e884688ef01743308476aaab4c5c3a555538d1a23243fe88b3113612740018892aaa317d42fb8ec8a9cf186ca73552d8ca248aaa95c6512a47151c22f490f863a243a604c203181103de029922881eb03d407b87f4aa0324743a554f78cae4b0a9b9c03f273a117295fd2bf02d14b563f384e9256a4aa276cc34905311f3e329929484871f3c121843c9da7053496a4ecd8ca64daa764c06509053b1e3468ec38c7a540275cd31726a13ac613383ff087d3aae13c827705c53aa603793729bdf17a42de87050bfa219e98b87468893011c02980512a461124a958ea88893548c1d984488a13017414c4449aa46011c02980510ffe548c023805108920ea47594449801e0144023844910ce3b0ca9186430dd25534291802b002200346f7838f109a231c284858909563ae42c58eb09bdf0acc75595271bdd3aae3138387078637be6f78eaa9d87014402381432a5a548a433c32b1d691126a91804700a60144224814310cd3ac62a38ebe9bdf0ad47574449aa46011c02980510892219ea968ea888935534a9183b300a6011c22486870dd23b546f788c91166219c756c0ab29ed37be291804700a614242c58866919b22242044449801a0044015805100a6011ca9d85230891219e2a38ed8889311243ffc7ff073a0e7c75447ff9d620ecc76644498d461a5c31686250dd211241c48387080637bc7548edd1d92050c1d5827501524b747678867078623343ff8ec708ea01742ab84871da537be351869f0d361a5c31283b30c860ea46f78ec31d5a3acc19792dd116221341c782b31d821d5c340554f8c2e1422a91c04700a63b7c02895231d8952e6055868d29715536a9d845eaa971dec2d255498b163682aa3c6990d79551639c8636aa871a5c2545541860a54fe31282acaa7b1a8c255553b80a6014432a864b2a3d54e630184f4aa6f046406854c3aa52530ca9ac0ab019507360e681bd049954ce2ee81e50bc954c60f285acaa5f1e3c2e2552d875e3ad2a95c3b11da154a6055868d09354b76347831d25b9549e1e182aeaa4b1df43d65523875a3c42a90c3c3070d547ea8f952121360eb48c9552187660ec4839551fa0563ed41d78ffeaa3b1cf4a25551b8c3a186c25d8485002e))) (q (q (ReplayFast.packedGroup 6 0x2d0a633c36306da319ab28caf706c62ef2b27c06d0aca121a696cb6106c634b2b26c3d90801592ead0964999060db45b05647969e590612c9640ac8b0d8c69f8d23177a591469c53a5830e4e92b22c25b2c831cac0c387e52c81590eb228b1b16c20d84b218b42ac8b0d8c1b68c671906590e36a84fb090a5682b20c60111de58fe4178881123a570c0d6839f0e8d58f61bc95c2ac771f9c600492189e62482ad1d00b2b4640aab1cc26d09e958de3ee87070e8d58d63958187247158ce031806107b158c63f2962f84b21802b16c56f1a1558ae0408edaac5330241f695f6ac3358641b483731641589e16f9610ac4b2e841b48b90ac47061c9d1562195ce2ccc12c8c00ac3f0dac03e8ba0914f21744538478ac1f583c14c506ba0d62e9ab0eccb90daa13da1e4c3c9055d586e3b1865aac332c341b58c44ac2f01f40408b0cac2b426436e908cac1f216c43a8374ac0b151c9d055fb80de1212afbcae706d62e82afaccb706d62c8aaf4c00f2c09578e1a48ba0997332e4593535998960dcc5935081891a4202454c46b26b2156c46888a8abbf313caef8c4aa75b180ca995299a75a1802835ccef120a332a490c26d0c3a186c94c906a915722ac49055df88d6314aaaac7e51801341e3e987cd1a0d540608b93c4a8172b9c1b98b90a74f0f9c1f78c46a6df02e41ac534582be489e9a286009e57502c59b4d1b835a08b41024d078e121c1c6838f2b1a35464e9168178a0db092c09a506b82763d4e08086d69e5717543d54ec78aea13ea662c26b087d32e61b58cba98132cdc1b58cc48e8b3e7408b8f2a85131f34144874508713006aaa86008f17067c14f83d68e8b1f343a286490cae41cc193878b087a48441338c05085a346c38c8d0702fa059c7da478b8e8a195c3249073064e1f343c58cb907fa0fec21e921104d6039c7a78c0925821c640be8fb503fa2e1c0b28c00981341cc3e987cd0f62302484a4cdf902a54d265cc7450f16192432b9073064e1f34592871927a210f4908826701ce05f47a78fb503fa2fbc57fc37315fd1e2e324865720e61e1c3ca90950f160ff4960478d8a92161a3c5c6570c9241cc3c383270f9a10f49088267047a09ac0738f4f0f16028476d478ba0e61f4c08b8b0d2bbe0af420c95e520611d161ed87d30f9a1eb43a2878b064e32e466f8d1b0f1a1e543c890972136489c16f86791dbe3464676849121221d343018923274e344a66fc7d30f9a1eb43a2878b19720c9c1ed86dd0db60ff4959843d24220fc4127826b19be347468b8cd9019b03343004cdf864e1e4484d9091244e0b7c0738edf09f63d4c2608117210e123459340d18e561d2a066c8ef0e565402001c0d10006033265cc3270f9a32e468d8c590f2210f4133826b17662cd403d80a11dbd32e619387d30f9a2c943c8843d2422099c11e826b01ce02847a98edf022e2c34aef82bd08325794819478b8e8a1f4c3e687ad20e641dc3c58cb92be1201e019880699731f3421e921104d6039a620c06525e11e2e32590690f160b7c76880331882346c676870b09221234763906f20d6546c8364c418f9a1b7483792b3087a09ac27e478b8f9a1e2c68d8b25a54e2ce23c5ccf90f161f3436e92b3087a4844133826b01ce3d2c0508ed1022e2bfc5868b3310760af459295e3205d1d163e987cd0f5a187c30e864d19721d14194832706263e0c62090d8900f021440385fe8e8b1f4c3e687ad19720f6c66f95e90dba1b6c3a2879107320ff41fd92b3087a0fc468e8bb71a2e093c66c818726de570a3a2c6db0dba32e43e6919307fa0fec959843d07e234745db8d17049e33643a2938ba62e18028c9ccb905b2193479c8cdf0f9a10f4908826b01ce3e8c08b95f699bf32e416c864d0f9a3c3421e921104d62ca408b80e71f0532e63268cb906520c9c9628f82997319343e6843d04d632e4afa8cdf2bc60a2c022909d0f222ce468d509da18e0af479c4cb98c9a464c326865922f61f3421e826b19724364af290b105164b140228f831e1a0af4afd4cb9abda3ffc926889f102e00f414592c5008a3e0c7868117299d2ce662e837316710a263e68cb9051210e265cc6490cae4262620c0b92b161f4c3e6843d24220fc411e826b01c24e2c20b46df8fc61b7a144d60f18820a2484e861f19711b7e39586df0e96580e48e890aa0b703fc1ac4cb98fa61f3421e83f1047a416cb01841685131f4c3e687ad0c9a0a2465c8325061e3e84874843d242209ac0514cb98c9a0b6479b8289059a1f3421e921104d632e40518fa1022e2ce4afbc42d15fd32e6120823d218a1f4c1ac90e908320d2465c8421198d31063e987cd0f5a583c620960f2bee584484c561391e223f436f56118ed605d2afbc7d30f9a1eb432695f52bee431415e893f1e6d57deafa87cd2bed583e8c8864d20e958361aa86d6ac1703fc12f813aac1302e4072560784325462b02c0170135580e89983b11f6d416e83a83990762416caad8fb6ac0308f41238134abff4acc27c55fd80820392afdc117161957e612f821aabdf12f493e4c41abde0dbc62055ef8f9a31043e692112bdd57deaf18cdeabeb1f3462e842d24222fbaaf9c0650909578e30f861d0fa65794af18419078605541c34c41885610a49088c40abd31f4c3e686570f5a57a468d55f1abe20c9c1928f50abe33d2c1949074a4b3) (ReplayFast.packedGroup 6 0x20ec06580f306a1341e1b58cbc965b1b54750961f16510a6636d86dd0c9619243e693950566187430d86d7068e0dd414c81171e263cb4449924d0a623aec793921126650a661a386790c961f349ca8ea11f120a641708295053e0a8483595af1f1d0a663258f890c923e7c46388590566187c30d83f105aa3d5c02c82990c2a19847c792f1090200642ab855d070e3e5c7ba852b29311d1625e86790c921f349ca874505be0b5c7ca87d50f9a10fc11f83d724d257a430e8d07165a1b5465c8c09060a57d4753811b1def138c5994ea7a2d242fc87383e72bc52cb659691e7075245a2683cf5b1f3a2cb4b3686d51eca32e41a484e716411d1625e86790f9a4e543a284d52bfe1b5465c8c090fc63e54427d2b31ded1d1625e864b109e1d1408d8b288e8b1d14594484f9d4e3e344278f9d09ee1b542608cb9091a3e4a427c491023e2c9a25ec7cd272a0acc30e8639109e57a46838f23006e53e442688551162216445088151eee13dc25686d5097a54a418290e32ba20d2485d82d31f2b49a427e4f778dba57a430e8f770daa0c1487280a92ba20dac0654f778c3a186c36b95f3068e4704ae890e506aa142485e4f238dba1f349ca95e9056609fc30f861d0c723e6caff84ad0daa12f41828f951ec602c47918655008e3e8c04d801900c60b8c1f88387073a3dda791c68d2c3653cc4264d078f9a4e5442795e90566187431c8fa1006e0e3c426885510b2228440a8d0723c63c8c25686d5097a0c148ea80ab299243a2791d259239e0acc30e861b0dae13ec1a3926905a614248624d07965a046c36a94cf060a43a2602d2b309f9213e3e69395056609fc30e86390c360bac17283f107fa0a54b1c86dd0db656fc42688511162228443a8c052c3a1b5c15895f5181212b402a9529109e341c65c484f8db618e425e8905109e3c8ab0ec34706aa0dd4ae881171dcd301614a8ea51f365874b1086d5180941ae246906aac7309fc172829505d60ff41f887cd272a3cdc7d0811715ce2c8c59b962d8fc62412b10c4f71f35586e1c794f9007e3e2aaf2c019013556fe1c794f900623a92a80d2b323f952863e695e92422494a77bc3db07e257d4395962106d6587c5d081571981341e17582e51e520fc41fe8295180b587cafa8c09120a2b9a596cb2d19ca1384593487b807e21ea284c6610a112ce61c38416965b139c26c8b2a964b21f414d48cf8f9a10f2457c1352c7204f243dd39d2bb120ee01b94cf0fff52841c7449d8ed6586a1dbc27f0ffe3b141cd8ef683f322bc24e4121824206a63e692a682430a24b0c83b7056a04841919209064257947ad41218f9a10e441d8b3519861b5468083b705860ad41609469180a048468981a91d620fcc68c8cd503f21cac3a4891910fa51bc2b88d0a83532cd466186d51a0204846898bb302be06a468c81f910f61edc0d9923f0e9121ee3d881f98e02341a0d4c15f04a60fd466a8187035220ac43e946f2c59048612980f10bde137c0908bb31d620fcc68c965519a904860af812119aa0fd468c87e5278904861298433030e06a44158831105e21f441086c311de0a6c09087b703f20f0241dc3b705860b0466186d50f9a0dbc1b98b2b28d22bfc41d9269087e2ccc13387e709ba502c0af93c490771f3441d933105860b04959836f28162bfc1b98b332cfa1f9c9a18717165920ee3e6933105860b0457f836f281609441b9815f16561f4c3e692b30f5a2cccb3e8b3909ba4edc1fa88ef164620bc0c381a88f631d344918833036706cc11381ae876f0edcb3f8c58876f5404324827f289e51a4a808cc30daa1f34627967908722c3457f83db076d14e61168208876f03c412987010fa61f3436287d5256610f462b823d047e099c3f38b9102be0edc59287b10e2a1c642d78c5b18a24aa4adf94e111de11a462988cf0ace13fc29c43b7885a20ec9db8c4911de105c43d8377076d54063e6843907b6330c36a87d30f9a4acc21e92110f5a093c133967f161a3164b3c8c5717222fbc59c87e702be10b4a80820cacff0c7c940c32306423e12106c5c1276e4a04106567d95fe0dbc1b9940b1e562ccc595815f0fc613749e2567b8e0e057c8015679961a1384627567798960dc458a56198f9a48440734affac320dbc57f561995fa0dc45f74cc3961e586462c8b3506ce330ab3ac7e1107559ce30d966f0c3a186c36b9671890a041c1ac566fa6de01bc36a95aeacdb57a48fe86d5060959aeb3083712cb959a62c385850a76159ab33c1e70e49599615d9030acc734fc1b18b80acc359841f683e115d559865a883df15f1597e58e837119615976b2e83ed07c22f12b2ecd5707be2fb28b9d17322cd421e03582ae98cf3c0c15e90ae8ff71fec6334f538c3a186c9568f53027141562a384609f5f421c7d7839f20a9596e023809a968701842b34b0f96860dc41b2836f161d596684783291e99595e16c893eacab1cacaaa56538d5635e2ab9c36506de31829b7c06f05594206ab98c82879301ac1e450798d56325a7a8c72b24824f4a633d03f06223d42433ccb10e0e32ca081c10326dd1fee19483131e8907763ff8ede82c7423c189903a82833b5c8409078815f1c1c433860080eb1c1c3ee80f10bde095c3a38923123220cc45e823b291e210c0d681b1096e0504057877102be058c03a81dd0ff52d0e6338b1b06c2)) (q (ReplayFast.packedGroup 6 0x332678c4d719e14c8e286951ca17b423415a90bca51f4dfc9a35031857a0b0c8185209ab4257ec17251b58cb2195c8da47fba4121fea8f1c15f1f2b537c3a34f6587da59045a5422f903210a40af822f04663e52106c15f0419206612b80c902be206275dc7e50c0132e61fe843897274acc67b4b8d905606b2103c15f07da1f94103922691af067c1ec479d82be10b49db85c111de23b44178779035608b4ac2420d885a08320fac7e50e0e1e72079c7cd26621f3495381f511ae2ecc07996510daa4acc5f18af717662fac26f819b269a2e3407384f9085203247c04af3ac4a0dbc1b28b9295cb502c1b7837115c9235e3e692a711ae0dc41b280f30c9e191c8f18cb90f9a4e540fa86530d4a1b1457c8aef15d21b5475d8af32cd64a3c57548d781e6193c32391e319721f349ca81f50d4a1b145d38bb5264633141ed83f1174649647b288d7251e2eaa991c7cd23c64e540fa80f30c9e191c65c8bb5174e194c35286c515ce0dac2738ba11d762e8c1f086de8f3b17049db842d0f394a3e26c86dea4b3138c36f51e38f9a4a9c8f1410382064e7a8f1c1f50f9a478c1b7837126622b928f1c1f50f9a4cc4a05514b9a2a0f9c66951418fca590460a842922812feeb208b23228248445fd514184b21804476877902be489c9e2822d1f3f045c1024f53a6460f02795d6631a312c365868d129d770fc414f82e29d432c641b88c569a5b3cac1b7965e98130b0c4904affa29624867cf892121350ede8a090911f620e7c82b41dd876e07720fad2b303e91b6e658836d17010a26140962a83eb1f3421c8c0901e6191c0fa81a915fe193c65c86db03460f6c14486d51a5a598cad58ea0851303cc329864709f647f475d831f061e0c9481d82891e993aee07986530c8e41bc19090d71f020a26a5082889d432c340d196452c8d302657f87cd180f0fc421c4b0d96f60d8c69c46db8f9a33b46898b3509ca1b6c21c4aff835207d40d180f30ca2194c323861b1986028436a84fb23fa45c462c8c831636590cb25908d00fa003408396732cde0c84a3580a31d41235e135861b11ad07d695981a903ea2ddc66186d50346028407986510ca6191c30d84fb23fa5684846917108d259ccb37848506ae0034a358aff014609447cd832118ae313c58687e70c02504cac74b77a6b20dbcb3b4b6382be06b2490c39f0766416246bc92123c613cc0208f5283eb068c07986530c8e193c94780730352528446b8c0919724acc5b18b5f0daa2ddc27d81f507b64d741b88b7d1d762d420facb5f0daa1f3421f8261211a07d41908f9a83eb566c59b8d1519ae340c60385e90fce1804219818701e223bc0fa882f035532e63e687d507fa1db2604c7cd0faa0fc4171876d053e2d7e604836506e22d1246bc1a9251e03cc32986470d4a4acc46b4b49891641ea59dd5f506ca0dc459d48d780e632e446b8b3d0daa47f45a4837119d6055c6654b499692055c5af48d799721d040d194a100e61b1492c88d7052a2d0417186d507b613ec8fe908d1f360c840d74cb98f9a1b141f882e3087e0a7c1278b411eea2cf665c836506e22cf25a0cb4106e20dac6604b4196820d9459948a7914e1422a2dc7712aad514e4199445924603429b0d34d03354a3e95981a901e6194c32382e5052a0bac1fe83f107b61a94947936116c72d8c1b88ceea6c303cc329864705d60ff40d486a507b60fc41728295251e566c362935d06e22df47bac4e31ee94d7659b8d1519ae01f40c38f12a51f1b1492c928f06ca0dc459e8b5f16921b549429640a51f1f8c0d18b27289a332c2748fdca4b358b492c8371169a235e27188d6a4b32c8c66984e704ae3dd245cc8b9097148fe12f85f6a3cf062485f88dba4be06c246bc2591ee922ee46c88330ab206cc27f815d0aa920d60c3846b0e5a156c46b88db117620d49b082290361478e136810109e604e475380e926ee066a85fc189217d081e1168206a3ab09141ec51cf830e570a8b8d08d05863ca28b4c7e51fb9438e0c3815f1f2942fe235906b8e52156a48dc8fb12353f7612c945a9f5f1f9c3004fa38fce17ea7cfd14b1f693e5e7ee8fae9f2b09449ae81ac9f27172c2d54f8f8b9e1eba7c6c23309713e26206824c9eef1cac1f3874a9eeb1f9cb0986008533180447788eb110222dc25c82991a053d961fd8bb09eb74a3c0d64f5782aa0932753c1011d4d3c8e91f81b09e271f9c27193a281e71f3495380f2835f06bc66b8d151d77061c3f393a2835f1f8c75d8cd30e56061c3a58923123220cc43e81af07360efa75dc2590c024f1447783b32a153a9e05b80bb0bee593c2664e9f89ba055a3cac7950f2245c2683d4450b0d2cb63e68cc4909f188c31095868e8b0f6c675939528da0fc45d38cef2c82332a144c61d0c360b941758355060a0fc4a5f41218fca06c491f874681e70a2409096192cfe03ca36dc7cd272a2ecc1ed83f107fa335468c96412566344a079c0f319f112f60cf83d681e759fc0794351a69a1c7a14cd453199d03ce25e80f305be1f3421c40f38e8a12f433c80f305321b5465c8c091f2a1b5436d86dd0f9a4e54427429989ee03ce31c82b3097a192c74f838f10a221d442a889d109a1d1436d86dd0cf21f349ca827f0d8a0a6436a8cb918122cb442782e124d210fc14a824f1a0e0dd4599860111d64a0c1c78855102a) (q (ReplayFast.packedGroup 6 0x2d7c380870706962e0a682c1870e5658fa681c7e700f248445854cff95f64d345714b7599360db45ba4cf592aa0f9c4a14ce98b5e1552672c94b06e227d2668cd2d0db5333e13e83d8997f0fd421c4c038cca19fa5fec01b09092fee13c827705c12ebe48e8748975b075c4104bab869232f25c3c6270c5a1b5a49ac209126a4b9a5afc1870e563e52289c5cf0a252d06228844d2a3a283259ec4152bc2105a29cc7e102be14e259dc24b02752cde0c48f5a96633ee4597c2b51f7d2cae12581388223107c0884b23847a10f202bc05719f12c862e194f2942f1f7450b4ae7832a15f250bc2550e99284e0ea841f2579015e0d48056940709646f7494f84b2061c3f1815f1257514c0d645398b8214e2468c04902f1229e34986ba90ef09e413e83d28f771a74ab847b7a62e1d221a5c7d30f9a0d2a3a6c42d0e9914e6128935111de23b441787790a7206b23a6c5c10e0e1d163dd93508b2324ac3cc4559a8ee109c0ea93ee89ff199433d434b8f5a0a6634986bc84530fc4662405780ae1f346618cb909fe015c3e68cc3272a57dc3628b5f0fc60a645a085590bd209643a687450e5206243db8b3b08660f9c37e8229108e13a4477890501a22c849a88923069616bc11d81d30b22144c59847b780ae1f346038cc28e9b015c5af829916821f3466193952bee1d3459d86fd09c62cf23a6c05716be0a642ac84ff0a1e189c31686d716821f34661939501e60fc4a8e8b3d0cf61304271962922cd0a663f184ff00ae1f3466193952bee49a41ed83f10ad22cf414c8b288e8b32fc1b58b2e8ab3015c5af87cd19864e54afb80f31682156437e8c0716751bf61f396408ab31374274855916551656368959289ff015c3e68cc3197213fa2acc6d10d9a253a27fd2b300ae1f3466193950b0d12de2ca84b689730f6c934405780ae33e207ac19f01ea547224ac015004603a2237c26f28c111b62b48cf486f7485c9434057a566015a14dc8d1217d0a66a1e807d04ae06c49228833288a3342114c91d0f6e1c04a2341af82ca1c247ca40f58dfa0f6203cc18704b20f7c9a240578e9a0acc36786d30daa03cc3e686c50faa4e543c58057035e2ec467f8cd3142a17bc26c8433030e01e4a36946107fa2ccc127823f04c201f40788bfd180634242b3850f0a2e3414687816103ae558203ccbb119a6061c26c8a13142e0d1c68a914b0fc658b40688923123220cc44888bd10fa4f4cae1837510e62164284837b0972124c03c80f4835f1d3414c87cd0e9a4e542c286d301e6015c33d87e709c61d343c587cd272a0acc36786d5068e1b143ea847307b606bc5d58bb517461cac0688c0112462464114822704b622f443e84b9053611bc236960e88e74e5421f8eab047e2ff42b384510b0e143c31b41af89c64e5433d878b07b606bc9538b372c822c8a0d7c3db021e01f427d81af211a5694794405780ae1d3414cc7cd1971015e67587450daa1d34453878b0f9a4e5415983470d8a17a43f380571a1a2ed46818cd703120964219872d0c0223bc47588d51102210c2ac855b09fe11cc2388299166e583c66283db28dd0a662f487d30d8a03c4a0a8821092a16540e985ad1a21015e3f387450daa1d34453878b0f9a4e5415986cf0da60d1c07986c51406043c662837507b621cc43b88591016015c5d58ba32bf62eb4ae887010e0e1edc5db88ef269a3ebc12a8b8680af0964a1e93a3244e00bc042805700b6016414c4a038fce1d1436a874d114e1e2c3e69395140617a43e986c517562e8c5738bad0866062c395825b01e21804a0a88ef11d6125446a8843104215642ca81d309fe16b45d74a038e8a1b5445387cd08721d343c587cd07b659043f38259287a489c30088ef123a3344a2383b117f51e2e1f893af053e48ea3a2c6d50e9a229c3e693950d9e1b4c07987d50f161d14a36946107fa093c11f826117fa33ac3f38a0297fb57cc242800d054248741704a038bd2159c2288601140633945d38ccb164e2ff447586370866061c07885171042075c674474599de1b543a288a799d61374672474599d6229c3ea874d0f161f349ca86d5174e1d143f182590c0223bc475891d116e3ddc591958f199d229e6758557068e1d3415988a70fc61f543c587cd272a2e9c7ee8cca8e8b1d1466255fb92fe260431b4a19943e288431b4a15942a286431b478b87e21e2a604cc0903b9574e020809e8f6f1cb40c587d30faa235444087b68e9b56fc3a65511a106123483d474d8f9a4a9c3a648d18e522344a88474da5661d34ae99617014203cc369867f0daa2d9427d8f288f6f15649ff84ff06ee1bfa3a6c7cd254e57ea3a4c74d0f6e1d22afdcb7719d9253e4a7894d0c6d57d6394874aabc703cc35e55d395ca2ecaa5fd5d3058e517a684c8b91a11058ea5f8162aba31f9439587471246246447988bd10fa180411482270972142414d55bf8f9a4cc2650c7090e0e3282ad3c7e50e0e17ec3ddc8ef11da247447d87470f764b9aacdc0bd0609360e6c787091b05561e2d6950b848a159aa5fc323297d497e92f94489173062c45c54f38f3224d410454bfa1ce0c3484754a18ee6101a9f1d3e30f35526669a96411a3d22e6235872d11714c8e2c293230b0d504e0c3935ca8170ad4772535d8fc24e8a678cce319e233da9acc53d0acd4d1ead391b2a3cf09448f340cd84aa) (ReplayFast.packedGroup 6 0x35ae26e8d6a927724ec7e74f91891a3e42a5dc49121bd4d6e3f3935a90770c5c41d5499847e092c09b54778b0e14442c24937a76e24dc205451583d2145204ac285012a0baaa37c72b07c202be3f280aea8a71c1c750c7e52716519a3ebc7d70d3a0c2475080bd04995116ae1822d081150f638285bd281150be0c38110a82b0de411d888d28ed503613d8277067501d61f68729031201d202ec05d04e53c8e0c48f23288d4fbe2a58586a6e3170c9b8493d8fba24f29e9c3ed0a7123360af818707ce0de40ea8111239e1efc466887e926b10b449a4d67885a359a9a1c07d0c063afa98bd3e305c9470e1d690209f1f2464b1b40cd819a3e3c8e192b31b79470e959836b1a613e3e0d480cd25662db27abc2511d77057c92c4b518d261ae2493c72b2c6d045612d8eba819b1f349ca87cd08720f6c1f88f57022a4f4c7ab83db07e204545a881a90f9a4844066411596a2470c08f811509d2096c3e692110fca1f4c6a68c3308661cac0c38b07268604844938dc51b4a1c047c78db6a3875904a4c836b1a993d5e5a881a915e20fc41ed87cd24224c5c5b74c0f8d6e18da5a8c7cd272a2d425f6cf5700512d460d48bed0f9a48445a885f903521f3421c83f1285217e46078dc296a31f3490887cd087206a45c087e71616057c12c85f907b60fc45a881872852489a8d2d50311a13cb68d291c3091a3cb29f1c04101354f8611e85f0a7a713a45ed4c0f86d634ec6078d0d1a494ebe23e80709a3709440af8d1aa68b0de4a3b4bc5870e0eda3d6c7d30f9a1eb2066c7e5019a096c30088ef123a03445e2836b177103363f28ae3019a2baa5f6cbed177e0dac57c53179696253c5825301802600840714c198842306295ec43f047e0f5a94cc00d29754a1e110854b0435342654c8d091519498e3e987d52b0d49661bc8558a48b15542c351498b824f8a84ac64f0d713d5e3eb81511ead409e81390950736452291dc1eb2ccd481e136810109e604e28fbc3d505a60f62750c0c11d4146b694c8492a2970964090514184fa055439250d7a28a0e54848506da0de44dc1ce918a9fbb053c0bd4f8d830e0ef228ac5150b592ba65748afe9eeb1bd41c345ab8202133228ac5ab0a2a17927b2c0fd00e13cae02d8f298062498a755c3ed142d3a8634e83089bdf17dc27a4de58c9213fa6efc25f01ba04d26ecc66d0901355e11f906c8daf186c36b4b3b847e2cea69cc417061134b632384fe8daf187436b4d238b5a2f9a684c4d714f1340e2dd8db499ff18f44034b2b8fa61f5c3e68b2a99a31a6c2544c079e6a472c24691ac97cf17842aa4be3816e02d41264b7796ee59225ded34d01cd0436006800f02192eb60348484973b00441c1422fab7e08ba2adc72908d63e342ad4b7581820932595d30105612c3610780e895ef08f49f0422f835208ba57ac14f02f12bbe86b906f061e40ea36dc3e70db52ba63808748869708fc595422f80ae0d2c117836306ca2bda117c22f06962ba402b8371177922e65d6882a869722e41178f2b25660d2a3a6c15f04a21f743838b5e86971d3402b834b06c622e411793d1161a1f949a68b0904a2330c07987cd180e342249ac7710b76075c49a474d8e9a22e411787cd254e2c323a6c74d069622e457747458e0e1f943a24aef8f9a4a9c02b83630f9a4844584474d869606a43a649278b6a075c493474d80ae0d8c45c87e504b22e0c1f6874c869722e41178d3915de4d3445c822f181a08bc45c8aef15ea1f9412c80f32cba348c0af8b5f0e020d2a57ad3d10f9a301c02b8b3f06da318a577c3ed117208bc3e68aef15e92c1e0c3872b04b21c1cb20811f02412bd69088c0c95df34e450b8d4095cb580c3a448b9845e1f34953805706e20d9459f4819802e041c9cf41af83121ca41f681ae853303cc14c44738e520624144d4df0e9508be3e692a7045e0a2423992b317d511ce117828900ae0dc49598af4845f0a24117847325663792239c7cd254e015c1b8822f05124acc5be422fa8d24acc144847318761b5402b83ed035236248fe8b7b00fa032411746db8fba09440b0870516bd11ce3e692a70f9a484414486db2566015c1b88b4d07ce11ca36dc05706de1e2c9598ea088e71f8c02b837101e62d34583825102be2d7c380870706962dfa144c7cd254e0a2402b847317da0dc457c44738daa17e48fe828901e613fc36786d300ae1f3436287d50fca1b6c57b8bcf17c60db412d80f1173a18043c588ef178a247445c8be708e60f6c06846db8fca1b542fc91fd051203cc27f86cf0da6015c3e686c50faa0dc45728aef0f162bac395858508e60f6c92c8c010d56095467f428985122dd42fc942f0f9a4a9c36a8dd91b1a03cc27f86cf0da6015c3e686c50faa1b6c5c0878b00fa03c46ab88b91bbe11cc1ed9211103230fa5bac7cd254e0a245ba878b00ae0dc4a1787cd1a062d425bac0570f9a4a9c6684b4f813e010409c428983520a22146c04b01450a2636a80570f9a34b4144878b0bf247f4b359641169e48448a0428981e613fc12c86d50bf247f427d8ebb11e21b0c696805716ea0284b24805701e60a341448b1b00fa03c4a068ed69a5b1b542fc84fb23fa096407984ff00ae0dc4696878b1ec934b602b836f01e61b14b3b8f750d4a0c8c14696149a230c4c81c4d0fa40e47da686c7e700f134265a783e702be))))) (q (q (q (ReplayFast.packedGroup 6 0x4502480c0eb1c8617bc2f48e591202384c08d8e5d22835764753d65f09d93976480804309aa122c7498e7d038e0194620809b1c9b0404513c26b0271240672c80430bce13547498901091639f4ae481c7089a019462086692c9e52bc16b82df0136040425e8e4523f2398c0968ea724de48b41268e4d0e4a45041a48a2707763972480c0eb1c8619142f785e92bb2202444b88c109da0dc41b9887a901317bc2f4966e81d73a4cb4080eb1c26013c72c8901252256ec15988091c0124062f785e906160ccc19c8e4d1d2a1a3c36e863d0d5a240427556818922122cb418e0081d75a0470080eb09165a0e7498e7d05ba5722075d6811c02013c72c811b01d60b7474940eb807217bc2f480eaad0300e402785ef0bd207644048119056603ae27688c51182205c44b92a51d2a03ac1858335299e3932404c04f006607642f785e905ea2024042800700b23914b408e1309da231440b80cb06163a4c1689290ad0300cc17a81d91012021402c8e450bde17a427688c1112e4a9474a8e9305a24c2a404c5ef0bd2202446184ec85eb047c72c41d989223a4c9118e6e815b22c405682f503b21fd2b3fc7ed087159f619a9430aa2b1914a8a405380a6196490e43c18fce0f02414c2751051553e02280632a9d59e62e593f6aa7b1c3c38a8594aa1f0314a9e505380de414a8fdc0112a1d3f6e8fd82b09f5b3eb41d9839d1fb55446a888edaa0a719d42424fad9f5a0e7c8294d838c4a18743404d818dee0e1255ccd830e161c1c6c04ab7956e2ae43848ae0956f1c2c3838ab6acef01ec0ee46f98e6e1f6437c8566ace736a43838da6acdf5764b2f84eaab63073cad8566d85b6060ab33c66b055d598e128825315e1483e3ee87730816483c3cc52ef8ed64bbab2fc8c311311bbe37886ef0fb11cc616a93128e5f1cc43978636981f1ad460752d984da4b62b2cc24b09a159563f88cc4a847095ca114f1381023c4a045c7e704b613a430040898116000404456038d9203bc9e55593ab2643da6ecc4811bb2571633887d8ab47571433d4cb58fe64842650cca119695226754835f0daa37624efd46313bd4c9637d8029265e018c1af5105a20a4c94ad14cb5993e1c2c65a50af856a0b048574ae595ca59228f6c6c92c0652228ebd1d723e2162c8f656498fc61b9248dc5b70a0247aa485c6c70fc61b94485891111aa59223cbc91b0f2d59460c981d0ac97403c8e28533232d592645e855aa257189c33d510f8d92210a882d10523652ff63158bfca217189c5d64fd1a21e442c89585371fa1591e1e1815aac8b027402f806509a1580eb0186e4ac8716dc38291aeac7f4484886852d1fa558e60288460ac571a5435d561f8bb61ecaab0c7e309c65582b06c2d52c2157be16194f88ccb1994a7653cdaa6657e42f2516383fe080c7e4515ba2ce456c24591629f3b05449e648d38b62234a3fdc7fb1f393d8634e8f60a2db19148b64fdd84323f722eac7eb0ba93e4e3bd8f92a39f0f9c8e740f58e7a03d28dac6532369523639b948ca9f318fca7c44bd8e7a12f29b7c67526dd146e34d95ee8333066428d486b886a21aa9e5c4e727952d0e0328b42ab27429415b9048ab0b1304ad7520b80ca01847e7490191822402873c26d0be140d60088019013d0c6e18d95849f3b40d4b0f920b062e3dca74fc04720a90c7618e90e71f3a0c5c8474ac9957e2b242808ab486370c6c74f4c4f989e315a18dc33106360cb47a24e9f9d3e3d2c18c8f5e9d3f0cbcac94c4f989e311c62d8b911d3e316285ed0bd223547feb0691ff09ae3662b14c0130036027ab12c0652b5d588632386bcac1b47fc6de5517891646029a9c6512929449633684c52be544168f6852d2055424e8498fb89277441449d912481d7194c0755081aa2e4202887d10f1fae14c47e5510f8a6a14cc88750e7863a439a7d1c7e726a63e8a884c0ff026919be33782aa90531a444148506a06340c48844def827a58046ab8deea07714f49104f618cde58327a6c6650c9a19fa18ec31d06323d8218ecf4d063a40eab0fd0350632482a0abcc4718ae2e440ab8c5aab270c741989038aa2f324426e8c88a99312348e84d6b9ad635d2a05c0b1299146c690b931ea06340c4a058edaa137190484d4fe99fd23fc42958feca2db18f484c515d8c7e19148d84f339e6614dc296916c9e67457429791589e373c6c75b8ebd0a563b1278dcf1b0a6e14b47994f1b9e3614bc78a50938a5a424a7eec0490a863f72884cef120920ae48525105a24a14bc29b91089ddb0044a8b4eeb9dda441c8828eea9ddb564c882848b1dd9564eac98eeea20b123c2489104a197447418c90caac3b1994b0dc6470cfd5866a8e8584ac2f446c77884912219584e59d8af7027617dc5d65463a8c63bc2b07c5870afa06542b355f7952e138c54d55e18d9a49cc2d554bb89b232222eac5d50be1439677394bb21c95746786917b0922461a5f6c27d17d949861979260ab7f190c41d50b980b6016485c5593891a4442ac7d65906463e741909658a3eb411c1978f6c862b0c54ac750cfa23644342459112862b47d486783152095563e864910106324112573cae703a14d662c393590b09561e1f38b5eab0b3e1486d831720e950b6009802101d13636a168d8caac34ad47d75503a04614ac80454f383ae16d4ac254df8c8a21ea7e7c5670b09) (ReplayFast.packedGroup 6 0xe7405987f510022e32052c10f045608dc41780a5075206b2052c91d0bda1fdc2f7844504e2228423c863900661ba440684430c3e1f143e18231046e0ea404382b30572198c0df830b0d521864375880f001602942e384570d4f382c2e9cd6f1c11171e7128e1d1c364a3470b445784324fb20dfc2710c721ba4221861f037e115c30c86a70b8e148c2e98e0b25f6381a2e9c049043224e490d8e5e8b8f1f0c3dc921888af185c22b449984e22254221868f0632186422bc703123d115631c85ff1bfa37c401f92a485eb226c47282f51bfa37e4298880885eb22543fb861f0c7217bc2f680330dd20bd429885371d0a38ac97d88e31ced0bd644d88e50c7206d44048457023e39420dac8bf1c26047c72b405581d618e46fd80551d1a14c422b811f1ca9015631c80eb00661ba4743861f036a13c471685370a7601520dac5ef0bd617a42cc8e810bfe225444b88a1118211e424c84ed1d2202ac058810f1c1e392419b80e70ba6066a000c02f01d618e40da86a50002196c02282f50a4614dc2958e2d1d0e071ca4b42f58bde17a422a8897118213ac36e8e5480ab17ac6bf4001836a187c31c85ef0bda000402a806505ea115444a889b0fee228446388e5088a11e428188091cea39c473b8d6f0b8d13c62a1930685eb000403280550c9a06d42f785ed0a6214dc2958df3112a1fdc22282f509e239d26f9d5d9254a38f470a8e3b0072071c7ee8e0480030004a7185c69adf150ca8945c7836a19342f785e90b8e38549268897118213ac36e8e32901317ac2f4952e8b8f06d440486dd037f0ecc70c41b5800218e445f803f0dd2576444a889f1142215c3fb85c70c8e3a246b781b5076638ba0dac6230c4217bc2f585e70086053c01480a509323a0c05d80c3018a02fc7088e4b036a06fc15980989adf17bc2f6805500ca111473d45c7917e576444a87f70bde17b41d98e2d0b8e015403284451cf1171e31c803f0dd23a1c0a780432bb2226c47288951142188c31085ef0bd6179c2f48d6f00523a3405284991d02030c05f85310b8e06d40f98af49adf188c310861f0bde17ac0218543029e4c1c0148599014a126474046e98a561ba245fcd6f1d22194c71f4001821e000402a80650bde17b42f48e1309da22fc3fb844505eb39e43268e368003043c30f85ef0bda17a470085370a5637cc70984ed117e23043fb8897254a000417a84450c9a38dc70a92fb1c7537ce08786390bde17a46f98ea708b13806087863908ad1ba622d92970a0717ac2f686e90a0537ce01f82f51adf191c3268e4088af17bc2f484ed2cbe115217ac03d007200fc31186210bce38fc7078e2d0ca604b40938e911caa49bc91686dd1c924e4c1898cf881d7188c31086390c3617ac2f385ed01d635bc248848b1bf639e4af9964f00ca52bc2ae8e870a561ba428187fd113638046f9810108ba493401580391c5a383c22b82f49c03071c0e78e2d075639826f9c09b005611726b7c0eb1cd9240609685f6918b388c1d88e64918717ac2f686e90a4e230cace8502918717ac2f4878f0a4e1712075c0eb114b1934282ce35075e399222bc0b717c606d409693e281d7124424580eb0c9a187c30d85eb0bd2115c6f88df3007e02246fb92fb0aba37b42438537249a006444d92f511ca14eca978df8811317ac2f6808888af19342f585ed08ae38dc01f84f11cea022629586e90112224a278c3b31c4a15040a795ca88af193431186210c36179c62094af2c9e01942ae84571c7613c429185310a6e3a1471495c90086071c33c809b0b0e0404303920717c649b2278c03f0c3652bc2ae80652c9e224c44a889f112e228442b88c108f239fc26384f11c1653e41d982b325e638a2278c6230c4217ac2f48041017600a4278809b0ada15c40e593f91bb513c62f785e9021e13c436e8e4e88af019431186210c7217ac2f385ed0a561ba428187fd2aa6226c22e924d259e00ac01f8e151c0a38e40e380bb098e026c17ac029025a48b2075c64d0c8e18e430d85eb0bda39ec7208dfd295e00fc2ae8e890a561ba422e8089a52e140a017c4571cde02247008047005e398c0758e31074e48a47214089a28217bc2f482f5005e398c0758e31034e4504462880d1cb2047c1638088805f00bc74944798bde17ac3468496805f03ac71885051c0200bc8a085ef0bd211e415982d51cb2391408f805909da021440688c488f3141470091410bde17a423c88a511860bd617a84ec88f3115c737864b228217b43b587310d02391433484791cf9141622b89011cdd115e0758e31007a45042f785e908ae18e422c8897118213ac74986471cba3a5222bc0eb1c62450401e85eb0bd21414747853308ae226c47285c70402399a2cdc0ab093114160758e31228214147458e930bd6179c2f685e91ae235cc6b7859b252318142b795a28a0b00f42968457252e14128a0c0eb1c624504737803d0922122c7008e931cfa19a403294af0aba3a2c29685050ffa226c22e86390c8a390c16e80450d0215cc04f5141920238042478e931cfa192c334921f001a450424351f98a464b2a8a0c64b0cf615ac9654901808e487c3258e928a0b17ac2f681430a0903ae0758e6f120258e272ec6dd1cb12406075854f1cdd238e02d844483b317ac2f488c911c6529c2e240eb81d6390c4808e0103b20bd4709c5ef0bd2)) (q (ReplayFast.packedGroup 6 0x39b45a895531d21115e0758456894b145c2ca423988aa03ae03b85ed01d608e42ba8599094a18646cf44a589aa12942f68db28c331c2c017459981d61662252c7eb094908e6075802f0bda08e42cc85cb0b9236c46d987051b3d16662f584ff8bda36aa11cc0eb0bd617b46d5807709aa08e49fa959084731864075c56f00ee000426a85990fd603ac27f8239094b172c9f08f92847317bc2f585e7152a365454984cb0ac611ec3bb87d881d708e4000856908be166401785eb094a39b42e5852b1ae23a1c24580ea8b3308e42b7802f0a331c243858dc68947132c42f855d08f6091c0ec85ac888b158c3ec4289a4c6132a11cc6410ade15a401785eb1b42172cb3941d98efe1e0c31b407789aa11149fb8663088a00bc2f585e900ee3a340ec8e6d0a6236d46d1856d0ad6143414441d9888a01dc7468001005e17a40ec8e870a7a368c910853500a238b20ecc5ef0bd2111403b8e8d1b2e17ac6da84a1000200bc46185271d22076428140778cc600042f484d5047252a49a580771ae6117c2b68bd900fa04f45b642398002113c33185e9088a00bc26a869b04721a9c2f785e91b2e17ac6da84a3152e198c222844f000200bc2f384d50aba14642d0850d0a2e368c2ca85990a6213447158e0d0482040495193e71bf108e62f785e91b2e17ac6da8a970d52157428c850d0a2e368c11c85990a62012471546a98bd21a9e3538da30a5614c474246a78bd215b42b582898aaa2f646df815d07da0a2234dc02f088a39ac2f485eb1b6a39943c98dc10ef61fb43d7466388aa1114320c4d527ed18662f785ed1b25166629b85351cd50a263e1822b046e1ee414444f19cf2122c736444981021122276c10109a1129674685310a6a39b47168051244111261f78598888b11142f585ed08aa11246d544558bda17a46d64449888a00bc2e485cb0bda367c3858db2888b00042f585e70bd21354222844908aa13c425284ab001e02fc90f8e6d0c32134427684c88c3317ac2f385e90f9a1f4cad186158ade36d2278c449088a174a22ac449088a13c422a85d3818612aa2e3c3ed0b331f0c11582370f72490a2b0c7d5098a159a278c4490bd617a4276c6071b69115622a8561088a179c12680bf2b9d11562248445005e17ac22a854b094a13b42958da089db17ac2f384c91cea122c6b844c98aca131c1264455805e11242228454893317bc2f585e91ba215a46e444558bd617a493984ab017e115471485371b6a15a46d044558c8214ac28187fd1136577432085e71c0600f412686e90aca122c7034449888a00bc2cc859d0b3e115422484a3093215a430386050ae215bc2e684f11d0e14ac28187fd1136171c743844f0002179c27685d30d7e093426384c90ace1be4aa245d3805e190401580430dd2166e2488dfa89e300042f395a289331124017844508aa113c27885230a9615b42b5859b0a061ff444d8001005e17a426a85050932171e9268e2c893319ec27f84eb0931166e278856b0ada112422a8599088a113c00084d51d0e166c33d84ff093319a424c459b8bd2158c2758e7509162a0a278c449094600bc000844508aa16742cc84570a6e14ac71484f11d0d157e08092e489e317a454b85e709e235cc02184911bed14bead58d728893112401744558b3a00042f395231cda4a4422a44ed802600940bd4455805e112401780010b321154a918e690a5e388c736859d088a179c2f484a30a0a13b42784505abee2a0a278c44f09d61afc2b38669098a48bc33d44ed805e013c28244eb8cce1cdc31b4455805e115422b85470a96231224cd6592cd1115e2f48da288ab167400085e70ad218142b7845f2b4639b2222c02f088a1284224c5ef0bd2365c2b485cb0ade36446ce87051b35111e2b5867a888b1a6c34f862500020bd422f8001005e17ac2f382f5069e18142b7867b1cda1f642af8da10a563a1a1a7c5eb0bd236d217ac5eb0bd215a46da42f1809a02ec07142398b2a132c26880bb021200a20dfc5ef0bd602c43488446836b189435e4147839e02ce022957880ef487c915949508be37ac22480b2800300bc000864b0ca201dc748864b0c3e051c743953b1186415474641478a7a11849ef80111bf64bd424780eb8aba39e2059c53d1bed0296032809e811305340bf40778002192c3288e911caa1b746ba4055865a4a7a000c001005e22940008e6c801717bc2f5859a800300bc075861f00020154323864d08aa225417a88a1001637f46f88479007e02246fa8df70b3213c41d98dec8017225c46088951142187431c85ef0bd200cc37481b508f213b42758119023e002c7028e3b296638e2005c10f112a228423c863900661ba430f861d001601dc43d830b06320ecc0528e0b0ba6380a052c2f11c4e52cc714400b876617b444a87f70bde1114138810f114211e431c80330dd2226c47c889f101a110c30f8231046e08e405286630752021c15982b90016185437584990b8e02cc3fa8147037e0c2c35382f188ae02ec05c8e4680170e7443682390f8a0d3c44585ed0fee17bc22283af04e2228423c86390dd222c422187bf046208dc2048619037e051c00580b30d1e0bc20dfc7c50f86248c41b81be8c3309c43e287c3046208dc11c83190d5202cc30c87f5028e20da331c271114211e401986e9088608c41158237047201ec43d83190752) (ReplayFast.packedGroup 6 0x12669b7810b20a511e62e08255281111160f282630b9a087a1a7c5b711fd0bd611f843e847322e40d642378e2e1c4431b41ed8da61f620a2c25f01ba0882005c25526cd00062f687b9046e08ac2f585ef0f860004380800b047205146e684990ae215bc5f08dd303da165461c41ed8bde051400585eb047217b46e6856f0ad2000426a93770e3d05160a284d527ee08e20a2c239001600042f785ed0b9252b40a2856f0ebe35ec2788ec90a2d051611c85cb0b9205120f4c1ed03d108e62f785e90016365a017d3f10f31002e00584450f9a17b42f484d51b5a00bc2ae84d1020214ba017c5e9088a13543dc823704561f0c000800b0f961f243e68239069e1d6c2f68dad05ea2a5c54c82890b0e00bc2508195098e52b423d8d730c6e192423c42f58e0215b4ade82f4894b09ac21b434f888a0d3a22bc6490cf511163f9800a8473002c3f9823884d30fb43a642398bd208e422b800b0f92000437982692b7216a41228445048e17a43ad94ad0b0e35cc31a86330c3e189c33d8479ab56237c28b445780161f2400086f304d256e422287ef0fd61c7a222c7f30bda17a46d680010e221c043e1822b046e1ee42f4856d05eb30c45ec8dbf07da478a134c0010a9217b42f482691b5a181400542898996129442f42698016000437987cd0f921f2c2f384d5005e129442f859f0f4e1d6c30282690bc900be01784d084d3132412e8586801717a4134800b00020a242a48da2851309a422285eb001617a46ed82f50511111614484d5088a115c2ae8502888b09a423c84a1051209a400580010bd213540df84450de2141422780010bd218dc32a86491b4635cc38b85171b7e15b403985c717b11116134800b0bd2368c14485e709aa14342d482450ac2111222ac3f524910a2622a82698c8206ae303843c80170a2426a800b0a161d0429181ab0be209a42c141ab8356142c00585eb0bda172c6d5459582c212e47ca41ab85121d040d5450b8bda142a290c1ef0f0a105a144c5ed0512142e2f4800b1b590a2600585ed0512142c2908db1001617b42bd8bd48a43002c0008523295a179c0d185830ea21d7c2788517295e186c31386d10b2a1c8a285c0010bda36143b1926889ff19a4a5742898bd613fc005c00b0a1604042f582888a2f166c736450b80160904291800109aa142c2b785f10b961c7a285c00b08f304042f4852e8017142c00584d50a46000423c855d0ac6148442f94ad0a2e1d7c73685e71d0e14943ec859d1d19145e00085230a2e1c7a2cac77b0fb11486291800b0a1611e42b2855d089a00042f484d50fa61314a9884490a42161c6f28d73152e52b46188d5d2b56237c20f95d08a43002c3e985230a1611e42ae84c509aa115ca98844d000217a454b953d0bc911e600085e909aa13342688d73295a11e43af84f08a2f1dec2f387d8888b1114268450b8ade148c000871f00161354b3c41ab8a46051638f8000801713540df8523000217ac005814510be1334366844d0aba0d3c2b7850b035636e2285c6552442004c31b41ab800215bc6f285710a16000438087c30bd608ac11b87b91cda1d0c7438491124614b441981ab17ad0516227800b09aa148c00094ad028a14842ae802509a2165432484f10a1505160008523295a0514285c5eb1ae106fe368847b09a105160a281bf08f300042628de509e106fe1a785710a46002c0a280010bce1354268949f1cda3a1c2488dfb0a5a14947168e8d0086181c264922d042205ea0a2c5eb0bd21852005c0010bd617a437a800b028a1d8c2b9856f0ebe49445f48d5307be39820a2c1450bd636e20a2c7b9046e08ac2f587c300021bd438081bf08f205147ca8bd6828b0fb40a244798de6179c23c41bf80021bcc2f381bf08f306542b086ee837f17ac0b28bd6828b0f6c92883e11785002e26a84cf10be000430f866500021bcc37a86e70bd617b47408e5b1d0e051428588c9116611e40df800b1d223924a198e0e83d307a401444a5848e131c2d644a387ce3d42144cd7116d6139c6db40eba92a04f2000c5e9000203ac11cc5eb1b6901de26584cd0faa00be1258566800308e403b80eb005e0a2422880010bd2115428284a4851317b42f484d5099615746d6402f8a2e08e40758077000217a426a845505121134017885f0946091c56982318ef616b2017c0770fa654c426a823901d611541448563089a115c22487d30b5e00bc07580010f7e08c411585e90a0a30c46ae85950dfe0ddc509841f125e20e228bc619005d140e26584cd0fa64faa22bc5a50b4e1f4c9f9444983de4e5a11cc0eb0bde17a46cb402f81d601dc2f785ed0bd200bc22482391b9e372c6eb850d0b9e552a11cc23901d617a46d1856d0ad61354000807701d6112401785e90b0e341c22b885f0996091c22685a70946173c5694457889203ac6838587005e01dc2f487d30b4a173c6e0444981d601dc00085ef0bd6179c2f685e909aa37746e88ddb099e15b42b58d8717d2378c2248503194e217c3e687d3019a568c72a402f81d600bc2f585e90472115c6ed856b0e0e378a281c5e90bd617bc6e8810116f2139c6f0445781d608e401785ef0bd2115c6e5856b0e0e375222bc4d5000201dc07582390bd2115c265844d152e128a22bc00100ee08e43c3802f0bd6179c3e687d308ae15ac28695a30b4a3a0474385470a06))) (q (q (ReplayFast.packedGroup 6 0x41723d4c26b0bed1e8e13280911146073c0608d7f21f915ce03280450ae6027a286d4012b5e0d7a249c7a90f461f621b7c50d20a615cc05080652ba6481c81a9213021a4d0433a849904f2113424988ab0b0e238c574836f0d32247c389909486df0194ae9809f00860f6c05092070b0e15241b78223068a4f445ff8cf719f6285c67e4ae9a0a64d0433a8ea904f2554422692510dea247c5f4813319720e2248fc64f19a1238e2b980a100ca574c08688e3255a04cc21b48e380ca15cc04f80430a1a4a3457f48ab8142224490944938ae60284286921309262246135927a89271434754857301420194ae9809f0086484c0cf8de1021a01cc47183d507b6370c829920708d24ab426a88ab15d2248c47988912c62124c5e748ab9b122ba4455849291c714342b980a124260f0c2524573839e520a286c10d00ca5004ad7835f01fe372c050410d821a01942b9809d008a02849b78dcb0ae61434050410d8ae602847588573021a235658e8cb0821b15cc66180650ae6027402280430082003c0508267021a36ac10d410d8ae6043495988679b2e32aa1ebc19307e637841eb410d8ae601cc234810d162a238c2718b1a821b01942b9809d01424ed4133955100e611a448f84e510ce2c94086486784b6247c6ea81151966219c47788d51b922fe4a039675195207bc63b491f99060dac63048e3962a2bf46eb8b1a8ae74dbc032807308d2043c2b98db91ba2027cae9802b008e01146ee85f911c60c2c1358d0b095a040409c84d50976247c6804dab83c653aa680cb991926340463c491f969e24bc48f80ab0196204440b8dab1142227caee86110935342e47193d100ca374404f95d3090a186c31286b91a1536ae29185869a1701141a248e39af637446ee88e300ca027c02295d300e611a46e98d0b06564a04af84d0b98b22e442718d0184b23752471c5731bba01946e8809f008a50fcae98db926de01cc2348b4f1b5635ec54b826b11c62bcc1b486dd0fce09648d68cba91c711a46768d191766238c3f282591a1646b42b284d509ae575c2fb8d009bc319c439e94ae9b570c8418883291b562a5a6eed2b319224acc6ee83691b7937769598d309bb70fcc98d40d18e5603426e4c8a3049a37246524dd39ba6320a6ebc2551bab1f9c8d64dd3aae6312a6e8c1cf0949373626e8c7a9b97073c47a4dc9830a41aa6dcc57302e936d665e8c4d06d233e26d9c5c104aa4df22b9c5731b6304cc3a84dad826610f247ad0af2cca23d26d5d4312079366e6458c9727562fca5a7cf59056a3d3a2b9c0650ae60404758826b169d15ce03292f318823b2424285730c4e027c02287f10ae640d41358cc524f61d8c1c38afe8c333eb430c4d9796320dac6324d958d261a543ec4d93830e0f9ca244d858b7a325a6bfc155005135ee9e8819a9adf242421e4d538c3653925f0c64517c134961a993d52ac5337e3e5843e99a34b7c31b869906b932e61e68f8898d31a4c34c936c8d67500466886b298731874a6d4c0184821f341ae46b38d660d6a5f4d615058245ca38ad15d22da41ea387c70f0e2a18da5f0c03f17c12f96120835c97c34e7422d4bd789d259d25eac3df1a492c76634836b16392f0e21e87c908312ebe39e8400964b04045924b8d8fda54925bcc6a1082d13be27784ad0d652dd616c9492964b324c631836b162d2a5e84c82b521892a4e1939256950714542f0498d86be03cc453498b9f6a0e5c82c492fa0f60ad485b491fa1120ad485d490984820d7a47fc10101f612a247ad0af20c52396199957091b7062446d948491c70fbc0c4925f2909235e07f835e88c3553423048cb8d320cdcac546e192121b82464c193210d0cae195831f2be10cae47a904b06563dca462c73d11ad230e879839b1fad186630c907e917f099cb2848b988420de4a08946527fd22ce255953f2a1e4d0425348b18c3a19fa452c6270c3e19ea2c4c5892a1d222e1ce83af07663f6243dc87b07360eb489e487ba0060e547f24823830e208c8e7486d87f6520a41bc8cb255d203e30e862d0e45202632386b88beb090c37744098bea4f02105c40b03aa24dc44684d5107e04e4063820a880f0de447788eb1102221c2048407045a0bb41de829506b5200630f86b88ffb097c10f47f58866061c41247ef85023b2a3e2c7f119711f0e3e192b317c91f0e3a085f90b0d1efe26f93b68f734b9c5d789308f330e7c826477fa566161a3adc7f1254d1d463f8843c8e2f1c1c88147118fe24842381c42b0f791be621084a088ab1fc422a46f1860202f45ba46eb86d61b243f3808b09d24ad2354c7dd0d511ba67998fe88d530a5c48246a787d20fb464a45198a3259ca34dc98d131600a2332c6970955198e3108633153e2a3c5508a950e0a1c6c8eb46418c56188c33d461984fe3eb489f839b201918569f480028c0f18a4310867c8bcf18ac311867c8b8f18c431186b88b3b18bc31086b88b37189430e867a8b334f5c10d4595897631022b0c117019514be01a81fd019d145e66f885487cb007c007817881a31f941f2829701a2300448c8227844e2c92286ceb102e9142e34786b08a0b458c79e82011ed1140e6158da90b82368a278c75f2c1d0a0e30e8282899313247f2852b1fc1132629b852d228d131e32894aa85e7184c45882f289430f841bc872b0ee63e3c43e88872889) (ReplayFast.packedGroup 6 0x59fc40d80c9142a28649828a1d159e26744f8837100f63a6a50cc3f3143128764af81f300460054070881b142a4c1450a85af08522b3250cc7ed0c66009c00e80230c520e1c1578cb927b64e7a50ac633004e1884011862f002a1e2c1c3921d19720c1c35e87fa9037257c959967f07b61fb465886330c4218bc3148a09143a2854270881b0f160ff49ca89fd14325904afd481b8c5218bc3108633142a28743f682530b5e275c1b9933110352b3606493691d3a268403d89f49037242431986210c5e18a45048a1d2bf6275c078881b255125564aa824e92e71134228818703122566528951d157925569da93b12566257c2d78cb104a6009c00e8023002a11342288a9d151a2a6452f869b0fce13742f780f1255210c40ea883d11ee1fd654887f50dbf5474521458b92aa54744b2429b8fca17ea127c24f053513c69598584853732c44b0896f0d8e17bc00e8015089a256c26c84f112e656dc3f1858b12c61dbc2b4857712ca250c04d86df121611ac14d8f1f0f160b1c4a5476f92de256c4b084d9003a112c00a844d09f64704ad0846b013615b44b2458b92de256c4b084d90d8e17bc225844d08a2162c23589652a3a1b7c2b884fb23ba468429291de8dbf2554395843312b61f8c00e844b002a1134227845119ea250c04d86df1eee061c603891910fa210cae1876f0f120ddc2d289771972259c3ba89588b17112c22684512396466429291c689e3256c65889610c4218a4226858b09e209bc2b7857b28c225949828943129619fc23580811e3d13c64b1896f12c2256c26c896b09f613c42df85b10cc7251c4ca896689e3112c228919f23b614ac8ef91e10eaa13c22c5c96f196225844ad84d9089a113c228856b12ca11ac33189471d8e4fdc8df91b7237a25ac2c585c112ce552c4bb466399620074310844b0c52005422682610aea518427d809d0cfe5682127c24f269a198a508ca1115a21f9c56c4a118fc61f9456749ed85025442331c59d0cc522e637c89848cc732c44ca89ed0f160984a3092e30cc6112c22886330c421c742aa83fb004e0e1c21e920313ca1f349598acd07b6007431480151172284458384f9013656dc9048a78960f0ccca63839306bd284619e94c706b522e631080230c5e00542268451243a0c1c1ae824b0ace22e418a8371159e295456c8b07134122e65088a0113fa22e45064acd84c21f2c21e49ed932a32c42268451159a48449d892b30fb61f2c3f88be913ce27d44fc89ed13ba27c44fb85ef01e21b1cac187710862076c12d88eb11e621244108729030a159c4f54be98c0e13e454e8373151a138488d4acd95422a744ca8acd0c4218bc35d837317d21aac5034be9889e114488b9123226a44a2566c6210c5e1aec227845113ea27e44f689d719ca1aac88b91230b1644a2555c26125ed279656e8a77155e2b3457089a914b61b1c3f1843103b617bc078877504ae58d2331c995004e112c00a845124224acc547934d0fe22fa4331886d02fe2adc8d78a99154216cc54a4663a4221fc49a68995089e11443038662849f008c00a80e3049d250651f898714e61d3453b490989be13a45554823936a54744e146c18f9210f2237c44f08a2552a127c46f0d4a32c4310862f151a26f412786c115424ec49598a5f15321dcc21384df1b651a0e363935a849f26f412789e5004e00740118015276a4c1434d817900f63a5a237c24f137a2794237824f0c420054148834488df4cac50382810d05093e54e878b196211bc4a093b1049e2a84b3f87ed25723cec21e87d31211093e127859c82230de44e98027002a26a40bc818702be0f7c0888fc4849f4ed4b3f87ed07fa10f412789bd14be009c00e8023002a10c40ea8a8d14861a6c54f85ef01e20de44114cb98fda2c8c97c49418c66009c3108015140e2a844de83710fda032490e8387272a3d9c7a3839b02f23cf2237ccb108de281c54689bd06e203c427086c7128111be3ef878b19624ec452f8a8d137a290c21881d50ee617bc07884e10d8e094c65c8027003a008c00a93a908de1a6cb1a8a9e997359d454c4b25964a170c2e08ab2964b27042de89c89643270459289ba8e17059c3858b208b9b17344ca479b884e1e6a658c6d5089a113c08584d29953091411f821e97d318cc310872289e3113422884f0979f1f44b074b2592f600742258015128e026c03e8ae9163a3c5c2968ebe963b14a42928eb695d3112c2288ebd1e5e14cc78a4aa3889611342288a95151a2a44280846b2c9526560f29404920f1fcc9534573889a113c07780f10ae516462268451030e06242c848dd8216241a2cbd20324211646523951d156115ce5518907146514361fa873507aa08fc93d439183aa09543f2899511de23ac476891d110e1de4935820907220e7ca23443f8ee2165c3ee870511ba16421ebc25d28710dbe1f9843e821b0dbc0ba810d1d620282086c36f02ea0434620940111224bf21b7c36f2aa20194086850d048203fc1239357008600440509401090a189c2b98eb107ae0e1c99886270c361fcc3f684fb23fa1c741db436f86de02843d19212923f56ac63c47a387e6520a1b7cea92426378408690532682126413c857306de01940398469089a1e8cae99207255a13546808c9091c7400483a83b3232922ae45583af10f522ae4558fb907323e9a455c3970762)) (q (ReplayFast.packedGroup 6 0x32c42278451042232d408893b125c64d3490883db0f921f343f89531063a27e443689e4863b32c41b686f9063a21b44ee436d95b22b445398d6525521084203431d8df2261c5378a6114d61384b2041118422098431983b9004e0e1c08889d7269a51845128a210df2165c50041118c42005490e8cb51962008c317831d28560c1c27c86bd01ca044218eccb512be16bc54e8a990e062a82108ccb5003a0ee431482b3055e188400a82910c66009c1c3821125c648443f88607080240c40e2934d0e3a09c6445887a84230ee43198027070e084410c8621002a0acc148863324224d343f886070e3a2482108c2b30c420054148895f0b5e32c41048a07151a2a7454c836d0d8e4b52104d34d0b3a0d120d7c25700f655fa090c7e3024101d60178075049d048607884e10d8e0dcc95d4111863a2a649428a9c80eb257c2d78075022204840d792e283630f2c15741af8c66188400a81b1243a06bc108878b07e60fd44d4897d134a1c742158208842318cc3108a5b130a10ac75883fb0e3a295c4ed82098e0e0a0483b41b184c232c49d8843d0fe232d4108825b121208240d88a54842329441f9899c8413096c48492a911da23ec0d88a5b147e295c3b9842125cd06c61ed86330c4218bc314844d08a254741f989931352514c4d241af93fa0fcc4c04121996218cc0138621002a25ec4df89b50f160a444d589cd09c204849d88389032504864e689d30b5e188431789af0d7610ac14086ab0f7a423c30189c8822301d43f6934d12f626d4133836e80eb257c0d180750242082498281af03620fd408841b18c42005414881a3004e2aac0bc89ab00f60fa47598ecf075a3be20d7d34d13a1048603a895f04ae16bc2268451022254743c5934d138626ac1f6818900f606c441788ef0bfa4acc4e44111a69a26d203ac95f196218cc31080150222487409087410e3a084438380750f1627f4215910306e2295203ac3ed0e82188400a921d03464c1403a89fd13b6100403d82811d9d01d63ee83ed04ae16bc22684512a3a01d403d89ab13ae27ac21581af0e8a27a42eb89f080eb1c1c3108015243a11342278dff1e4a3c8476f827100ea10ac7884075888228245a084b3095e01d2108c3ed04ae068c658844d089e11445578a2514b603c4a8e878b15864c144fc818900f60a041b681b111b63b5441884af26c9048609082098f1626d452b818b84c25182090c1110346257c982812100f64c3c0c589aa824304844d589f7031711544ed41218c42005490e812106da1fba090c9af13fa115451041118c66009c9d88389196216bc4af81110a1a1e2c22684512a3a095c0c589b914ee29944ee8a73196a1c1c0c4872900f60fa40908a6a831718cc310802727620e2465885af12be0444286871d002a1e2c14881a3260a062c570930f08423c44779839d1da1062e3198621004e4ec41c48cb10b5e257c088850d0e3a00543c5829103464c1422684512a3a08244e9818b04c20864108928702fd08261f685af08421dcc3ee870725ce24c448e8209288e270a104d0771f0e086443d4111936a296c51f8261196a4844210843714a21fc448483db2b4e295a017c24f12be16bc6588633004e0054226845103e6094c40d8955276200bc0d18111071205e40c58825148a28fc2f780f10842057c21881d50ee6082441c883f104224cc0c2818925ce292452b87330acd209631980270712068c1298cb10c421134228951d0f161434982871d104a01ec98789e713ba27ac1f685ef01e210c40ea815f166d20963108015052207cc0d1802702f218cc1c481dc8317068c3198621002a296c3c5850d260a27e4148871d2ced044601789552762257c65880270c660ee41c581a303e6062c5578a770bde04420c5c18b14bd1efe0c38433108a507a0c5c2530b5e3aea017c9552762257c658802f01e22abc530898f1d621efc37c8aac805f25549d8895f0b5e062c3df89850f164c144c381d51352109c3b9825303e618cc0138621002a0e240bc82910a1a269438e87dd0e0e07740178117118641323dfc633004e0e24521819384ce0fcc0c98cdf07a9102e1f981932495062e658840b2762113c228818b03a6075c0ea8a67130e16b43e49330881717a42f685ef1552263c2b88aa483170ee49d8825319620074314840b11ee24944128eb1108206140c5888f0f7e2b341578a5c8f7f3ac4959842709422b443df8aac90832494219823b11062234420888f94ee29cc1f0892690834d1457083e12c79209621982531352261c21394150c6618843178629089a11440c2818b1326159c39984a11349102e21983b92762094c6588633003a18843178629089a1144420888f104a06140c58a1d055e297458389871326102c2b382ed0faa0d6a583c01d077218a41578eb1160e299437c8ac0960f188400a8291003a18a404e86810ada40c44f48a1313b9297600e86210c5200544fc89a91d620a4404e8681206128764478acd14ba28749a28986943b113422893a9272a287455e4acd889a11444d48ac3143a4e5252eca5d131e261c26f967494bb1134228939512121f2c2b3967514c928763e5856692ab25545034a19933211244c34a15889e114452e8449150125564af80c903e6008c00a80e10c4218bc35d8a9d06e23dcc3558aa0903707cc127895f00460054959895501c2) (q (ReplayFast.packedGroup 6 0x1c1c23c892311e612d426a858b0b92022c54e45c9889611344ad859dab6e4d1a2c5c4d5089a113c2d58d08896b1f842fd81150b5e084448484a488f324c4b1b422b886a2b4455e88b90fba1c1c2f68479045624643a144798cc62b3a115c44f08a2210ca4787710dd906a641484350c661884317862908f206a44d289270fba58dc48c822b133a15a44c985ed096a210ca47888c896b1b244d0422b924e58dc49188f312321f7421a844d089e17a450b897b11b626643b885b3108617ec36286cb09aa1ef20d4c92108f220a431986210e3a112c22884b5153e1f74383822b04b2172446d81a90aaa05743f785b30f6e4d420d4c2590e0e1f741a3844d08a216bc2a593510b3a23bc48e8d0528ce06a42c588392a3a4adc52a41a984c2008c31780dd266e06a22e4c7dd004e112c00a845102f2206c2aa96370b5e3ae2115c829096a2a7c3ee8479068e18cc310871d004e112c00a8451045605e440d89c90aaa58dc2b485c91232223c412422b90522a7c38387dd08f210d431986210e3a236c41186c9108a1d341158257126622e4562945b2c6d24ce46d844f08a21fcc95395b723ae259a411c01d002a2b3c3f992a72b6e2a1c04d896f00fa3ce23a6c829153e1c1c3ee84790c66188438e844b08a21b2442285550e9a05741b494e116be4b8c65a882307e22942422c5d715311d3622584510aaa05743a688b912e63e523a6d3f709aa2b9225ac44b0c66188438e8451002a009c0f981790aaa11e4216853902be20a41a384b5265221143838ff1002a009c0f9817902be1884148825108020ee43a64845803a18842258629002a1134568860315121a0404f95a08e9b1f743838fd729c22cc441144b5885a14e40af8251096a0fc442287dd0e0e1d34a708a510ad22922422d2b315a112d67f892690e0e2b4223cc44f08a20f6c23c89a524d24b8c56889d10fc2096421685c102be4d44476877929e6211425a447987b61c1c1f69269133a4b8c4bd842d08f21dcc446c771111920a64a08829005e260c1f68a3a905324cc4a0802f13061c1c3ee844d089e28ac4148a370ad228d40c494471246236441990bf284628c403a8950905300bc51589830bf216142ab88292c82138c51c49418c66188438e844b089a11442b68577126224cc3ee8707005e28d451b8a2b2b6e511c50b9347124626c426a88f302e633a42fd4933805e28ea498c3db2905249e31986210c5e18a422684510e521cac4c9951d130924865038621002a487449086330e3a249c3838a9e924f008c317802f060a437483b830d22052486011862f005e0c14216842b084226bc5008d7d0f924842484c44b08a207242aa48f586e64f2a46dc5d1132922e622684510e521cac4ac488f8bda17ac55d4407886a101a330c0f101de1982446c44f08a22862422c427264d21062268451148a5474552458b889a11442c54839957e4adc414c44d08a228a4a8e8a34904b27444d889c5139a206c21a8771221d208e226845113d654744ed481b889a1144394872b10451fbe226845129c22d7c55d951d14991f6e23c940904b225ea3e1c77d0f5d1ef6265898e8e8b113422784d509ba16ac53d47338202134a381c435005e28da376cac5089229aa331c6c70d9219865548cb1146d08c607880ef046118661b584e08c0f26f42ed8aa089c300bc51a44c9804e007401180150d3512d653984491595092612487d889671cd41e94495805e28ca238c1e3082511563229372888311242f14407805e28aa1e5c7f108710dbe322838e863b1b243638231945e32c4546420984122b1202ec66100b908462d785c10b66198a105c8f52b2508262278451046106a6184834080eb13cc2d5402f805e01d41088cb1004e0054226845104d608249d881a902f24acc21e84370fe20f6c10589bf13a225ec4e989cd13921374127870704b2547475089c2841709ac21e87cd26da0bb431986210fe21c743ed92b327620c741058ad515a259ec4ce431d885a107c53b420ba762082c53b8a7327a6261a105c2550c66188438e826b01fe32c4225845103aa082c5578ae113522b7426e831d02be33a47a9436d896a3d6a18ecab70c66188438e93b1089a114418e8a7714c6261c3ee816707da0944a7089412a3a299218ec633004e4ec41c4831d06da22e44d4436d83aa09440af8fe506f2291c52d87730fba1c2a18ec1d5086218cc01393b1071232c41a38621002a113422784512a3a1e2c1488f97063a0fb4128815f202e38c41b68aaf158612d459b436d82be09441f681d50ee61f7438594e115610c762258619089a3e5c18586330c4218bc2208629089e11444d4898f0f86264c2e181670992424c238920f204a405c37686451051093e4dc89d30df226d20d4c633004e08249d8838901fe0074314819310da0abc0d4835e8413093c18e809704110c76135824f28c21e2c00a802702f218cc310871d070e4874adb8afe849f06a407f835f04d6007431482af049e0fcc21b424f81fe06a41af80152abe0822108d3d1005d082624a92648223172c2374075805e188400a80750f160a4408880dd0411044603a878b04be03fc00e80230c5e18a4a35946926da0c1c2cb9527086d01d63198027004618bc314838700ea165c183946926d901d607f92a71bbe4b8c3e6930306bd00be127802f00ea26f41dc895f0b5e) (ReplayFast.packedGroup 6 0x180c8e2829b0b1e0c72000c5b1153e12d42208a9900022a8214dc193089e114452f84491529000654f80010b6216f414d88ef123a1f942208115153e1134228960f0e4e1d0a220c5b10c66188408a871b153e112c2268a7908822a84382859c888316c43198621022a1c6c0c98a9f089e114452f8aa108921c1454a95b70b6e180c8f8443f887e4812218c4350929000608a8a8f0002110426a84310002178c3198621022a1c6c25884af091612dc08a844d089e11442be807714f512de3198621022a1c6c0c98a9f08a217ec25b8a8b142a246c53f44b7953e1c1454544b1889a114425885310a564712258c44d08a21632000c4310bc613543198621022a1c6c226844f08a2000425b84b104c617c43e684cb151a12bc2c6d1c90a4a4732258ca9900022a8425b89950862178c26a86330c42045438d8a9f0896113422784510b7a47348d791eb095e057425885ab00ee2b24274895e896312c42808aa6800310fc00044b1889a2abc5548841080e263c53d848b0922404c0e38f20800310c42f1800109aa18cc31081150e362a7c226844f08a22a842ee8a950fba1c143b8858d0a022a44a8e80770ae2290c54684c908661cac1f384b12bcd163622684510b1a4722218c193089e11442188a9f096a13543198621022a1c6c225844d089e11448cd91ab152a14045468077152111060c98115089e11442208a5e8bf7113422784510aae01dc2b88841155e26fc36d898e8bc718cc31081150e362a7c225844f0bc612d48ce45e38c66188408a871b089e12dc22691bb0b1b122c53c44078e56101a25bca9f096b1c14550443f8326113c22884318892297a1a7c34f070d102e34287ae869f54742be424f8fa21eba0d5c1150af9064e54f86050ee60454218844d08a2064c0d585cd151e2a542f585fb2a3a2a441a788ad0b1a2a720d5c1ab1379064e3028773035612d42018a9f022a18cc013840b1392270459287050712108412781930fb5102e54c840b132a181408a8a9f089a11445478a9511a62a44a8e85e28817181425a8a9f022a11342278451151e2a642ee95310fa2102ca8e84b7087d102e2278451022a12d42ee9531004e17ec20581150b0117ee54f86050bc71be4521443f804e00740118015089a1144a8e85671486065434d840787ce280a0d5c1f30c66188408a84b50e362a7c013844b002a114420381ab0bc618143b98427152a2a3c2fd9643087e05ec2b88a908c0b12d455044079542170c54741ab880e06ac22784510f9218142d241ab880e2c8c0d594048bfb025c3404407896a04542268451080d17ee54f811515322a845478255287912d625a8451242a26f425a846f0b5e044454f85b115321f9412a931511da1de450945c98bd21134228883d0fe916c608a8a8e8ab729e44af8a8f03e6009c00e8023002a026c34d817b02c24d0a18ec4d5004e00740118015089a114454e8a790fc60c742c688d9117a156c548951d0ae2290c34d872b2aae3dda251c7e30945164e2798a8c896b4acc25a458d8fc61134228831d10921ca439586df1521138636386c912c232c44a844b5942210c454f8115089a11449e88a8f15322a7418e8a9512be234c2f485b10eea4aa425a8a90896f1cac52144b5aa3a23acab28a42880f2f3c22784510b5a54cc2d24209a04214ac80241a9889a113c2289015203212bc8074115953e101c0d4811507e617ea08ac2090c0e17f4203856d14fe164c0d48a490b1a12dc08a84b5012e27ac06884e0896b06a410486070bfa101c2b68a4914fe56dc25b844b089a12d4ad04115954a29fc2c9896504b6045407888f10d86049430c8abe896f12dc2c9c4e3157d16360398209080e15b45248a7f0c0e17f40d4844b089a56dcad084b5096f32c451a80d113d61fb49ca44b58c0e13d2203c44d08a2198ca8e86070bfa06a425a844f2b6e163403b84070b92009c00e8023002a12dcb18869a896f1f942f484b508961134227845111de23ac41784b72b4201cc3768999130a249c4d0898f08661b1c8ee91d30b26210a376cd93148512de477891d0fca26247bb8a40880f1f942f4801d08960054226809b23fa1bb43b795a111d6096c4c48a871502101c5208a7b116e061c39586c701e2208425b88428ddb58c408a89428d970964913458d8c0e1632331c5850c0f08242b48a908bfb08240d4844d08a222e455e951d0ada29444ce83e714222b3c33185fd139249042b6899d04a21134228951d14a2061c5b145fd94a212d456285eb0e0622e43198027070e50ac535877506f2212c44291ce8b1b163427e45fb84ce4bda104c209276a06a22e4c5c90e8a2a1a2e4c4d7151916369e881a88723107c2da83908b1711342278732896b173c23744798fda3312104c4c903524d3400a802702f206a43f693d1045608240af894708f2057c25a93d909d2273225ac02f02be26c4077843503120fb42f6844b08a212d42aa846f0e022714a33892311e608ec2c685fc896b057c3c3860684134f441158015004e05e40c483ed0bda112c22881ad105e20cc4778923256608242fe94670b5e1c042aa4209a7a208ac25a870312d619847ad81d303ae082225ac7ed08f34ac44e4422b84a2095c4a341a9954206a42b6822b08f22b0439687a314ad11e62b687290e561e8c524422b905206a42b68577045618cc310871d153e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29e404e8001003a00540d180f9077e0d3c1b640f9802a068c013809d14f203e40c2817f055e113422784d909ce044608885ab1519044608a8001003a112c00a844d08a2026c4b181112b41061615780010aea06140c9c4e7032625aa0c2c0010ad615d455e81a3055e045400e8015089a113c1df836d013e026c2d58aa908d620d41fc915e81f3068c53c809d055e0454000801d002a1f9c27182590c0223bc41783bf06da03e40d994492c46027c04d856b02ba057c0c28189000218cc0138a49141a270c39a825f01ba47dc99b8388877f0454000844b089a01ccad0876b077e12348ab443182ca082608a80010896114480c8feb0ec60822205c25b063b13a49dc41118ebe1dac374409d813a0444000857b063908aea36809e822302745038015000215d4013857b02fe180c2b781110b9a0a6c785822a85370054013817f022a0004225845114fe262453e8a8102ca14047f6900720461d8c298902484570054013817f03522a3c0d6c44b02ca06b4115807d12ca14044b3422b963a3afa0d6c44b089a1144574900f091a401a0d4c0010c661884317844b0c5211444c889931332140414d876b0ec64412088c015000215d4013857b02fe180c2b786330c4218bc3148451096e06a40b081ad1322264c0b395991332044439193ab135106b6000856f09aa0454115815f081610c4558859112c617b40d6807d032a20c475f93fd1eb5102e0af80010ade12c408884db1576102c4b244db88a2566454a44b18c66188422584510e463c6c9d584b082c300042bd857503520054013817f0ade04542288a7f131229f40c4822b02be56640d68a81142a20b40888161083e1de49b88a8a896f180c53c80010aea2a3c03a8015000215d4013857b02fe15bc08a86330c42112c2288aa302221c8c374876b2209027604e8a98824b25cc54284d5055e04544b584fb0cc201f412b9423196220c451b86c306d6049224ac0811d8110fe18e8000869f0d3c04f43f987f2294204ec09d055e10fc4ad802f0dd628aa07cc2af0fce04549d193c502ca164204ec43f09f632c407c9329002a007404e8621052218a4157867f00021fc43f381151d624844818897d1356252c0af947c81f300041fe80f8887f1d6c00042af892a068c54382af087e0454000801d002a29540c384b7013625bc03e836d09aa136c567935d15ba0ff4b3f44db892a068c00e8015096e026c543896f00fa0db40008027089615d4301817f156a2ba458e81651d7d12de157946d000112c603e8976892b0abc000946104ce2682220c015004e05fc08a8001089611444ce8ab3127605943b18fc6855f10fc4fa8441003a18a4157896f00021fc4000801d0c4200547588cc5013e1252220c015003a043c04e89f5087e18a4157844109620002220c441002a0074087809d0c520454310867f1e050db608a800108961134ad0876b1df60db477e44418356110225ac02f12a112c63108015092b1dac148903088832a1c4d0808113e910fe00083f501f110ce219895b00f62782219c08100fa252a1dfc115089611348aa849122bd0db62458efe863b007400a831d069f51b404d431d803a005404f429b822a112c226845122c245642468f00847315ec27e421189c208443558fa2846316fc50941ab9d6200020c9c44d089e135426c84e30b562aa20bdc7d30f5d05860ed81d5150226ec46d85cd0afd01d6226844f00e904561ed80f98796000203bc7e126a1000603b8001137901de0c98a5f004e045407c81a3002a07cc0bd81ab04b22a7c3f2807708961134227845108922a3c2ef81610b7e408c80485810a565474ac38a42835701dc54c419581da15ca07cc07703262a7c08a8027003a008c00a844d089e11440008a5f0d3626f422485df01f254740ca8a430ace1cac3e581aa800300040c98a5f285601dc08a8633004e1134228834e835700040c98a5f0efa01dc54c8115151e2a7c3d78701263103e60d58077804e00740118015063a15c434d8077089a114418e951d0002064c54f81150c42297c547829b14861df41b685eb08661cac0c383e7137a09440b081d7035a3d6c415887d077e0ddc20b82450ace1f542c58a8d01f200bc5174077889a114418e951d00022a7c08a80770bb22a3c14d8a4312be08ac4de85eb0866061c1f3823102c208e203bca79063a15c400e8015013601dc0008193022a009c310844b14be2a3c4af836d00fa05ec0d48b1d02c23afa205c5b900fa3afa0d4c027002a05ec5904077863a15c422684512a3a00040c98a9f022a009c00e86210046005452f8a8f0536290c34d8433030e0f9c03b836d137a06a42dc85930ab50db63be87eb0bb2102ca1541a9853617ac00e8015004e008c34d8115151e11342278451137a05ec0eb825102c240541b6900e80ef0c742b88001089a113c228937700ee06a4546431d800218842258629089a114418e9377152210fc2208a8d035229e42359197237a136c248895f238e17f478e41a9937a04545478027003a008c00a869b02f605840d44441863a10fc226844f0b562a744af8a7908a2139cadb91dc863b2a7c08a844b08a2135418e8593087e2a3c5468a9112be32c45178a9d2b6e0dac3f191ed235214c430191e8863b0c7421fc115087e2a3a18eca79063a11ac548431d800204444478a9f089a113c22891b91ce6) (ReplayFast.packedGroup 6 0x105420987d123a9077631186310036084435d826b04fa09ec0ed946d087a1f2420a81ab03ba188c318801b04221aec56d8123144507760ee81231535077650f86f913fd048e20d827704f6048a0d5c41b04ee09ec52989fb02470d9418a401b883609f4311863104f6006c0ed81230356294c0ee8471147a082435d89fb0d56109417790da841309ec13b820883bb048c0d5801b03b6294c3ef8953083609dc13d89b304a60774a0692b3067a031c52786a5063907764d982770c460084318827b00261aec07089fb085e0c6a0d5c1ab0c6a09f413b8623071a0f2c38e41ab80360fec1fe86230c6a1c7413e802504ee09ec00981ab115605e42388209085506ae00d812307f60ff431186350e3a077420d822b06d609f413d81ab08e21c5c13e940314e106ae13e802504ee004c0bc81ab0e0e222c4e789a302be3eaa115c27d004a09ec009844b12e212843838957035611c40bc41dd92da106c077827d04f6267c56b82570df229b4017847108262b1c4e581d30bd616ec21687be8247006c0ed897514b207741fd812315b507763e2863504fa09dc311871d0719076e13e827907e208aa091c9a70f8a2b7c1f392b315a613a4b20401b88364acc15b89e3003625d456d84e90fce49dc045401b93c6006c95982b704ee09e4091896d03b62b1c0178a6d089e09f4758899f00f60fa42108ef308820de452941db84b6106c07785e904fa188c13c862b086619f4758899f00f60fa40ed8ee109660a5c52941db933e18ac311867d083610d413e802504ee004c93c83f503ba294c0ae8179030e509c11a81db14d910c6370941c82474acc15b843113c6048c4ae444f8bce40c21a1c1d50e15048e20d83690d921f84077825b09d249dc95493b728e616bc1a180c72542048a1a1c41b01de0da4364827704f60d0c35286e310d6244440e81af089e11444d9843b12f1114613093ce889f292c21d89968037006c00980991d62179c31186350e3a09f413b838d038a2bfa218d2b3056e106c13b86230c6209e413d89490d760c544ea8a23129a286c3f080ef04b61b24274927725524edca3985af135a283c13092e30be60794218821f27ca40c2226c3f5096510ee13e82791bb5099e20d863504fa09dc311863104f218ac51195fb04ce3ac421d8a1f0e3a0fcc38389fb052e42b485a8395206503264db80c912ad112e13e827b084210b44ab847112890ade56982b704fa09ec210842d14d211c44e342b792d2006c13c8013089a0adc77180991d62179c85842b792d211344f7841b04fa006c13b827900260a5c15b8a4f08963b42226c9ef0c4618ac039807b0866266c758867c856f27bc20d827d003609e40098297056e0ae452784410897376c04c44418c4618ac2198ef907ea19f221fc01b04ee09e40099331208a428404c82b91dd1107620e89ff085226da20ec41d083e26b2215c43f084210ac4ff443f9446107453a443384ee09e481844318bce1b941ff891112fe20740d7441b945a09e413d86fb06b20fe63e693da87a71f34a1043d184ee188c13c862b0cfe0efe3b582e086e3344483a42f584ee09ec17a834f06db3d2c1889038869f0c341908f5e85eb09dc13d9434855f1dec3d7429ba0960ecc7ea423584fa09ec238422d84ee09ec1089301067508ae1e983d10f960bd2108c27704f64f44104c5c7067907fe1cf9050835b104c11e86c1082906ae13e827710f641da017c1ef005d06a61ff871e832b098c2eb821c83270ffc1fe80a0830b157475441618d4255c2092cd8b184a16ec6c340f9807a03e208ad11f1f9a0ecc823411189d22ca207cd2bf08b502762828f6e80eb3e048c281ff1ff100be13e827b0f0a106a013d3012819008e2d685a70ef6179200ec19f0e7a59a200ad17b091a3c32000c1ab099203e4157802f003a09647d788f70fce0004119822d046a1722000c2af01f209647d7809d022a000491393a302be0054a3683fd00ea008c1088947155625da011c0f9013a0abc03e93bf1455005612c811501f2489c0ae93a3086600043f88621002a0274185921d0c66009c4488cc5070e1dac3b18afe803b008c017809d055e28dc1b284410046188400a809d06164874000801d089618a42268a85030a0494a36809f13e219fc4f64075855e0d941b884b4804700042b780f9013a0abc08a8027003a00542ba817f00ea026c0c9860302c2008c0d481ad12c616441b8807d2846065412b93c88047188400a809d061648743198027004618bc2278451089216944ca846f07120c1cb1580e1022105860008575003a005403a809b0326180c2b781610b9a0a6a0c9c015004e05fc07c8193131210c453e4193877e0db203ac015000203e400e807514f20efc115836c80eb01d400a8027000215d40bf856f0c0629e40c98aa3151d064e310809d061618bc35e8015243a18cc0138023089e1144224899508de0e2418380e902231c8c455831a81f329e426a82af0002009c00a844d089e136427381930af615d40bf8110813b0004013801d0046005453c80f9013a064c2bd869a83270abc2718192813b29e404e81150002009c225844d08a20efc1b6834f2b960fe4104843f039e456c3af8f32869f027453c83bf06da000400e80150af20d3a1fcc09d14f20efc1b680f9022a0004013844b089a2644ae581cf22b61d7c9af948a81f3)) (q (ReplayFast.packedGroup 6 0x3d223ecc14d00511dc682f830d06460c8486a915128663de21b2c77106c91efe1d383ab20991ef6af480e08f6b563c8fa911c8f4707a42d4479dacaa05d23ccc15103411dde1d383ab21211dc61d988c28c230c843b886110eed1e1631f864320591dc608d80370ffe1dc23bbc11b015653d43b8477582a209323b8c0372a6907e634681f882c70ecc7e6402f82c600ba3b7c3b31ff11d66340838683d707ac0f380288eaf124416185168d2f1a5ca1d40ebaa5a19440754137889a04da081c25f01fe040c09a474f84824e6a138c26501fe09320ffc27103fe3eaa3a6c4ed2c89135e26b874d162a32042768dcc8e9b138c26c8b1909da326226bcc8319562c6c26b84ed19351d16035806704991346123928b0c1a1b34268472da0ea0e6c89d83c30e591cbe206824c8e5b057416981cf0e5a238c3b184008e5b0b4c981861b26d51c9600f817e8e470604363c20f04990a0614090488a4f1b1c29390250a62401a293c5250a4e4032363d503205103c607886c711e91c6e13093368e2f338c387d6531ae91c0e36e8cf88df712a4253869f0b511bde098844a8de3093425986e28ddf04b4093862104991bb6323842f2c5519c63ea86710dd3006c2424243a2561c6a036c24300d91406121850089d7090c27541d984860762372c2431b010dee121837a8dc7090c8c946e18486349236fc2431b290f5e12183d68927090c24946db848648ca0e6c24303991b2e12186f083db090c0f646c18486567a35fc2432b451af61218be28d47090c6ec469b84863f6a0c0c24303011a5e12195a88d03090c37b467d848650e2225c2430895054e1218152887f090c21f46638486491a330c243125110c612184308c6f090c3ab442b848610aa319c2432469070612181c08c63090c916462f84861f62126c243049918a61ed9275297e3bc2081c24301b2034c21180dd04ba03fc12683d709660a8408146218486083c8c94619848601b4242400580120014065460780c60b5c9bd46058c4e187c33f460186664b122fec6270e4117ee3b587308be70cbca6f45f1801a4fea2f3c8a1118e3ab22f1c07b00050c6618c850a8bbb19ac33f45d7a50a3eba2e6cc970b66323a2e4c1890d9516f62dc8c370b6630ba2dcc5b50b8236ea2d8c62d0c3e1af22d6ccaf0e0e32b22cec00d2a0916660e790f68adf19342b74593a4ce11222c8c7c92b79163e479808a8b1b3f5c7e2839d1f4901b603695ac843b12cc10e458b818a1a8c1824573821652220ffc1ff20ed136e084802886871dcc1a144c781a6036421140258ba2079401241d98d2e1944334921f001a003c24284870956131426d81d90fb219ec3f484c68a2f0c8ca6f40318642045c01885172bdd15be16d92948ab7083c0a581788a7302dc58640778ee216cc42188eb00ed14163ea87cd0ed901f612b807d103e5922280c66b04f219243ac874f0dde1a841c644eb8cda5712000c0010e1d13860008c0e846f000411b41d98002076226dc00109d507a600081e8899300042cc44b780024c9225ac001121912ce00093d68963000439744a1800246c2238c00117d911be000923a88d70004944445b8002237a227c001271d0bee00082fa83c300040f0444d800251ea151c001054505b6000816c88970004937444180024b7a21fc00127cd10ee000939288670004970443180021ed2217c00111c110ae000929a884b00043bb41978002065a211c001242d107600086be881700043924029800200a21c6c0010c6d0dee00095c106f6494a1b7c78f0d5d0d963cc904084570954115423184aa08c21b1c7e32be90d8601f9514863b00fc1b7431b8fe232fa17ac64521350ade1f988be852f1534a56426780020d1c20d932e84a7062445d423584aa3d4a116c41f119908ae3f09148843f0fb44a7421184aa1e72106c3df21c5081e12c82068413578427641dd86162dda0edc42d0a7106ae128820c82470c3ca7e40c984a224f2017d0cb208d006e080885e8027006c9a68012804f1f9c20540218c4618ac33f4013845a09f413d801b263a004c01089ff004e00bc1bc89fb0fda4f440ed843f13a9009e13e827b00364c7420e402184fa09ec00d931d083a50b417a401380260084187830d0245008600d802127a22532010c41b06d6286a009c01b00264f440138a04802706ac185827d04f6006c98e841b0042004c0ee80e112ae03241b18f5c835709ec13b81ab084640e41858209285a0d3a104c27b0356108c86441dda7a2006a0d5c30b04fa09ec00d931d083a106c4e5836504f64322091c41b04ee09e413d904520720d24817402f883609f413c827b21a643b41a490a6804b09740b9821e8037106c13e802504f209ec009801b04220774017812313aa288c14b81ab08e210544d687c904ce068c216815f02f23eea0d5c01b0422048c20d802f03ba275414b827d04f227fc2158379214d00be20d822b0d92077400d821104fa09ec0d5802f08e2082452589b313b229644fd85bb085e0da43ef86ab086106ae31186310036084435d81ab083608ac36481dd0036084421a827d04f2231421d812313aa288c4bf89ff14161f7c3b985ed046a287c3948847123a0fbcafa423584fa09e422641238456188c318801b04221aec091422b83ba188c318801b04221aec20d827704f627cc50d83610629082613e827904f6) (ReplayFast.packedGroup 6 0x5600a91808a0310dc21c824127750efe1aa837f9f060ca48c84313a1b20c4c8c8437b96122d645bd822b17050c3e187832721d10dc678783291d390db618783251ec50d5619383251f410d3e7aa8329216508be369822e861b1f2420b42998ca655720d8c6730361097621c81dd8fe259aa0a8c329022e3c3a04cc099064e0c947bd40999ef20ca48a840238046177a031c099180a018a04cc30d00c60d3c07f809906be04c446740e7832e093204cc30d00c604c40a884a5087a0b543f8817480c70c34073836d01720c2c04c804100c60392070c019096d018e1a7806301320c3407f812d119e0d7a031c30d01320104073836d01720d3c009830b06a60d5403180e106f6494a070c099061a0104aba84a481330264070837104ba0d3a04cc0e7013241bc193908e81c3039c186809906e205440708299064e3b44837849106fd0386335830b069e0c34073836d0172077414f82d5086e10e4971823d0f921fc4070867b0022187430f8b392b150546073809902a10a663358edd211e1244247907d253a421402692210cf615ac7544151a1320c9c83940e7861a0d3c18580e70646207a073c30d02a20d3c1858299033657049e8819b09fa13dc07280e704c617649a0810b009232a433e88ca82a30efc186834f06160a64ae081512bf911c63e887c90ed90546ae08041096e0c2c096936d11961b840f3815125f2066a225d08d20f6124476d43bf861a0c2c0cd8bbd06e349fc1a74217842e084c126436d813220d41b8432381fe31a441643218eee3ec2117c7d50f9a03cc1178693114e00043b6431fa56613d2186c0992be20db404c877084bb5004a804099869e0c2c18f830d06460c843768f8521b602e437b809901fe112c1af95cd01e608bc60183bf01471f4c0098041025a023c2378471082d026637b8323063e0c3437690db06423e141a7830b04ba0264418940110463c3c24684912306462433484852c9e2eb4006881909f6028c305867c813302e4009835306aa026478788310cd602e424691832c9e1984280425d8dee0c8c18f830d0dda436c1908f85069e0c2c39694012bfe462412e90b3056a19144118f0f00b2047c403472d86a60d5405c8845108e140680088e3074e1404324873122a109763f7917c8133010416b806324a6097404c46f786460c7c37691908897210c191831f061a1bb486d834f06423e141858353089604c439680490ded1cb680088e3074e0e6c8a8913b07861bd41c28387081a1dd237bc6f70a721d12225d27f06a6018c096844b20021cb41d3915086f74f8c12ec25d06f5210e191831f0dda0c2c1908f85061a436c1a7835301ce47ec42188478172198410a806b0895211607093ed0022210e80088e3074e0e6c8a8957d227521060d0824c907b454c1d98fe68ddb20a4376482dabc60d7a1c0c38107191dbe3b7918a8f7b0b0c78647bba2fe3c242469178885712c421546ed8616207c37647678f761fb41fe822f1add1bb618f8321069e1bb4a0095012bfe3e02376c76706420c7c1a7830b06aa3e0c32386ed0cd618ca3ddc4372cfe09044c64767869e0c2c3b3834f268213dca808aee8ecf31a4af1936c86ff4d2c834434f905a0dfc18587bb0ece0d3c185837f105a1eec32387bc8f7720b41a7837f061657c441e830f064e1eec81f483d869e57c4416837f061641d418987bb20710db6323830b2a8e0db23f7c04d2c111ef63de836d177a1fba416c34f105a20f41939098907b0d3c839483985621a6c0f1943a906b0c3c193903e86db0db418783251e8920b61a7882d286641cc187903c905b0d3c3b8d073064a3d3a1a7c37f06160c7c186832306421dc41a7882c90634d2c8be434f869e1dc41bf830b0ecf191c13593d1087a539c3b3867a869f1dc41908323061a0c7c1bf830b069e20b686d8f850f771eecab886250c3a1a8431b867a905700443ac434f8ee20dfc185881f0c8e0c7c1a787bd86161a641819431003e2c3c3de955c8ee30c8c18f91910ee220a61858d7a8ee330143b848258616207a3b8c323061a0c7c412882927a21dc4a19919090534acc4128323063e0dfc1858b0f07fa0fc4436822f1052162ca1980b9231247f49ee84cb0212530498b4829861a0c7c86c482586420c7c7c147bd87fa0fc411787bc903f4d8407347bd8fda1d6465c47718616066c86d46db8db6360a1bfc4a50f7a1dc41858b0f103e0bac170866b06fe20a441295f090530c2c1bf866b06460c847c28825aae21874410c4390fe219ea1bfc66b002650c434c8647002e0304181838d06fe1e0420b481f86161ef4411830b10421ef440f95f090430c2c3de882110470104b04482186161dc43de832306423e1440fd431017a03043ffd5e90feb06ec0e5824c8fb70eac83b47bd894a1fd43b89039062641d43ed87bd103e0baa3dec7f50ee240e418887bd1e951fd62528771061a0c8c86d87f50fb61ffc40fc2e10cd610e440dc7f129fd1ffe3b8834f0f7b0c2c020948325c61ef23fac7710fb60bac1718063094a0d3c020830b0fe91dc625287708feb026c0e581bb0d7a03923b8c325061e0c7c3b88f4506164b8c07347ef8616066a3b8c7710d3250cc192831f061659fc35d86471e9d1dc6252830b065602e4193831f0ee24b8c9f683a31f6d1f6e2528b0e8ee31dc418f830f064e0c9481b90652866))) (q (q (ReplayFast.packedGroup 6 0x543c29094ca926b1f2c9ac4157889a289a068c02b01a2055a499cd6b1ae521ee5948c4d06e633e2354c6470cfe1894b1040d18d5221ec068836919a9249e0158cbb2baa312a46ac92711a924c61b58c5e86f72c241bd842716b124a6494836906e62d1a494cb8306ce3502115cbf9196632ac1158c76924f249c1b483731689249e69f8367170124867b580351f95246e1b383731a651cf605985850e7a58ca0dac61b036902c688990a50162446a400c62d100102c686680b122291d4e3a983ad072a3f8a3a9d13907363ffa36fcfd320920e6c87842378ea61b7c11b491199fa33dc5ff967519b5242e1fa92bc868710841a144c980261322070c35301c1040e04b8102863318fc18c44d989b2242a151c013054510ce009843286eb00ac1ba4529809e14a2146c3330519206e3f1881a8f871fb43e1490d8fca4c521b0c02b06c11c2e3f1945c84eb10b438540ad84ea02b2320c7e326a90f461e886409213138c6ea48f786e6580a47acfc720860ecc87c40578056015a471c3ad075e3fc21c0c1e707010c86190948a86db0db464844a78dea129a470cc950e0e325a43bcd791aee308c5e68d710bcf09442f347bd8f7a41ca1eac3d510ee065a456c8ad1ae514a6abb955a86ab14a41aa91aa91bf3bfc161906090d7097caeb813d2bf250fc43548db8b0a161c424944b0cb5234e2c294772a3923369a580f705d5208e4118bdc8703004c1c0841886db0db464b482b90560a42465c01308992326a1f9035013e16143318b431a0e07c2461cc6721ed22fe6bb8d591af21be46a248bd9b82352c37c8d5c91770e0ca46838488df11bc18448b99a7a348469d86f91a5122de657842d17ed0e0617f8381082d22bea6082e480c707a401485e100c522b66bc8d592cea308a453cc351b8e59d46b0430981820c221a7d1af069e469c29348a3a79a3c2a447d2f118824e1a317c13302560932193c3270c5d0d960ae83648457109c115488d974e33bc66586fd19d51d1646482650e8a09c415644a78de6056a187d511061e0eb400a40c38186129a445c7450559221606980d900511aa668a8bb119a6345c3548cc081a303445da94131a3921ee66387e1198232dc5d08cbb0102588a435d035087d21763f287090f6e4c52425c77b0c5d21262c2873d26b1211e0e884c72931210eada8842908b23149b7951c90874dbca3a848083d7027c0f587f48ff3065c014824d02aa0f622e9c1e90ba51ce65f88b97190e076c6404691914614ca314cbf30b7e322a2dac5b51ae50296314945e808f011c05246778e7219da0c0c049030106861e281a0895f00742c240b18d2202c425787f92acd0c560158314906b1a8431748318caa487a181c24d082218ba141c30305060c02416c12f065700ac19590451ed20cbc88041258b7a0492411cbdf17921be45e04819889a57aa3bbc12d10310c861908777075240823b6d3092ca21db239fc73f07da2f5239fc73f177d1aee32386ba8bb317646b9474b8fc61d2a40dc7e50fba379a40cc1270c62102a3f7c26b1bdd1eee93282d711ad1e0630e86328ee302ec269476d8cd61a6a3b3c5010a73012429c42cf824e04b402081e101a60b3a35dc6df0d7512d606984b48e7f0f845dc473197d6057c61d472d883a093237fd08d1692420a37bc6bd01d1179e0af89348bb335145e686fd1aed14ee2b285008a6701b424345058e8a0aa2070c24101c11406098812904990386acd86250d35005e00b80e088932e640af8bf288133e2c7c88ea4877f01b4241437f8bca178429d844886e33bb4468436d97e624dc63943558a66149a1a7c5270a6e46ba194c6950f020e32070c00d01c10c966c583251b1d0c9e204873907190c965e886fd1a8d0c8e31683068627000428243118a7e5432187d00b1d82123480842cf8846093214cc57709f90976a3b815a845f15542c041dd8bce22520c1c73f0c5d054634c838c8133054c37f406382a61552015c063061600ac0c181510132018c185802b258a0dfa0a8c09900c60c2c01592c506a903ce3dd80f31e0e122c78240f3891e12448bb409980c600ac185937480570c2c07980991a1e00ac03181510c9a487400783050c4a0b6c4104151813203cc1df409980c6026416d830b2cfe1bdc21c409980c60264079802b0616194c90e800f2cfa0c4204cc02b00c60c2c329921d001e59f4079836c805703cc185806300a60acc1a381dd045e1cb412e864d2b760b4416d921d277a0dc4a00834f0132003401592f100b20ca4246850910ba202ca6b808502a23cfa12ec06305320974167850084bb08bc079829901320ba414f926510da097214cc1dd01e6018c16682d928020a6407f88ae845f08bc03182d1061e1402117c30b00c608bc187c063059a500416d830b03ba0c8c14cd5ff2a02461a0eec2990a020a64079830f01320a7c4368439094a0772187c30f00c60b4414c8500861f0a64031830b045f004c117967f0bb10a66192832701e6018c16d8fa10616018c07982db059a0db43b3829881e70c2c03192c30c3a03ccab8864d29460c3c18940f38616018c96180f300965704072806306164b0c07988d7059a1292194d18306523dfa396d17d06523df237bd4e710350c467c1831121b11bb68bd9517230d1b8686f90e1091a3b9a330d4771f9d177e0dc81c30499176621b829917c9) (ReplayFast.packedGroup 6 0x414014411b8236047c74e46eda37e12348cf46cd829a1b02359c4bf04991aae3ca91750f2645ba084c19d02111a9e05a8770818b0314359410982124eba341c8352b15191601c8ec288b3493c22c40478d4e011c1f58bdc8c831e6439743df84b60954571421384260f7a1c6c7130e320e322d5c6bd01c516366398bf3192e59d4648453385820b1c76b452799061aac64344d1a5ae2f02263c639070d119600984c688bb19a4299441ba08e3bbc16290f4871718e41c5412180f6095c09043df87be2e7c1f08b9487bf0fb41ef43e38d924d6a1eec0ff2b3505560aa8418871320f482f43758c720e221aad07919250ad6a3f92670a41084e1f483eb07b9084620f842d1ad107fe2a590e683bb0ebc8e141678ede41ba07ac4dd0d0503a60b381651715034645581fe81631d4c839401d803a574c03080a100821bbc05840c3899a13b4366958c8163028400e812d0ea20074050812f0162030cb0293f681870074ae9806100ca0284096935919be0074ae9806100ca0772058d2b30142129405080c3003a03740588175025a574c331806100ca04bc02085850b0e2ebc464856703de14fc10480d10dda4d1c8ff83b12039034600e80412abe0d5402a40c3816200ac0508175003a574c032812f0082557c81a943f00e6015c3a684b70422249c2c280c322b612f415a8c4e8187007405095d3016204b433180c3003a50ecae940c387b60074050812f2ba6019481a943f0082015c25b85870b0a1d340158061024e04b4aaf8073042619f49a6921119e21f2c0689633289603d2058c0a1094a4acc050801d01d20374ae98065025e04b433180412abe0dd419992a70f961f34464874d018602c21bac01d2ba601940ba85870b0a0dd420040c383de030a1bad44b0b1903a600e95d300ca0284097812d0cc6018409380412abe50fc074867d09a25734058c175219e02c21aac01d00820bdc99f42cb80560b2a1a7c5572ad90d2e30d933a845f4b8c07140f5871224b407a822e8597106c4ea836914350ad69d383e319ad094e6058369186508460158af31765027e31c8028803b027c00e403d8c6205fa00ec211003a0284a218061007a0434b2a926912690846959834b014204cc3a8801d2886018401e810d03bb21242004143869e149c29a8354803b4acc00e834b0b0e36c405040478d4e2e62022c87506e9007600e80a12caa0284023801d803a1294050401d86960284099803d09aa01cc1ed8401287e40d400e8045127e3b349b58b75028e557c9e8861f0cc6050c39e88c52c6613cc3018cb50e4e1f5425b805503ba34d40f8cc9506d2370a0eec1dd17e6322464691e7173107760ee81f117760da45ed41f18312094c45489232c6e36720eecdaf06d234ba02acd7518f20da4695401d89e20d2c81a943f2c5210040ba8523014200f408680730ad2512c0cf951d003a2244317850f00aa088c0f8833b081a2bfa02ac401003a54740cf805715fe0f0c496867708061c6c20687c3005613540ee892f169e0ad417a80390336236c54b838d08ba218c343889921d640f4481805483bb315c5c88bef0422317201ed43f007a027e021903502fe027c1a580a102661504959843d0f961fc49054143871210341a0403d807a0284b2a803d0142011e3b48dad069500f601e93df007a0d2c050858709e6180c02393d10e3d011e0ba84d500e63f442c68da7191636946c8827f07d60b2c4898640807b011c2328047007a40d47ba949302ea1b7a01ec0472926148c0ba80a1021e15240a18715007a44347b8944f1fa6449c22e93e91229050e023853f0a9200f4a498523069605d405085ab221a3dc48248fd3222a449c890864508ba050c0ee47759eea18e60aa8774808f18e4964886b0c72510c030804725662122435c4010f7f1efc47a46398a460d2c0ba80a10266043c4358045127e3b349b5809f061618e430e8663007a44347b88fd3225a117444a889f1142205ca618915222a5634893486b82ea16322d5c94f0cca2544aa143dd87ba2f1a1efc3e907be31c21cdc3ad073643b21a5c0a1144e03ec72685ab10d6248405092ad06960d1443d495b8056256a448c891264524860508a2701f63934490495b8582537a490d5430b55212e3f6884a8beb2e1c2fa437b86f62e0a435d36b0c3a12a23cecc791926138c64841b382be06ca01ec921007a00e479e45ab8b5658a4050903502ae0114aeb826b287e10fc956879d069621ec4ad901d10d611224afd4bb192516ae050834b021a16ac4aa495ba17a256c1a2495d9b7a37140ed8c3292b74ab49bf93d11aa525663b18c392129137e9428b6f09be36623cec0a102ea1dac3ce47bf8f7e3e941d48fd686970284b14943f206a575c1358157087e01141a589579f9a411c1d690fa869702841a595d704d617dc4aad2b312650a6e14d9130926747fc499490b87320ebc82b451f9276147c1b2458d8b1a4122407c80f212921ee0158db48e6b1fc439a890a8ebb00ac43d458d9fa60ecc89742378eba08da1b2c3650b19254e4588808856b41cc15a90b092a313cc991494f89765314af9494d8fd21eba4a5d1851f3207f480d46b38d6624da49ac9351989252620694ef0715251e2d08554928b4d0497488dc9163189445844d789aa135a4a1c1e3061125060329584822333e40888cf6927b1f3427a84d3126f)) (q (ReplayFast.packedGroup 6 0x7d40f1896304b6045c1018909015e0ca21bfc06d08660fecad088af0ca60fc4a5595092b561e34400837f070a236a013c06d09fa574436086b72b56009c3b4876323ca0ff41fa843d075e08f422592ed0f9e0a445ce8210804f01b4ad584fd2ba256840098027276a1fb42c384eb045747941d783b108961f3c80e402780da56ac27e95d12b42585c360843300261a9406683fb07e21fb495585870b0a08f4275856325da479424986e509460e640139142813b08ac4948421085a027458146c58cde06b493395692489139679a82bd218510ce9a084fb2b4210cc829861b2ce108ae40d88b70e2651c4385822a86f7078c27284e306f51b0619a806d2b5613f4ae8844b0d821d8c43a46c1866a01b4ad584fd08965744ad08013075e479411b93b50fda13ac2c3469590024254424406da56601b434a83f990121dac2cd435986b20fe41ad438187fe0fec0ba4327864e0e045be45938b260e12356c59b10111a5603686952c21080610082031e811a569e893b507e20ff4127468182525102262c6470f3e1e9435f44afa1f6447c1d7904680db4acc036439f87e21a6c172436598120d921c0cb0b170a59d45ad4329971e1bf460b43278702259437e8b011d562d4a153c419055102be50b80af0e563052144d56f03320e0a133c26706b1084646d88a883eb084462184211841078e3a1841f1acd05ee1508028813b0dcc4b0406d80da4f449538d530f9a02741f9886d02f60ce419b936d055624820eecc87190a32040fa8bf082f71fbc036409d80da4a9c3e693d11002354c00983db0fde0ce419b80dd26da027411b817b05ca40c439c417b82f60f0c068417b84d61a6c1238149898e034204ed2a70f9a0cdc9b680dd01b60ce43e5826b0eb6234447a809d2ad20524947964c813b4a9c3e683f105ca44cc04e833701ba4db4497409da4ca4a9c3e4833b044a580434c80bd1a7101b6009806d276a3ac41f98d53100208dc04e8329117d027643184fd037e44cc356406d8026027411b809d1002354c43184fd00da0c6c3f883fd242205ec0df865306522d4441582a9054d05ee89987cf0d5901b604e8d5309fa01b42c28587037e0ce432986b929562d4434a84c508020a44006817b0aba12142aa885f0512086c2f0417b895e4c8c111887680db218c03687cf07e21762036c5870a82161404e88011aa6004c19393b102f610040ee819f2a3a078c130816f02ee01b2193c80110c613f442441dd8be231e4156903082f70fc417291330562165c2f8409d80261adc35a87ed087a08fc04e87630b0a161c0ee84eb28b102763f6843d047a05ec0df833525da027418d83fd10c605ec0df86b70522004427e838311b60a9e8c5839f1ff106fe43184fd02cd02763f6843d047e08f435a86b710c6004c352858503ba02749d8877d25da1f0c19383350b5e59a436288af054d02762c387ed0d6a004c35b858503ba05ec21e8241269a218c35281bf06720cd426282910802004404e88c506b224b436085550d8a16bc153417ba69a05ec99987c2854f35cc6ba80551f45027635b8681095e1e64153805501391a06219936e898b0fc4127c8630bb106fe0df8401117203420dfc43d047e13f41f880d105ca0e144968681117624542b384c5099d05ee3f6843d047e4d3427e8939266615040bd86cd037e0ff43e788630d5906fe12787ed09fa16140df856723fa414c46285d891730f0c49048919172347c69a86fd177521ae4358890915f0fc44574931926231ba1cfc39f2271259e2d094bc92cb2dfc5a686f916ad0e065758af915da1be457d4329866a194c0098329035a0e041c34963a2323e6408b8f2692c330341b38bf892a308849758308929f500446b84f6927f4d04a8788dc925f17c41584819ac022064afc43538392034204fc27b06a60a8417c809e92430b948188c78922b0f0ca6a4913872e0e6c820441380922344ab4814b0825242e09880630a0108de4008d53046e203a47ac8d1234a05240a5850087ef0b941fb94c088674d04829843322160d6246dc8db1fbe0ec48a248db872e0e6481046eb8a623fca04ec09d0dd523262ed82228437091c120821a903305bc0bb8818915344dc7fc839f2315210e8b8911a8d472f84823440f889a4e32034c48110861a8cada84830c4e01a4207466fa59a509211bc23728490aa61548c19184d0aa6216841f1ab5019e9b782a90cde019c2694891986e108460d4875875e479239ec73d0aa921ae216841f1ac5136e08284da90c756ac9008d74837f05ec3cc884b037e11ec0828665099521260b3955b0d5905ee3e6817a804f107c1018d5f1aba349c0138b54849f1f2c12747138e262bf238dc71b075e5442359d58d0d6520f61d783ad20551ab6356906c8e4b003c39246678cce124a41ad1a123ba14ac8f2479980261adc21287ae881f093420783748f2b065c1ec479385ea190c8d94771aa16169a251cc23186a2e2c6198b050946304a3b7c0192a4d1d365f985c3192d1c4e58f842716251bae6058b0518661bac61844eb8e261e7c27584e08e8730f42108c1c8e7b499c06846ad9216435a0eec7d10faa0c9a0b3c16703ba42441d88fb08d3f1a7c93e445988b21ab2397cc2b1b523684a038da28e4f33ec1f68ba88e373ce4a6491b28e3332446c28c8a8ddf1f949c587e50e8501b6036824d0c32) (q (ReplayFast.packedGroup 6 0x106e2d88720838b071400e43f9975233dc67e8ccd19f6101c67941ed8e7607b21efcc4918ba311c37c8c5a877f17a42f685ef1b9d0e9e20d853311bd0e4e78682bd2161058e0b185bd18610df60b78430819b0df4066438d8c0e1db21c4c6970b39058e2dc8162870b03044a440e1848e038217dc69d05f50e0e13e87d882a309ec0a84063847a018a1bdc0dd114501de2f580768147049c051435f80921c8a121c64904850d5e11e862080fb139c03e43538b32518a01ec393007a088a194c329176d0d3e21c8c01086d088625982208653347466c86fd1a2d0c9e0bb816f005105561c38155070901d603a894a863f1cfcb2e836b2cc10c3649f852112890bf612c83de855f1fac2e582ae85f70d5cacd42f985f2080610082fb0fb63eaa17dc3a507463ee217cc38911c6419c1d88fa884c31d34281423f89f247f41904201874e0e841d4900282f70be40bd41938c720e0a0b1cd031b81055e3288463119104ce7fe90710766463a08ac2470ba61332033d21311ba019a066d04f005101d61008074804f488c00bc0272c4e009c1bf816312b2009c130813305b2033400b92b3254e1f34276801f9266059a00bc02704c204cc00b82d904d6024c0098115047e055c00f814d0325098695983fb0266005c01382d905f6098417e95e9046e004c02182f5087e017c3108daa85f74acc16c82fb05fb218c0b342678a82586211fc01306761a64237413387e2009c602801705b203340958133025e4acc19d843d127a0cec009863908160bf41c141478fae134a00bc02705a6005c020833704ce416c0e78236802f009c16982d906760bdc11f830d270251a400b82f5028d0c3695682d328020bec16c83fb07e24acc11b91fd07060eda181c5350dd50bee0e285f105eb010c0e2809a847f009c1699401063d08de00895e483331e4c17a907a832710f418694ea828f0d6c1af8337043503360b182370d26425411b80cd02c6009c0e7801d0b8e0ff44a096250abe073c33694b1224a1f4c3e68147032604b421e4193a40e575c6918586828f073c00e8e4d022b03543bb40cd846e1a4c0b19095004e01940e7809b008608dcb1286d50cda52c40cc8941028e0c2c0e7801d0566033449d8329022a15a45b38da509ce35b2066c193019908de0b1823705f6009a11bc027039e00741fe92b3004e058c0e78237064e15942ae8587004e007404980651aa6171c2428101069e0c0c00d861d0ba608fc726434f812604cc31786f108d607a45f34329a20e11548234237804e064c013806502c6073c00e8801046e026c0218011028e5094959886307e22f1208ac863022908de0138065039e4f8caf4801d05a6051c0b18d5309fa13dc4a7964f090e182430584c30ac608da193cd53295d0c0e6a994ab0dd10bee0328d531002203c243856b284908fe06a841d120108de19d830329d5058e9e88027039e4acc0b141998cda52ba0b1c327004e0074169823f2b4a13f4ad581930faa57a400986b70b0e16140b190cf0dfe033422082fb0a1e06649a38b430052010c1d9901c82c7004c0328353046e026c823911f0086058a193d2b3004e064c00e82d32bd2004c35a85870b0a0c9c33b84e10e6e143c0cc8b430052010c249838d0aa908fe9e8823f0326009a11fd3d106f60ca49598027039e004c00e87d50d6e0c2c27e88630b0e16141a780cd0882143c2b3823f25550dee9598329004e073c2c2801d05a619dc9e88027039e16142c386b5002613841c687370a1e124c5a194170aa90d3e0e7801d05a60b64159910721464444823837b063a148c426834f0b010ca69e8802703264acc194437f839e0072194d3d1065213f4431911a86f70acc16c86a286534acc9e88027021a0b4c1948353821a5894a0080cc8653009c193c01300ca073c2c385850136158c2ae80430926155411bc7a509d508ae2b2858480db17dc1df4027864e08ac03680272b4208dc6a9826b2c2508ae115832787f208de9e880268457009c3ad802704d64f440368013254e1f2c3e6822b06720cdc06a80db0252200411b832707e6131c1a94327802608dc95984f526da04a413583270802065c28083290d0216144b3951c8653004c9b782850ff10c9e457871b00290a1608485848457009c0a0d2b30fdd042e194842117121bf460841078b0a341c3b840f3925231ac659836b163d009e013876b01e61ab401340f3804e584495980270ed6009c16d806d2b563014323867b0cd203cc0a084c5075e3cb2057c35f04824aaa013d2b3004d0276a4481070216120a013c0270e2201b427e802700264d3490887c9013a0ce419b8d7d2b5608dc4008848813b009c90887cd269a01b427e95d1015e0cec329809d0f9e086c11192c1295608ac42f8b64813b02bc19d802724221f246be806d09fa4394130934d013a5744ad0961700260fec1f882cd050a161c2c2928703be12cc1c1847d16ca08dc8f2839911220d2485440af804e09849a6809d00da13f4ae883350d32254422592c1107a07249f7409d80da13f421983350d320bdc04e95ab0d2902769a6802780da13f4ae880270ec60ff4193402780da13f4b0b86c10866009c05795ab11aa574435283db013a19bc1154327ab5608aa057c06d09fa57443608433004e568435283db115e0fec1f88339050a0dfc362837b2b4211a4b0b8f9b064e) (ReplayFast.packedGroup 6 0x66c2d881b52a863e4c156851d2062050c220831718f9052600a8265026a03f407f81010492120c13890310292566c30e862d0d421c843d58d9a8293043c3fd814884e3099409a80ff2c020adc28241498e2a0522124c48326f252b422f861b0c3a0ab4acd90310ff611020eed3a9031d05ce7e881728333066412441d18f4e1e84124419988221a0a0c1c27900de00a2031cf6500c503d62938bf1190631ec640825501e905ce6b68d911b4a367c26c8da682930e44625413f8a321cba08ac61b0bf903e696085f50e421e8430d86d70305030e00a841a81830304206832306e9009631c8408802b0cfc0128015013b004c167409181221322012c01503a2037401292c5002a074406c817301a6009413b83fb094100962bc801503a2037406980d902e6099401284a1109e2aac31a8bfb07c5009608a81d1002a05cc2bc857701ba0364132856d03e6148c0d181bd07f605d4009802502762bdc080844d0ffa01b4499813f0bb61524ad0819b03321c5c07c4025802a009400983fb037a07440b985790aee037406c82650ada04a427a850107ae12cc1f9934d2422064c0cd87c90f9a027449f8f650d020aac312860c813b05d4909809d20620e32031cccf0ff1005600a83f30949005625281cf002900661cc8ef4802b520c2bc8577067e030c132801507f605d400c813b051e2bdc08085051266018c19990bd18f1018e00a857907f605d400c826515ee15dc09d81011266461c95393d10f920a9a00cc57907f605d400a81c90aee0cfc06180d50026036c211811504ca04a427a806300320ccc0ee93d1055231e41a593b1055640c2031c33f018604a42bc83fb02ea00540e480d50026036c211826500320ccc12680b107361ef463c40198aee0cfc061812909aa0fec00a8115002e072406a801301b6108c132833d29224f44126829100c6187c00c8387035a22b2058c40d032500562bc856d067e030c06a801301b6108c08a826507f605d422d857907f604540618577067e036c132812909ea02c41999491029200520f7d12d1e6e0af4862414985224a9c9e8861f0f92131c20a886a802b4d040ba90ff002a484c9e88f0d21620af416540b18aee0cfc06184f5025215e41fd8115002e072406a801301b6108c132833d049a02c40ee81490a7e152400b833d02ea4f4461c81ef24260c3a0f7c1750612409a0eec24d03de019c0ee41efaa1e167c4a341dda8020e1445540b1822a0cfc0e480c3002e0cf42bb84f5025215e41fd81750ada035400980db0846099400a8573070a02c2092c63b0d62493c92640c38186072425240c38aee004c19f82650186012c962921d0c9a186c30f81250e9e4c7c250943b2c9e131c05d8b3b09ea1a04174830d1655049619f83fb2589030e252857905ce05d408a833f0aee15b413281bd03de4ed499887cd01860a3c57b850504e240c42938c4a818705d426a81dd2062484c28081290d7a04940a484c70e7a18b40619538824b40c406885490a7e0d2c155835d060e049481341ef85ce06f42bc8175022a0cfc2bb856d04ca4ed499887c903de116e57b806d2b4107be0ba81290a02066c1879213013a40c41c6814903261cf40f785e0871b034461c9571167a0c541ef42e78af215dc2b6826507f64c24173874f04ca0b841759339071a229427a84c706190f8e38e81ba84e30fec19f811504ca15dc0de838100da140413885f72b4214144939031190231ec6308bf11906137412a83e2867f0cfc2524409898e2e1c3ac4391aa22102441d86e0862f5444370831708110cfe0e781d08597238463190eb0692431a141c753131602c210ec277081d082e1728279081d07ae16589de83a315dc0c7c2651bdd0526123877482571964a4a4115822a04ac06980d902e60524132922b0c460b3c427412b84ca052408a812b012202340b9854700260872095c17303a2151cad94115831e04ac0978127022906ee16587be8257063ca4a86230c3603dc9a98097295202340a4854d04ca04ac09c95d701f604045d6874502da082c2b6857712661ed41a28440822b063ca4a86230c3a186c07b8091011a05242a6856d0aee153c3fa94af022a24cc190412b831e03dc9a98283067e04aca4a86230c36025c048808d04ca15b42bb81bb03d6116ca5784f52a1e24fc0a34283831e04aca4a86230c3603dc9a980972952024404681490ada15dc2bc81eb08b652bc27a8945055a0a0c10587fb18a631546248bef18ae0e4462d445b8376116a0c7c4c308ba09940a481d10322063c21d86232455130e22e8265029207442bb8b3b26c648ac30d964f165a1a0222ec2650292355c0e8c54f03a1077638b81dc85cf117475482e6829307240a444a39e52128c31f91f28947190c794430989ea058ca00947f06110c1ea3f92e9060e1e0c2d2414981ee073c0a4813d009a2bdc132828f027614f40de857909460acc0ba903104f21414b23844c894705240e782650ada06f457b806d0aee153408783fb2662059c3e684d68293073c2bb854d07e60fec3f792c904ca48ac094861f02911106aef8440870b093431c8384890b131cacd81548883474480883b32105030e2fb810101861acc269443f80960a4217ed66305fa30c207cd1a301f2407a219ccfb19ee2ea437e8ccc872b0e547e2441b8c9e106a1cdcfc907364112218c6fb0b4d))))) (q (q (q (ReplayFast.packedGroup 6 0x26413583f1087a49fc93882e515ee1f24a6a80e108310266029801f28da4e6404c409d803e034204ccb3b0026002c13592b3087a49fc93887cb115e1984226409781d6005a048c651002d01be67b84e319f1014e0298d7b00a6007c9e880170ca2354c400815124560cea035c3c501820932029c01f00160b9413583f100a622bc03780ff221210f43e6936d01a2064c058853b0c81014e1f8826b003e0b94029806b2c02499409a80e115fe2f0c48a406b80a60fc4135801f05ca01ac09480d10326131c313883880d709ac21e87c925660fc4a30801f05ca0a8403584d500160c3c2ec406b84f201349d0853d0a8e1e8c49f84f480a7007c1a283f104d6518400f82e50252036c19e92b3087a1f2c3e4806b0cb6024402981931f3a0e12029c26b087a1f349598052812309e404f817b01320a8a035c09700164d640358090812f036c135809f01a1024613c80db01aa002c2c2841d08760ac4339866080a70cf449b8680803f050402582cd04ee007c135946107e24acc9e8843d0f921f3446b809100a6487430d861d0c3e239424281ad012e2bdc59d813b089a056c28884892b4222fa04bc4d5012e02740158068813b002c1948421174a337466486fd19c1025e09484d5001643fc01589110b0a13d408484b4812309aca30804b04ee0a1c199809115ee2cec09d85f7089a09ac21e87c915ee106459d92b30016097445d858481234f44959922b0252035406e800b09ea161420e81091215009621d802180160a1427a401f801609aca30877e802b1614005c00b002a099401080d902b2007c005802101a6036400982cf0941007e1c0801e8043002c012801f0042030c0f081c704361fd2046c17511620084323961d12a612c42494025812e077200fc00b003e027400f81c7003e023413280910015007e012800b002a099400f8103027e05c40b58181022904fe00592ff02a618acb274103803e0094005801504ca040c0b8816b036e055408ad29317fa04da081c01f004a005413281030ec60454b09410383060094081800b01ba4b1406c8015274204fcae8883d0895040e009800b0306007c012810300160374132961329d20fda00fc02500160054132818301b2007c0b9815982d6060200fc1c9002a007c005818301ba0fec9628025002a4e84ad080d9027f004c00a826502760a3c09f844d124e24ec0ac80d08307009409e414995721c5c8f74025818604a4005801504ca06a40a480c30252002c06980d904ca009425093090c561a420a4c0c30252002c00a82650352060c00580c301ba53dc012801501864e8400580dd01a603640a480a503d61282012c025030506463b18350830706640618129039a064400580d3025206f41eb80dd03be03640c195cd07f64b1481883f3269a066c18a83ff07bd0666061800b029204a406e80d301b2005413292c5033206a6232835e833306ec2504191837a030c0058129039a077c00988851eca0f5c0e4800b018603740c7812904ca0fcc0c980d0831f0b34962418188ca05520b9c74f26710556465835e82a7002c13288468293002c5fd82eb089e013c0b5814902a606444424149801605ac0b881490ece054e10e820a8293002c06e8013081d04fe673817318f903e6acd8b790d9503d631f926129f1002e25283ff0016009600a801fa7a206a2005d2b3001603d400f8333004a21b40de81c904ca0fcc95385f70a0210fc3e489330c3e0554108401f81ea06f401281c904ca17dc28092b3003d03d60e780c384ca01b69598dee804b4acc0e78af709aa002c12380252c020ccc06d8015294a09dc43681c904ca15f427a934107e64f4499a9533021210ec0f48153028604fa034d12f073243c2031c68f02490096123826500da18e4005802504fa073c132910908760a3c00a92b30afa13d4084847d26820f0c17b8288804b091c132806d0c7209f40e7886d00160054b008af701aa036c21d802509e615f408483c329ba5482012c247037a073c13284f50ae21824012806907860f1c031406d90da07240ba8afe80cf3ef4860852d216d002e6e88eb1094a030c13281bd0016012c37b400b829205d40058af704ca0a3c0a483f30a0a019c0de83db018600548188c5b18a22fbc62c8c470fc61c243958747124623cc4868c570ae24fdc0368c4b2c0a5682033c265001604ec0808af7051e06f40e481490186005401586f7009a03d4b0b83f30a0a40c403385710fe64fdc63e80f90a3d019e818802b2c2e099409d810100cd03d60a4817480cf00ac9da80f48017052406192c52566002c06181bd0a02099435e83f302920054a1d817507b613d40c080672061060662d8c5117de217462b400b818606f428083f3029205d409483db002a00ac005857109e618249d0943b09060d4c63c90310362245c7b081988017030c0de850104ca1af41f981490392031c00a943b0dee01340ba84f50016019e9098067036222cc2d0960e801715f401581d3206231e4a31855d2c7e327464f8bf50c521f94214800a82e700ac14041498186005413283fb029204eca8c874e82930fec0618129002a09940c093a915cd030e13280c30af637ba061c18f24d2063c2b8813d0c0618240ee81750392099409a810101fe00540618053276621ec0b940c384ca04d408080fd090603fc07d9601002a09240a494310186) (ReplayFast.packedGroup 6 0x1a1c323813f0d71072e10582df039610da105c1750282039c05041ffa6be3ee20f5d5b11fe1079eaa38fc283c30c2c19c833505a23f5c7a18fc31f7e400c08b80a90089077e0158fd683bb191c696867b0cce354a0ebc335069d06462a881c9032205f2090c2d925c501260ee804903ae4b8c388840081af24c4588404983ba004c09091a50666012406b9211032e1f2c3e483d91afa14a2090c33303ba10fc30d831b25664b2492e934f0092075c107821506fa222ca4b934123fa4acc27c8835024107760e4948283af4e2405a80b70bbe0f920e9c3791de5073616f801c838b1aac8a9914d0f1e45420e1c54f27bd06f63ca83d901b6355a0dbc64729ce06dc33d41bb81fe05ca0dcc5cd192102f605e82fb003e18da0dbc7650eaa1aea0dad1e122ca0eac80d41b1a65a08c20d6d14f058e3c320d4c4e7184503be661926901dd067e00581c3037216aa0cec3db0949066616885dc83270b4c00e418980560b0c79441238c9253b2022c2c700b2048c1a4804505e621ca0c1c66903031f1433d417f85b649520bdc64d05b64bba0b7c63d092211620b5c02b29bd033e05488651026240c96e80cf084e142a0adc2d900a5054e0158c4c829f004c40c40df82a6056c0a786550a9a037a0a7c16b1192053a0b5c55302b7587ca5283452c3e4e820abc7b72c61054e9bc952d02ad037e06f9220829f52941a2412197a636946c88da716ce0484645414b85c600720a2c19702dd045601b94b7022904de3b18684826b002c02886e281df500427d40ed8c3e186c3b7952081cf002c11c40c18ed64c4a03ec0ef0d920dac03e408980260144135800b003a10f43f8808901ce03ec07e80ff089a0e0c0a780c081cf09ac09a80d3041e1cb2044c26b087a1fc40b58152807b022409b805102ba09ac1ed800b00262e5c64187e701ce13542e48c7f007a05bc094819d096a1b8a01ec00b007a0074932403d826e002c5cb808919061f9c0ae83db01ce13542e48c7f00a200f40be81792ad2053c2b580c1908a100201ec00b00260304028826b02b600f2073c089026e320c3f3800b172e004c028815d04d60f6c07380fb01fa0404226838318f6053c21e84dd0fe217242008c7f01fe2112073c26b02e50226959826b01121d44656408993de002c00e80c100a209ac1ed8741080203b4073934d011253640bf872519421c7c2cb84b30c6231d40a280ff18ae0c04632802b05de4342076ccab0fc61d040058b9b02ba09ac0bc86e32ad22fdc0a5814f01da03fc080884504a231941df8ca3086a0624a708f5b0b5a075c91b8ca682e7002c00e813a82a7002c2c140c1801609ac060800b00a2054c13583f50a9602240bf863101fe2114959858082e31504a4b4137920e1d6c09b81c500a2002c2c285870802099c0cf816f24ca4dbc462827d02b655a20b7c00b02520d5c2804137838a002c93f875b02ea16142c3854f2b4208ac9b7805104d6002c20088c504fa0534ab4844d0d8e04da0b5c01302b7002c00e826b01ce03063a8840080a3056c0288049009e0d14060817502d60304028804904d6010c09a9265009e003c006959b2a82360c818832b189905ae02880c10016010c0249265009e1fec6718ba910f6515c62640c18182010c005946d247a0052028c051002e35ea0adc04300920304b00826b1aae17dc09e800b02fa15d427a40c182ee1c4406040e782de05dc135800b089a04d41ab80d301cd05669a9801682ab002c00e41538a86525a0a8c3e92891052659687328283002c00e82df094904fe323842b29fd045601b838e82071d7c12140f999da2c9c2748cea81d7019417a40e1a5b63dc206cc355189903162a7817c80a751b400a40278fca0382012c18704a21f8c495401584d60054036401f8d420c1200ac01f00a600540138d7a802b005459d8af7003e004c005802506e20e2406983270183002c3bf4025803e002c06e88d1029e014c024956905aa15bc19e80c50be205f406a830b002a2cec57b82b3021e22942cd934b0182036413592b324fe17dc0758933111e009206cc00b07b21f2c33881ff11a5014e0298d7b00a6005404b4053802a007c029800b06e208643d980d304be14e400980491676582c09d83890bee11341c18327029e03e49d086fb0862036490e861b0c32568438b8ab9029246d48f9954923b10366172831520a656846714053803e002c06e801516762bdc029833308264acc13593d10bee24cc435918680a7002c02480dd2ad22bdc19e826b087a49fc02987c90c4a105ca6940158026007c024800b025204c447a8357049a034c20e92b3002901be0378ce281831eb497c88d729a50096218816301821bb4793401f803e1dac0a0801f05aa0b6c452859b004a09ac1f892b327a210f440487c90f9a235c06c80eb81ba0cf42f094d30a42164c47f84c681c31f9c68c4025803e166c45282d505b6009413583f1087a1f243e688d701b312140684025803e166c9a5801305aa0b6c00580db002e0cf413583f1256610f43e587c90f9a235ca698e9924e6009459d9271003611344478660804b22940098129098e105c0f38024808b3b641a4804510b5030e67d8ba919fa33341348bfe81833c9c84590b9094502c6136810109e604ea04fc7c12aa9027661984e31861026605c93dc80a72bdc135927f073d007e029801f013a)) (q (ReplayFast.packedGroup 6 0x1d62d792691ae601d404a8c23155611446bc85b31ae102562d792691ae616fc2e085b51ada35e46b887ed25ee1dec11e85450f5d02169348d730fce096c1e088ed11e223ec47e941b1a564ec4971967f1ab2308c3cd8d7880eb088c03a8c2280cb005c9bc809108c654b407b803b25660cec43184fd0d321ae406f8c230a8e01d201dc26b1af64a9c3f984a5002e02440ac922b1bdd00d6368885f0482091c265847b08fe19a433a801b099e00ac01a8cc328c2019417282e301d60fec1f893e30075019630d955919865184015861b05d20fec1f892c3277a00ee2c285830baa065406140358da2217c12084cb08f6006c267803b021a00d433a8669021a40c421b84690ea210f43f9806507e61612032c8d501ae1cac3f988670fda03cc1ed86270c361c7420096370392248c0b388d918f2138c9c88ca480771b4442f8241099611ec032803b24d10196368885f020a0904265847b08fe006c032803b0afa18ac2c2816d0cea19a4171809500520214955939525c61f2443185151506058c0da40858c4e4ed496340658da2217c1209460807751841fd84f0806b1b4442f8241099619a400d80350c364a5407b843d0fe21fb495986270c360154431871d2ba240741d891e4806b500433a9436801300d429781fd001205a2007d02b010a408401d902d1fae1b74015800f201a07ac0328ec519da047c0ff813d16c1034625d9538810b02147dc80ef01a23efa077c13f1d8a050c07782bd1fad050e0428fb9001e403409f8ec52056193424690130cd2060433f40ef810a3ee4007900d007640b409f8ec52056193402c80ef0c7a201c7eb81171e860ccc96140ef9f8603bc7df80851f7204fc7628fd7069240ac0a1803b205a04fc762800f201a3f5c81580851f72193431e8fbf057a054c0c1901282a7123428488030bfd050e3268fbf1f863f5c1a482bd001e40347a6867f06b619a41088c6081df02147dc80d1a05602a63268198810b04fc762800f201a03bc0548f431fae00aca6f902b091a404c3348085202e12ec28d869f2a3618ca042c03b205a04fc762800f201a02140548f431fae40ac077802b29be123480986692c9e0c74428890308aa148c094803324621e1c0688603042e1792068c03b205a003c80680d1205102a6042810f027e3b14077800f201a00ec816863d0be620ec2468fc3202602a41054085810a003c806813f1d8a083c077c2c505723fc4815960d1f7d0216042901704fe003c806813f1d8a00cc01d902d091a40ac8098669299a40a40ef80d105660b140ba867f093a3fc2068c68d0c7a0e3c22a884d10a222844819231028616dc2ae8497095a1202054c03b205a04fc10a4085827e3b14007900d010a1234a7d9012810b003c80695d9112a1fdc81584f7095a12ec80984771f7e58347f8895b1fad00ee0078085002e3fc401d8200810b02140549020810b034404240a9a056019432380a91fae015c01d83d1036e045433582e108f203ba08ac4250c6502a60688fd70152054a068c03b1f723f5c16181ca815302a409f805281530acc0429021103e3d0c7eb805700562ca467c811706d63b1465e82d3129d021601d8fb91fae00ac007900d03d6537a01dc03b010a0b6c8154085801e00ec022c01726e900ee09f8ec50ca63f5c0158ff12056528c7a181170076078419a8fc3200602a40228fbf07964c4a01dd3752056194c16881e71f7e3f5c02b802b05da05aa007d02b0c96117c007800b007640842bb88628077003c005902b0c960a6422f400f801e00ec81580652696016c810813d2b55016e3f784fc807740ac0328ec501ee3ee4042864b08be487c006803b00b6404c3348447090d021681580651d8a192c15982b90bba3efa01dd02b00ca3b149a58f43022a03dc7dc803b010a201442c81890c1e40ac325921f002203dc17c80d10bf63efc13983b9070e22941fe8604831340ac0328ec503123f5a08ac10f023213f4810400fa056192c90f800f001a03dc7dc934b1e86117c0328ec5022a07e4816878504320acca7c884d0fee151c2b485752052526c33d859b01ea404c32e901700b6534210cd02b0c96117c2ba8174842b3b140188fd683f340ac325921f001e4d2c7a1845f2a5614f42ba9029204a19ec6a9934d20060abc10186652b02405a08ad02b0c96487c006845f00ca3b1408a902d03f2404c24790210c1615d4a7f92ab1aa50456815864b243e003422f8115202607e63349320822b03dc7dc863f2056192c90f8011001e00349a58f4308be0194762848f2042548c2b486090c1615d481486bf02ea19ec2cd82b30cd653e407a8fbf109a405c42c84ab0b4612a402e84bf0772210207ac0ab29f207e4346832f022a16ec07a4211891a404a107c1df29bd082ea5a901683ff18f418581eb006611643478fc306663ee43ab8fd683d712440e5c13f1d8905ae1ad8baa827f40ac032c1ff1fae077c0b5813f295240340329021021a404ca1b848b0c0e2cbca6f416b9fae019481094a9201a3104809848b028205ac16081ea827f0b7c13f82f880cb0194a54900c80cb050410582b305ba0b5c16f8fb91fae3efc7f88361109a21640e580652026142402e834707720f2c18f40658396082c16e8fb91fae0b5c7df8361109a22840a0801300ca25042ca8c410cd24f8c80b84ad1e8602aca94849b205a) (ReplayFast.packedGroup 6 0x240fe85e2807f1bcc18840358a463bc401b88c3206200fc7e985370a5a44bc01a9120807f40c4778803711860acc027934f225e14ac0189120806f0afc85240358de65432018c1c902e100b67ff802d1fe64d2c7ff802d1fe63cfc01894a91d6900c60188fab006a400401b95ef1f9100de42a8815006a400401f8ff9093e3f040188fab065e496c003863f006e52e47fb8119000a5144428890310a623e4405884d118e00b47f98fff0c96016c7948083091e09447fa8669261a1b9c02e800d244203aca7885230a7a3ff40078ffb2a6e0dbc23a87e3075211ca02ecfff005a3fcca4d949d0aae3fec8fc847480b700c402d8faa807f00c47d5803f00b70b0c7e4403f805a3fcc7ff864b007e548c7fe403f805a3fcc7ff8851120621544738035200200c47d5802301ae3fdc965852309fa17e401f800f0f1e243c2e285891f8100fe01682971fe500c6070802d9ffe00b475a80310046553cb1395c705f100c67ff802d1d6a589c7dd803f00b63fd47e48fe705763eac1b0884d10b201741dd8fd9077200ac0189267026d00c601a90011f923f9c15d807500623fe203ac48b0a2d016e0168eb51f763f247f382bb007e3eac1b0884d10b2016c01184ff021a19a425e88210cf221b418f405b9f760d1ca00850918823fd201fc02d26be3ad2016c03f1f5600b42468ff51ffe19a40bd864d104100b67ff803f1f5619347e4805b006a400431e85ff113e205c03a8f3f022e00b405580071f7633fc16882c701823f9a03ac03f1f56012c0bf8035200218f42ff889f101a00cc7e4803f1f56016c44a8899120601d47fc808d01523eec15e8059010e047408980231c3e38847f381a5299a3ff40568fc125c60a32056c8590c7a110c347850b2a0e3b6405687df0f121b6432f9238811b00d48008fc9007e3eac04680ab80b203ca03ac035200200cc02d8fc901de1a347fb868f1f82047c31e85ff112e230436e84ee80b700ac7e4403f9ffe00d48008fc90eae3fe401f80311ff900fe7e4802b058600fc02b801308aa14c4a6f8523001e123432481031fea19a408a403f84fe00d4800830b1f920cf43ab82c31ff20c7442a889d007e3fd424695d8807f0c744288903004600d480094b508aa3fdc29192310f0e53340818ffd0a62003a018d4cd00473f2407c802300b6024401a833d00623fcc7d5803f200218f4185810f0eae0b0c7fc831d10aa214444e89031ffe01d47fa8669296a3fdc44992310a461e1c081964f001e140418193ad1ff901d62468f2a80b73ffc3ad81411d6a193401a900100623fcc08793c300b63eec02c80f31f91016e0a08eb500623fcc246867b0cd23fd2018c0231ffe192c07b922b0121008e01a900100b63fe403a8ff31f9200ac02b80ab1f563ffc0a08eb50586537c22a831d091a148c4288ff5120619a40118fbb11ae00c47e0831906921e1c622810300a60b82011cff308aa06147fd813f0a56008c007403180ae00d4800858b1fee00c479f81610f0255c207cc1591d6902ae7ff966d094902360548fba80eb3f24015803520023ffc0a0934b1e7e3ad402b800b021e2ea467180f701023eac626863f006220ec7fb8fc10f76162a02dcfc9006a40040158702806b00d47ff81dd0f8a023201ac0752a5a4acc7ff94a9006a016c7fc40359f9201d4a968f3f1ffe52a475a8117256600ac26a813d23fa12b40b58ff7006a02ac01688111142502c7e080f92c360cd4159816882d754b4a5484d5027a3f2479f8eb5022e004c0ec8b5d091e3fd20b4c6111f5503e607c8ef7166901d67e4802b02d23fe40b5886300ea01ba0b5d3f702d305a47fb8ff31f9200ac95984f509fa12b40328fc1281622d443488570a0e0d247ff8fbb0c8e177405482b3063a3eaa0b4cff302d23ad495984f509763fd4246803a82d34acc27e815982823ffa073c24102b2012c0738277089a092c12384a702d1059e1fe816682d31d8c0b3d2ab258d05660258277024e014c148861b089a0404125800b175a1d6c95392b30f96198207dc95f18f1039e1208437032209dc025844d029a049c09480fb0482014caf682910c36037c005875b254e10043e581bc817b03fc185801f04ee012c22680bd031e039c962815901f609040b38cdf07a9059e1e7946d0496002c934866082b3040482940e78482091ca74869a817b0c2c00f804b0526049c96292c30c9a056c174401f8616049c07f80fb062a0bec1ee801f01a21b6c07382e1017a166a073c0ff06160c5417d83dd01f6007c06886db05aa090421b40d180564124015912d065a43fa011c6030a92039ca9c84c101a2180c2a4855d0aca158c0ac8023247e13f20acc1d12a65039e2be80e70afd054ea6780cb014e0d320a1d2c9008904fe7f981379ffa3fec29284548093012400580dd1da504162a4813681eb015c9b6887a81e70af467f402d805a1582077c6dd02dd03ae2a3846681c303dc7f940bf817e136c25440df83764a3a06bc63f01e901de3f080768187004c110409584f611ba048c34500ca0cea042c187023e452a032d3d100ca066a03ac0170949019625293d10d32024435c403b807601940cd87ed00ea10e41fd83f107fa4acc127407580ca1aa40cd87ed19c600ec412802b24220382032c03b16ba1a946ba806524d235cc43184fd04b61f9c0428075018e0cdc9dc834f1a55))) (q (q (ReplayFast.packedGroup 6 0xc6cb3f8637015e10bc054966725320d12011c1750003012464a800116e20dcc6e14001809200ac67d80010012002c07f8bdd003a377c61a927f24ca4ec443588f502be008a024c0010eb60122027c00b001200ac67e8ba917fe33dc93f926509aa031c0d540498eba012464b804b962e00246498eb10e224ec43ef8b9917e631cc12b8bd7068632442ba8c8a80931d740048eb10e224ec400b83731b8a2f6c6198d5f04ae011602285c30b8236942ba8dbc808b3ac45ed815f24b215640228d4c802f3ac45b78b7315e22c145aa87df2cc61dcc0ea815f04ea2d9c00b92590ab22d2c022c3770a19005e2e0857516d900060008009002e1fa49e8934d1d6200743ae9385256659fc18d83db0dca011458b8b9917e631cc648844918da17a4a174045808a0dcc6198d5f17b6353403d841f03a501165aa8b051696107c1bc91388003000400bcdc3192a0dcc9e88b708003002436786d300ae1f4c00983130002011435b801708be151c4a6404580121b4c367801300021eb201dcb052cc6057c00c94e10ad22da201ac569003100c637c826918350026004803116de246c64980351b8a4acc6de803b18661c449718dc310da0f6c1f8870717b6353439580850df900ee01d87c51b8500ee755886d17b500d6018800916de246c64992b3276a59fc9a687c51b7a0bf45ed83db07e230cc6e1815f1a9a1f94a3e822d2b0e00ec6af8701171900c60048031167e0dcc63180351a6e4acc9da967f269a1f146988bbb07e2302c69a821f1a3d00d60188009167e0dcc631803518161c4465a92e31a6a34c41f8825b09d251bc68f4035a56621b43e28d3117763aac69a403180120dac21a86c906d22c5c0188b050f8a2dc44368af125662db4755821f16e62d2c1f8967e806300249a68711196a4b8c5b98b7110da2db41f88af104b22d2c203872b0df22d9c03b8b5516d6174415a4009805600240188bff10f6062c019c00b0056129495983f100de10ca018c033006200d401bc0dd029e048404840358062002461192b3013a51b461a800b1716129495983f118621bf46094031801200cc005801d006e053c01a40098016002401893d1008a0124027804b19223aac3ad8c9480970fa41b4804a809f34c4755875b1a69012e9e881f312b901260248d36808b002496c83db0066015400593d10062012c69b80450aea34d2025c00b001200c496c83db006601549e880490aea01140f840499b8a0da464b404582be09443ee870729c21ec404085691919002600492b327a2002c5ef946d17ba2f640ce8a1680134f44a36826b0012371c9598dbf03b60f6c21b400984a24f4401980451b8a1f740af87071d560fb4a7080091b79011695993d104d601246e0804504d2352a024d3d104d63aac10f8d51008b0fc421b403f9752094467d872702be1c1c75594e108da33da019c033007e00e443d803527a232d4971808906f500e6a368039269a1c7c02292e302b60242022d34d00564b8ca36800b07e24acc1fc403f801600ac019803728da00e49a680dd01a62ea45028cfd033633cc39385190e3e059400796070eee00540e24039a8da002c5c58c2b186a4f4461b870502fa1c7c0b2800e806f21ec06e803584a62fca019c00b27a21d6c00c403197b62eec1b48b98803307cc0be80310a320062018c1f302be03a45e940198e3e003a008c295120900262b48dae800b532c0a340038566000c00e80052905001e60a86f9187d001600182b306fd000e019803100120064002903105663b9415d88c30006050c79b400387263b94063802b05664b3c44a889f10b2205c01a909d269e52447608ea3002214bc001800706ce0dcc32283970c263bd414e83b91ee900d696788991206227c40b889510b200e401582b307622a4c94f83991d820dcc1b486131dea4a54065861f000e44cc1dc829c806700c400c8009000a40c416388c3006a427415e811700663ef4229802b05660e4c0fe8037218a18549674037802e4eca01ac005057a40c400c80090062045c16388c300663ef41d88392806700e401582770566013c3e7934f252a431484e861d259e227c40b80032a6a07cc85d839304060e6427290ab2b1a053405f81c0806300640029031056600cc16382bd118600d47de804f269e42742958031218100d6229815d0a6e019c01f909c8067006400290311dca0aec46180331d8214dc296909d007e3cc2019c2b3009e4d3c84e852b00623cc2004c0090033001481882b300320af496490b6803340c415992c91e3100260029031056600241c980331d4a3b049a7909d2bda012400c403380120014015903105663a94985804b03de524484e86010f22018c7734009800a00ac81882b325a20af4985804b2162431414594910c02427484f879107321a3c8558049024a3ef2002d03105664b2488680051ee2528c300804b258a44b487f90cd29220c2c347912f00d21e4402481251fa5001677882b3206200dc46192c9000a01148964005a1fe3bc485280591ca6395415990312592443401a80330c7a0cc49678895113e226c44c8859104e205c47c8903019e00247e9804f252a4d3c30f912f0f224a7c35783990c26185c344868b21e21c34899814d0fc60ee414e8005023220da002c817000600140a980cb03e607dc0fd887110de029c0bc823b0f8e068c394818c8013) (ReplayFast.packedGroup 6 0x304c364878b1815012e611804b009212e4618404b984630cc0058b050002012c9348c3104b60022025cc231866002c582800107e60fec1c08c1317e61cac03f874b124a21841648295000501260058b050fca51c447888fd1866521c60583eb07c22fcc3c58c12808b00747784041859a4dba019c041006500fe1cd8913072a3e9201dc139020224ca01ccb3300162ec2019c0e5006302d405b87fe8053002c00e825f0051001646e8004805304f40cd80bd0275008e0a0805302e9005e12c8251186100460af83790062473a004d56109c6027a000c02b000200a40048023199a33e400b8ba900220ff49a68cfb17fe087c5c94011805600a45d4803919f2008c000803b17fe48443f9803319ee0044219403b807200a40158cf919fa1f7c01f8018807300241fe8000804700241f8800080130024000946d004500260158029002e2ea402b8001001233ec0118cf911ae0a5414f962d199900de45e8dbe806b0d2c22b403186f2107c0ea888310fe20fc43c8889040a565c1da95bf080900a600080090f164ec400b802927a251b44118037006237146b18dc71aa21f8c1bc91cf10fa24647bb4031a8da4f4401c8019104600d46a180311ac100d6a3680351a9e3d5c9599418806b057c12883ed0fba3aac37c8707006a352a01ccc13186a306c37c8c36806f00a400081f3006e037401c4035a9c215a46a44029801200043c5886d0f8a4acc0148af117b22f045ee825b0e561344431963b17b500a600493b100021f1401480350f162dbc6af8d4d1b8608b46194035800200243c5934d1abe35346e186f91b8900a695980010f8a00249d8878b005236fc6a58d5d00761be49a68dc08053000401183db25661f1400493b10f1609643f3801100520d64a0082ed0bae23bc476882f0ef200d49a680450dfa01e461a40459696350c60981b3022e011201ac2590bae23ac443803504b2175c477891d0dfa3544023c7070e9100d66a78d611b8e0de421094a080530004004878b0f8a008c1ed93b1052a00a401a8d4f1ac20de47c6858f110500d60008023059a0a54004878b0f8a4acc00883db22d200d2022c41f1a3500d6b1881570e161c0438386a51aa20d149a687b3018e304c2d7820680532d2caed8b7080231f9c00484df285213a4a0080111695008e9719269000200243c5801700464ec4b3f84390fe2208c01d8035000200243c5926900464ec421c87f1002e59fc411803b0052137ca149401052a576a01dcd4b16da30c46df822d1ab900d65a58d4d1a8635445eb8c1280531bf44534023a4d20004004878b002e00ac67c8ba90222333467b8d0d17fd005e4368001802e520c00b80010e820024015801d004631343ae80f524ca05d430080a4804700a40048023008a00d417b803a808b005c9714035808e0bb401184d5006a0074014801700021d04b3f804506d9011e0118029001200ee9a084f480470074014801700021d0400492e3276259fc93f803b268247f4023858d00461c1c8b5933d22cd00ee00e800924fe005cb3f93b125c600d401480010e820bb401d804582ea06b201dc91f06d900d60148017094a218c0048017069e0bb402293b125c659fc01a801d00520db41d381d7066600ea022c017094a1d7201dc01700120d0417b967f25c621aa01ac029002e129427e4029a4d2005e0008741001200ac022801d0802005c07f826b005200d401d80f519b601ac2cb8cb92566013a01dc029006a0004004801701fe011400e93b127a2377c5e48d6318364acc7558d5c8053011400e8009002e499413580ff00021d042008013005633e45ed93d11bbe036c06a803b1b8a30cc0cb80290bce4fe46db4035802e00ac01a804927a233f2024c03500021f8c2018045003a002400b927f09aa499413580ff0e82100400993d11bbe036c06a803b17be21ac61b819708764acc0af81d527f237040b18234806b1dcc0008045003a002400b927f09aa1d0420083db00561c1c21092b3006a2ea40ab8cf6806b0024932826b01fe0f6c3a080131bbe036c06a8197049a00ec0f48034807709ac46782a4806b1c1c3c381630f71005e0008741008a100400b83db00121d749d88049006a2dbc57887e30096008c38384210ee601545b68cb5007501563f181570e921b743cb404b8012004c95987ed269a2db421e8b052b1208f40d88b6b16ce1dec28985cf03da138495c4035802e00243ae93b100920004022801d07b60dcc5ed807b04ae00d46e292b3269a36f461987e502be107c75a93c5234a046a01acbdb00021d043c387dd0e0e10843b98f231b5e012c65a80351865012e3c38bdb1b7a2574a04940f24224b4c2c88da4808b005c000800900160fcc3ae93b1276a011401186f90093357c1b98b548047008c5b940459a9a0dcc5a54017800200240158c4d002e4ed41f993b1192e31b437c8c72802f0f6c959802b189a00249d8801d002e2c5c07f93d11bbe49fc26a858c802f00043a08c910056313400493b118e6324c04588ef123a005c9a688e10e91005e6488c93011623b43bc88ef105e2e6412c8bf30892075420f8f9f036500060008049002e2dcc64b802386e6371200bc0231d62000402480090eba012c9d88711002e0dcc6198d5f2cc60112000c02300021dacb2a4049a7a24d34011800100121d74b3f876100921b4cb0d87ac8093)) (q (ReplayFast.packedGroup 6 0x2c62b8c4b1722316c62c82590011003e015800b003e1d6c0078400803f0c2c017801f000604f200fc02f00560194185826b003e000c09d402f80560194005802f039a04bca27402f87fa00ac032805327a200d4068402b90520c52007c3f307e20074032832b00ca00ac185801304d6007c05c806b027600fc0288144801b0004017911f22361d7c0ba800d1dde003c017911f0aa23f3401890f5034e148c2a680332236441c15982d12146012ca404031805e447c019911b05b600c2019c00f005e447c2a88956805f00cc380802f008500ce82383af21f5003e00784af001e447c01980439f9a446c2b790fb074a43d2019c00f005d00c60c88fcd0cae10fc0188048801f003c7e6911b0ebe0644b3f871e801f446c3af949f0dea00ca006c00d039e007416c804312ad00360218fcd009a003c88f800d2925003e021800f1f99010e02181412235010e0e380430136071ca6c81c7003a154425782dd2235013687a9047074243ea025d0f526be3bac3348123223e0e9487d40498092057411180168093195c0828033a1de0e5c87d40319eda07f487d402fa23e0ec487d400f875643d2006c2d921ea0e8c87d400380164acc006800300de00741f884328007595c6bd882d2cae4acc6bd80030202049c49987b480070034135802b001e4acc513800b003a023c0a080930b0e000c867822b0dee085c024400fa566003c037800b032624cca00810109aa595c6bd8e4d01320c52007c00d2566002c00e800f07e22232007c00b2cae35ec00e8093105a00ac88e800f269a1c3a014c00b1799003e3da9455005d003600583fd0039001620581270c71000e001922b0c464f7c29e804d001a001402c861f02564d2c0078003009a04ac0e1883126962bfa007c00b02aa04b4093808f098e18e4a8e840b08761af402b83cd029500160068003000a04bc74f93df0a7a48ac311815508d60154104812d024e034c2058639009a04ac0e18831256624cc1db4005800648ac30e812b1d3e4d4c0e1804d106200340188033045e073cb2d823700be018419e81bf04c61114331867d24e6250c00283d3096d000e00192692c0a003c001804d10624d2c006920d274214f4014804b0fa211c402d85a72612041a02dc04d017608ba025c5a52b720bc2014c00d269601344188003001e03dc906952d119a029401481b910c613f40da4029809a4d34a3c80e30d4e08fa007c00d2696000c00788cd01ee0294014804d106254b4906804b00b6035491586232caa002c0268585083a24d202dc47901b100a60078003119a4d2c07b80a50f3a4834005804d1062003419084f5005259549918212805348ac30e92730291003e9348003a5665814007804d1062000ca96931128f2212a001c00f009a20c402c805325924d2c0068003241a48ac9d081290c3e188c29e947f005209140f480712ad62bfa014d47f025204c40268053259214042d380bb032e0e2c57f40038052003c026883100b2014c964800b2696003459d8af700aa14f457a903b0c36016c001826b01bd016e13087a92102565202ac5a90b4e1f4c05d84ed0df500a6007804d1062016402992c92696037406981e50002015459d8029247e33c42188843223214f438c405580b2013441880dd2a5a014c000800f03ca4b249a5920d2456140430d83c90006016a007d2b32a5a0134418805900a64b249a5800d00aa483491596050c3a49cc3409479001e06e400180ed06c9015602c93d1001a0164104804d1062014c031908100aa037400080d922390156006805904120134418805324564d2c30d805d00c6420496485e100aa5652031c04d1062016402992c9269624cc421405d8372058c001825f01bd016607b93a10a9e0134959805880b7036414d4059906206fa02bd43b03421bda02ac04d033e0312025cfef009645d2007c00f20e23ecc1d89096801f04cc1d683af001d0036230800d0a9e03dc14b951e801b192c33492250cf600342b5949a80970ecc832404984be4f1c0098885044605dc061401780ae304c61180170e8200040258b05001630cc0248b8b009e1fcc1148bf302ea011604080448097005c02480571826308c00b804b171630cc273807d00aa302c491878b106620745f99423046606ba02bc0571716012e025801680af308c00b83e700ae4acc6184057802e17e40278c32802f015c582801700162e2a00bcc3300b2005c61a83f51826061c1ed83fd17e63c4c6114057802e016461987e7186a13a402b4017986a005c60980631716016461987e72caa2c149d28c22802f30d4619805d186a016c02c8c330bf2018c5c580171f5e23c436188ef105e019c5f9807b035e08cc0a8406780b230cc61a800128da1e2c5828c0b01161b24475928311d20a5439a40639d6230d202ccc35186230cc137805928c22fca02cc059186e4f442ba8c2b0af62e2c159816502fa0004582807b01423aba02ec1a900b75954582405984de51845f980011d622e2c02c8b0525b2007461180810ed63bc202cceb1171609bca308bf30fbe000402c8c2300fe095c47b8c0b280249a4b06804480b31f7c6148c2301e215ec12b8b8a80af0f6c1ff83f507fa2e2c6098bf300f6588a02ac04f06c61d2461685690e1230aa027c0011862005c00440499866308c1ed9269000230c40248b8b002e0fbc1f3956117e6) (q (ReplayFast.packedGroup 5 0xc073927109ea1354135843d0f92037406d817f0eb60ccc06393d104ee002ca4881672af60fc437992cd0f1a161408487a302c646340fa81e30216081c20f842d1795001e000826b000601b2002c001000a4b14a7b815a800b09ac000965700d9000e005801d011e02ca000c0030122000426a8003012e09ac00780110016035400392710326005ca008013256610f419e800500121f2417f8095082d00261358001001e00441fe83f100124f4401b401792aa0002003c0070001004626a8173020203ea007c00109aa09ac1598173000f04044aa40018eb6001c011801f00320024007800b19220004022400f8016001c00e8023003e0064001801b27a202c400b8001001e057c01e8fd2800f008c00f8011000e00640018009256636fc00d83db008e248c41f8833009e0fc49e883db085a346c0d980c700e60894932805305ca03f41a582b080474acc0048d72802300443ad801f000e0064001801b00124f4400583db256602446c58de9187a036c0af9569004a40746aa812f07e2125465740118eb6007c00380190006006c00493d104d6002c1ed8013256610f40488de9187a1f2c06d80d502be00941418d55026a05e41f88795032e12643304007800e4f4400492b31bcd001e001801b001200443ad8006802310b49598c3a800f0024001826b0016001c959843d01221cc43e480db005a156cab48416800f006401182b307e200440038c1e80230f6c6e18d5f04a2043c0088d4c8047007c0058d750002011464940198012002c9598bd8801f002c2008175003a40c41e190530002005c36f94630a9e0062004c75b001e008c9e883db004e076c6e381f30bf2257412a80010011009e9e8800b07b62f7c0058a1717b9008e001802301ba005a011c0910005003e001800f01220374611401b81ba0242007c00327a2002c007801b0122031c5e681ab1af1006e2fc800304d6002c26a803b01aa24cc04b810124e205cc0c994011ab2004c051833d000a24dc00d400f8eb617e49e8826b0016107c0ea800f07e2008c26a803b018e35141068028804717e4b3a8324801f1d6c9e8826b001600740ea841f04aa17e46f780c70052057c102877911da35e40648d8d2ce9000e1358751003e000c007401f914a008c9e89348801f09ac00792b300660f6c015801f07e200541728701052a00c4017802702ae344a019c4d5270633c2017c02f0063002c0878039176a2e8c3a4872b1232089c377402f8016009c3f181572899009e68a8cd7004e58bc0c3807911de2ffc44083bd06ee0de42cb8ce0803f000400f402b80160acc8188001080241241e190f10dbe0e740c8912e803f) (ReplayFast.packedGroup 2 0x4959886309fa0032000c4a5000a0004003833304d610f43e6936d2566000c073927101b61d6c06a8009002a10fc30e861f0016100427a87cd04ee1614007951d108a010401080cd06e9003e00585851a0e157425587328013001400080072566)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32737 : (runProg 6 (evenMask 217) (s32737,get4 s32737 0) p32737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h52 h88 h90 h94 h96 h100 h102 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s32737 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,(R Z7126 u94 94),(R u1 Z3 1)⟩,⟨Z690,Z4268,Z690,Z690⟩,⟨(R Z1444 u90 90),Z5081,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R Z2479 u44 44),Z6027,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨Z161,Z3575,Z7258,Z161⟩,⟨(R u26 Z875 26),(R Z4572 u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1812 u100 100),(R Z5273 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2697 u100 100),(R Z6619 u52 52),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3811,(R (R Z7520 u88 88) u94 94),(R u79 Z335 79)⟩,⟨Z1070,Z4755,Z1070,Z1070⟩,⟨Z2084,(R Z5394 u120 120),Z2084,Z2084⟩,⟨Z2965,Z6823,Z2965,Z2965⟩⟩,⟨⟨(R Z510 u90 90),Z4060,(R (R Z7702 u52 52) u94 94),(R Z510 u90 90)⟩,⟨Z1280,(R Z4901 u120 120),Z1280,Z1280⟩,⟨(R u108 Z2291 108),(R Z5772 u100 100),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3163 127),(R Z6985 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3401,Z7157,(R u65 Z29 65)⟩,⟨(R Z721 u94 94),Z4308,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u26 Z1507 26),Z5136,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2528 113),(R Z6127 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3642,(R (R Z7309 u88 88) u94 94),(R Z192 u100 100)⟩,⟨Z949,(R (R Z4620 u38 38) u102 102),Z949,Z949⟩,⟨Z1911,Z5297,Z1911,Z1911⟩,⟨(R u113 Z2744 113),Z6724,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z375,Z3862,(R (R Z7554 u52 52) u88 88),Z375⟩,⟨Z1088,Z4784,Z1088,Z1088⟩,⟨Z2134,Z5439,Z2134,Z2134⟩,⟨(R Z3015 u90 90),Z6855,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z562,(R Z4112 u120 120),(R Z7751 u52 52),Z562⟩,⟨(R u26 Z1299 26),Z4937,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2339,(R (R Z5797 u38 38) u102 102),Z2339,Z2339⟩,⟨Z3209,(R Z7034 u52 52),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,(R Z7202 u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z744 79),(R Z4432 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1659,(R Z5191 u120 120),Z1659,Z1659⟩,⟨(R u49 Z2549 49),Z6227,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3690,(R Z7385 u52 52),(R u65 Z237 65)⟩,⟨Z981,Z4688,Z981,Z981⟩,⟨Z2009,Z5323,Z2009,Z2009⟩,⟨(R Z2804 u102 102),(R Z6745 u52 52),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3886,Z7604,(R u1 Z411 1)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4809,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u108 Z2166 108),(R Z5507 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3071,Z6894,Z3071,Z3071⟩⟩,⟨⟨Z603,Z4164,(R Z7779 u52 52),Z603⟩,⟨Z1366,(R (R Z4982 u38 38) u102 102),Z1366,Z1366⟩,⟨Z2364,(R (R Z5813 u38 38) u102 102),Z2364,Z2364⟩,⟨(R u63 Z3241 63),(R Z7071 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3515,Z7231,(R u65 Z116 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4484,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5212 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),(R Z6483 u52 52),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z294,Z3739,(R Z7458 u52 52),Z294⟩,⟨(R Z1017 u88 88),Z4732,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2040,Z5361,Z2040,Z2040⟩,⟨(R Z2881 u52 52),Z6767,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z472,Z4020,Z7654,Z472⟩,⟨Z1183,(R (R Z4865 u100 100) u120 120),Z1183,Z1183⟩,⟨(R u108 Z2219 108),(R (R Z5678 u38 38) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3112,Z6939,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z646 79),(R Z4216 u100 100),Z7829,(R u79 Z646 79)⟩,⟨(R u26 Z1398 26),Z5031,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2398 u102 102),(R Z5863 u120 120),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3267 63),Z7101,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,Z7133,(R u1 Z12 1)⟩,⟨Z694,Z4284,Z694,Z694⟩,⟨Z1470,Z5087,Z1470,Z1470⟩,⟨(R u108 Z2497 108),Z6071,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z166,Z3591,(R Z7269 u52 52),Z166⟩,⟨Z906,(R Z4584 u100 100),Z906,Z906⟩,⟨Z1817,(R (R Z5277 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u49 Z2701 49),Z6667,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3827,(R Z7525 u88 88),(R u79 Z344 79)⟩,⟨Z1075,(R Z4765 u120 120),Z1075,Z1075⟩,⟨Z2108,Z5404,Z2108,Z2108⟩,⟨(R u26 Z2981 26),(R Z6832 u94 94),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4084 u100 100),(R Z7716 u94 94),(R u15 Z519 15)⟩,⟨(R Z1286 u90 90),Z4909,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2295,(R (R Z5783 u100 100) u120 120),Z2295,Z2295⟩,⟨Z3185,Z6994,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,Z7169,(R u65 Z34 65)⟩,⟨(R u15 Z728 15),Z4320,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u26 Z1517 26),(R (R Z5157 u38 38) u102 102),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2532 113),Z6147,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3652,Z7325,(R u1 Z200 1)⟩,⟨Z964,Z4636,Z964,Z964⟩,⟨(R Z1920 u102 102),(R Z5304 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2757,Z6731,Z2757,Z2757⟩⟩,⟨⟨Z383,Z3868,(R Z7562 u88 88),Z383⟩,⟨Z1092,(R (R Z4790 u38 38) u102 102),Z1092,Z1092⟩,⟨Z2143,Z5450,Z2143,Z2143⟩,⟨(R u63 Z3024 63),(R Z6866 u52 52),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z586,Z4120,(R Z7756 u52 52),Z586⟩,⟨(R u26 Z1303 26),(R (R Z4943 u38 38) u102 102),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2344,(R (R Z5801 u38 38) u102 102),Z2344,Z2344⟩,⟨Z3217,Z7041,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R (R Z7212 u52 52) u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z750 79),Z4448,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5196,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6339 u52 52),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z261,Z3701,(R (R Z7400 u88 88) u94 94),Z261⟩,⟨(R Z995 u52 52),(R Z4700 u120 120),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2019,Z5340,Z2019,Z2019⟩,⟨(R u63 Z2815 63),Z6749,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3982,(R Z7627 u52 52),(R u65 Z434 65)⟩,⟨Z1130,(R Z4828 u100 100),Z1130,Z1130⟩,⟨(R u108 Z2174 108),(R (R Z5619 u38 38) u102 102),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R (R Z3095 u44 44) u52 52),Z6905,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z607 108),Z4176,Z7786,(R u108 Z607 108)⟩,⟨Z1375,(R (R Z4993 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2375,Z5818,Z2375,Z2375⟩,⟨(R u127 Z3248 127),(R (R Z7084 u88 88) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3525,(R Z7238 u94 94),(R u65 Z127 65)⟩,⟨(R u79 Z791 79),Z4498,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1765,Z5220,Z1765,Z1765⟩,⟨(R u113 Z2623 113),Z6547,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3756,(R Z7486 u52 52),(R Z298 u102 102)⟩,⟨(R Z1021 u88 88),Z4736,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2050,(R Z5377 u100 100),Z2050,Z2050⟩,⟨(R u49 Z2920 49),(R (R Z6795 u88 88) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z481,Z4034,Z7671,Z481⟩,⟨Z1189,(R (R Z4870 u38 38) u102 102),Z1189,Z1189⟩,⟨(R u108 Z2269 108),Z5707,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3116 108),(R (R Z6948 u88 88) u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4228,(R Z7837 u52 52),(R u79 Z657 79)⟩,⟨(R u26 Z1408 26),Z5047,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5871,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),Z7108,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R Z7142 u52 52),(R u65 Z21 65)⟩,⟨Z704,Z4296,Z704,Z704⟩,⟨Z1493,Z5115,Z1493,Z1493⟩,⟨(R u49 Z2510 49),Z6095,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z178,Z3613,Z7277,Z178⟩,⟨(R Z914 u90 90),(R (R Z4600 u38 38) u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1831,(R (R Z5281 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u49 Z2719 49),(R Z6703 u52 52),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z356,Z3831,(R Z7532 u88 88),Z356⟩,⟨Z1079,Z4771,Z1079,Z1079⟩,⟨Z2113,Z5410,Z2113,Z2113⟩,⟨Z2994,(R Z6838 u94 94),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z543 79),Z4096,(R (R Z7730 u52 52) u94 94),(R u79 Z543 79)⟩,⟨(R u26 Z1291 26),Z4921,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2305,(R (R Z5789 u38 38) u102 102),Z2305,Z2305⟩,⟨Z3195,(R Z7006 u52 52),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3436,(R Z7185 u52 52),(R u1 Z38 1)⟩,⟨(R u15 Z734 15),Z4340,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5161 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),Z6167,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3663,(R (R Z7350 u52 52) u94 94),(R u1 Z213 1)⟩,⟨Z969,Z4652,Z969,Z969⟩,⟨Z1980,(R Z5310 u120 120),Z1980,Z1980⟩,⟨(R Z2778 u38 38),Z6735,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z394,Z3876,(R Z7566 u88 88),Z394⟩,⟨Z1096,Z4794,Z1096,Z1096⟩,⟨Z2153,(R (R Z5477 u38 38) u102 102),Z2153,Z2153⟩,⟨(R u127 Z3049 127),(R Z6871 u52 52),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4132,(R Z7766 u52 52),(R Z590 u44 44)⟩,⟨(R u26 Z1307 26),Z4948,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2349,(R (R Z5805 u38 38) u102 102),Z2349,Z2349⟩,⟨(R Z3227 u94 94),Z7046,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R Z7216 u94 94),(R u65 Z70 65)⟩,⟨(R u15 Z759 15),Z4456,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5201,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6387 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3716,(R Z7410 u88 88),(R Z273 u38 38)⟩,⟨Z1000,Z4716,Z1000,Z1000⟩,⟨Z2028,Z5346,Z2028,Z2028⟩,⟨(R u127 Z2849 127),(R Z6753 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3992,(R Z7641 u94 94),(R u65 Z446 65)⟩,⟨Z1155,Z4836,Z1155,Z1155⟩,⟨(R u108 Z2178 108),(R (R Z5624 u38 38) u102 102),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3100 108),Z6915,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z612,Z4184,(R Z7795 u52 52),Z612⟩,⟨(R Z1388 u95 95),(R Z5020 u100 100),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2381,Z5828,Z2381,Z2381⟩,⟨(R u127 Z3253 127),(R Z7091 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z139,Z3542,(R Z7244 u94 94),Z139⟩,⟨(R u49 (R u1 Z821 1) 49),Z4506,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1782,Z5245,Z1782,Z1782⟩,⟨(R u113 Z2634 113),Z6571,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3761,(R (R Z7498 u52 52) u88 88),(R u15 Z309 15)⟩,⟨Z1045,(R (R Z4742 u38 38) u102 102),Z1045,Z1045⟩,⟨(R Z2054 u38 38),(R (R Z5382 u38 38) u102 102),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z6803 u52 52) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z496,Z4042,Z7684,Z496⟩,⟨Z1198,(R (R Z4874 u38 38) u102 102),Z1198,Z1198⟩,⟨(R u108 Z2275 108),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3127 63),(R (R Z6956 u52 52) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,Z4240,(R Z7850 u52 52),Z669⟩,⟨(R u96 Z1425 96),(R Z5063 u100 100),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5963,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7117,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3394,Z7152,(R u65 Z25 65)⟩,⟨Z715,Z4300,Z715,Z715⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5128 u100 100),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2524 49),(R Z6115 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z188,Z3635,(R Z7290 u52 52),Z188⟩,⟨Z940,(R (R Z4608 u38 38) u102 102),Z940,Z940⟩,⟨(R Z1893 u38 38),Z5288,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2733 113),Z6714,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z366,Z3858,(R Z7548 u88 88),Z366⟩,⟨Z1083,Z4780,Z1083,Z1083⟩,⟨Z2122,(R Z5415 u120 120),Z2122,Z2122⟩,⟨Z3008,(R Z6845 u52 52),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z551 79),Z4104,(R Z7738 u52 52),(R u79 Z551 79)⟩,⟨(R u26 Z1295 26),(R (R Z4928 u38 38) u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2326,(R (R (R Z5793 u38 38) u102 102) u120 120),Z2326,Z2326⟩,⟨Z3200,Z7018,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,(R Z7191 u94 94),(R u1 Z42 1)⟩,⟨(R u15 Z739 15),(R Z4360 u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),Z5167,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨Z2541,Z6203,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z226 65),Z3683,Z7363,(R u65 Z226 65)⟩,⟨Z973,Z4672,Z973,Z973⟩,⟨Z2002,Z5315,Z2002,Z2002⟩,⟨(R (R Z2800 u102 102) u120 120),Z6740,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z403 u88 88),Z3881,(R (R Z7585 u52 52) u94 94),(R Z403 u88 88)⟩,⟨Z1121,Z4798,Z1121,Z1121⟩,⟨(R Z2159 u44 44),(R Z5503 u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3061 127),(R Z6882 u52 52),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4144,Z7770,(R u108 Z595 108)⟩,⟨Z1341,Z4953,Z1341,Z1341⟩,⟨Z2355,(R (R Z5809 u38 38) u102 102),Z2355,Z2355⟩,⟨(R u63 Z3235 63),Z7052,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R Z7224 u52 52),(R u1 Z91 1)⟩,⟨(R u15 Z765 15),Z4466,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1735 u38 38),(R Z5205 u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2577 113),(R Z6399 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z284,Z3722,(R (R Z7441 u52 52) u94 94),Z284⟩,⟨Z1010,(R Z4724 u120 120),Z1010,Z1010⟩,⟨Z2036,Z5351,Z2036,Z2036⟩,⟨Z2863,Z6760,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z452 65),Z4004,Z7646,(R u65 Z452 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4846 u120 120),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2212 u44 44),(R (R (R Z5663 u38 38) u100 100) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3108,(R Z6929 u52 52),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z630 15),Z4202,Z7817,(R u15 Z630 15)⟩,⟨(R Z1393 u95 95),(R (R Z5025 u38 38) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2390,(R Z5835 u120 120),Z2390,Z2390⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7096 u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨Z156,Z3564,Z7250,Z156⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1789,(R (R (R Z5268 u38 38) u100 100) u102 102),Z1789,Z1789⟩,⟨Z2688,(R Z6591 u52 52),Z2688,Z2688⟩⟩,⟨⟨(R u15 Z320 15),Z3765,(R Z7511 u88 88),(R u15 Z320 15)⟩,⟨Z1052,Z4749,Z1052,Z1052⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R (R Z5387 u38 38) u102 102) u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u113 Z2955 113),(R Z6818 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z506 u90 90),Z4050,(R Z7690 u94 94),(R Z506 u90 90)⟩,⟨(R u26 Z1236 26),Z4894,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2284 108),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3152 127),(R Z6971 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z680,Z4252,Z680,Z680⟩,⟨Z1429,(R Z5070 u120 120),Z1429,Z1429⟩,⟨Z2454,Z6015,Z2454,Z2454⟩,⟨Z3320,(R Z7121 u94 94),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,(R Z7127 u94 94),(R u1 Z4 1)⟩,⟨Z691,(R Z4274 u100 100),Z691,Z691⟩,⟨Z1447,Z5084,Z1447,Z1447⟩,⟨(R u108 Z2491 108),Z6031,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨Z162,Z3578,(R Z7262 u52 52),Z162⟩,⟨Z887,(R Z4574 u100 100),Z887,Z887⟩,⟨(R Z1813 u100 100),(R (R Z5274 u100 100) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6623,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3813,(R (R Z7521 u88 88) u94 94),(R u79 Z340 79)⟩,⟨Z1071,Z4756,Z1071,Z1071⟩,⟨Z2104,Z5395,Z2104,Z2104⟩,⟨(R u26 Z2972 26),(R Z6826 u52 52),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z511 u90 90),Z4064,(R Z7703 u94 94),(R Z511 u90 90)⟩,⟨(R Z1282 u90 90),(R Z4902 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z5773 u100 100),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3164 127),(R (R Z6989 u52 52) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3405,Z7159,(R u65 Z30 65)⟩,⟨(R Z722 u94 94),Z4310,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1508,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1508,Z1508⟩,⟨(R u113 Z2529 113),Z6131,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3644,(R Z7313 u88 88),(R Z193 u100 100)⟩,⟨Z950,Z4624,Z950,Z950⟩,⟨Z1912,Z5299,Z1912,Z1912⟩,⟨(R u113 Z2745 113),Z6727,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z377,Z3863,(R Z7555 u88 88),Z377⟩,⟨Z1089,Z4786,Z1089,Z1089⟩,⟨Z2136,(R Z5440 u120 120),Z2136,Z2136⟩,⟨(R Z3016 u90 90),(R Z6860 u52 52),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z565,Z4114,Z7752,Z565⟩,⟨(R u26 Z1300 26),Z4939,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2341,(R (R Z5798 u38 38) u102 102),Z2341,Z2341⟩,⟨Z3211,(R Z7035 u52 52),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,(R Z7203 u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z746 79),(R (R Z4436 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5192,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),Z6231,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3691,(R Z7392 u52 52),(R u65 Z238 65)⟩,⟨Z982,Z4692,Z982,Z982⟩,⟨Z2010,(R Z5324 u120 120),Z2010,Z2010⟩,⟨(R (R Z2805 u102 102) u120 120),Z6746,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3976,Z7614,(R u1 Z415 1)⟩,⟨(R Z1127 u94 94),(R Z4810 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2169,(R (R Z5589 u38 38) u102 102),Z2169,Z2169⟩,⟨(R (R Z3092 u44 44) u52 52),Z6900,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z604 108),Z4168,Z7781,(R u108 Z604 108)⟩,⟨Z1369,Z4986,Z1369,Z1369⟩,⟨Z2367,(R (R (R Z5814 u38 38) u102 102) u120 120),Z2367,Z2367⟩,⟨(R u63 Z3242 63),Z7081,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,(R Z7235 u52 52),(R u65 Z117 65)⟩,⟨(R u79 Z788 79),Z4488,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5213 u38 38) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2619 u52 52),Z6491,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R Z295 u102 102),Z3745,(R Z7465 u52 52),(R Z295 u102 102)⟩,⟨(R Z1018 u88 88),Z4733,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2047,(R (R (R Z5373 u38 38) u100 100) u102 102),Z2047,Z2047⟩,⟨Z2883,(R Z6768 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u26 Z473 26),Z4024,(R Z7657 u52 52),(R u26 Z473 26)⟩,⟨Z1185,(R Z4866 u100 100),Z1185,Z1185⟩,⟨(R u108 Z2223 108),(R (R Z5679 u38 38) u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3113 108),(R Z6943 u52 52),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4218 u38 38) u102 102),(R Z7830 u52 52),(R u79 Z647 79)⟩,⟨Z1402,(R Z5033 u120 120),Z1402,Z1402⟩,⟨(R Z2399 u102 102),Z5864,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3269 63),(R Z7104 u52 52),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R Z7134 u52 52),(R u1 Z18 1)⟩,⟨Z695,Z4290,Z695,Z695⟩,⟨Z1471,(R (R Z5093 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u108 Z2498 108),Z6079,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z167,Z3593,Z7274,Z167⟩,⟨(R Z911 u90 90),(R Z4588 u100 100),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1819,(R (R Z5278 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u49 Z2705 49),Z6671,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3828,(R Z7527 u88 88),(R u79 Z346 79)⟩,⟨Z1076,Z4766,Z1076,Z1076⟩,⟨Z2109,(R Z5405 u120 120),Z2109,Z2109⟩,⟨(R u26 Z2984 26),(R Z6835 u94 94),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4086 u38 38) u102 102),(R Z7717 u94 94),(R u15 Z531 15)⟩,⟨Z1287,(R (R Z4912 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2300,(R Z5785 u100 100),Z2300,Z2300⟩,⟨Z3188,(R Z6998 u52 52),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z35,Z3432,(R Z7171 u52 52),Z35⟩,⟨(R u15 Z730 15),(R Z4332 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u26 Z1518 26),(R (R Z5158 u38 38) u102 102),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2533 113),Z6155,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3656,(R Z7329 u52 52),(R u1 Z201 1)⟩,⟨Z965,(R Z4640 u120 120),Z965,Z965⟩,⟨(R Z1922 u102 102),(R Z5307 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2768,Z6732,Z2768,Z2768⟩⟩,⟨⟨Z386,Z3873,(R Z7563 u88 88),Z386⟩,⟨Z1093,Z4791,Z1093,Z1093⟩,⟨Z2144,(R (R (R Z5464 u38 38) u100 100) u102 102),Z2144,Z2144⟩,⟨(R u63 Z3025 63),Z6867,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4124,Z7758,(R Z587 u44 44)⟩,⟨(R u26 Z1304 26),Z4944,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2345,(R (R Z5802 u38 38) u102 102),Z2345,Z2345⟩,⟨Z3224,(R Z7042 u94 94),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,(R Z7213 u88 88),(R u65 Z67 65)⟩,⟨(R u79 Z751 79),Z4450,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5198 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z6343,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3703,(R Z7404 u88 88),(R Z270 u38 38)⟩,⟨(R Z996 u52 52),Z4704,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z2024,(R Z5342 u100 100),Z2024,Z2024⟩,⟨(R u63 Z2826 63),(R Z6750 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3984,(R Z7631 u52 52),(R u65 Z437 65)⟩,⟨Z1135,(R (R Z4829 u38 38) u102 102),Z1135,Z1135⟩,⟨(R u108 Z2175 108),(R (R Z5621 u38 38) u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6906 u94 94),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4178 u120 120),(R Z7791 u52 52),(R u108 Z609 108)⟩,⟨Z1376,Z5001,Z1376,Z1376⟩,⟨Z2377,Z5819,Z2377,Z2377⟩,⟨(R u127 Z3249 127),(R Z7085 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,(R Z7239 u94 94),(R u65 Z128 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4500,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1770,Z5221,Z1770,Z1770⟩,⟨(R u113 Z2624 113),Z6555,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3758,(R Z7487 u52 52),(R Z299 u102 102)⟩,⟨(R Z1022 u88 88),Z4738,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2051 u38 38),(R Z5378 u100 100),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6796 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z486,Z4036,Z7672,Z486⟩,⟨Z1192,(R (R Z4871 u38 38) u102 102),Z1192,Z1192⟩,⟨(R u108 Z2271 108),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3117 108),(R Z6949 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4232,Z7839,(R u79 Z658 79)⟩,⟨(R u26 Z1409 26),(R Z5051 u120 120),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5955,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),Z7111,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z7144,(R u65 Z22 65)⟩,⟨Z706,Z4297,Z706,Z706⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5118 u38 38) u102 102),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2514 49),Z6099,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z179,Z3620,Z7282,Z179⟩,⟨(R Z915 u90 90),(R (R Z4602 u38 38) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R (R Z5282 u38 38) u102 102) u120 120),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u113 Z2727 113),(R Z6707 u52 52),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z359,Z3832,(R (R Z7536 u52 52) u88 88),Z359⟩,⟨Z1080,Z4772,Z1080,Z1080⟩,⟨Z2115,(R Z5412 u120 120),Z2115,Z2115⟩,⟨Z2997,Z6841,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z544 79),Z4098,(R (R Z7731 u52 52) u94 94),(R u79 Z544 79)⟩,⟨(R u26 Z1292 26),Z4922,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2312,(R (R Z5790 u38 38) u102 102),Z2312,Z2312⟩,⟨Z3196,Z7007,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,Z7187,(R u1 Z39 1)⟩,⟨(R u15 Z735 15),Z4344,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5162 u38 38) u102 102) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6179 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z218,Z3665,(R Z7351 u94 94),Z218⟩,⟨Z970,Z4660,Z970,Z970⟩,⟨Z1989,(R Z5311 u120 120),Z1989,Z1989⟩,⟨(R Z2779 u38 38),Z6736,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z397,Z3878,(R Z7567 u94 94),Z397⟩,⟨Z1108,Z4795,Z1108,Z1108⟩,⟨Z2154,(R (R (R Z5478 u38 38) u102 102) u120 120),Z2154,Z2154⟩,⟨(R u127 Z3050 127),Z6873,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4138,(R Z7767 u52 52),(R Z591 u44 44)⟩,⟨(R u26 Z1308 26),(R Z4949 u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2351,(R (R Z5806 u38 38) u102 102),Z2351,Z2351⟩,⟨(R Z3228 u94 94),Z7049,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,Z7217,(R u65 Z71 65)⟩,⟨(R u15 Z760 15),(R Z4458 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1712,Z5202,Z1712,Z1712⟩,⟨(R u113 Z2574 113),(R (R Z6389 u52 52) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z275,Z3718,(R Z7412 u94 94),Z275⟩,⟨Z1004,Z4718,Z1004,Z1004⟩,⟨Z2029,Z5348,Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z6755,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3998,(R Z7642 u94 94),(R u65 Z447 65)⟩,⟨Z1167,Z4837,Z1167,Z1167⟩,⟨Z2182,Z5643,Z2182,Z2182⟩,⟨Z3101,Z6916,Z3101,Z3101⟩⟩,⟨⟨Z618,Z4188,(R Z7800 u52 52),Z618⟩,⟨(R Z1389 u95 95),(R (R Z5022 u38 38) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2384,Z5830,Z2384,Z2384⟩,⟨(R u127 Z3254 127),(R (R Z7092 u52 52) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z141,Z3545,(R (R Z7245 u52 52) u94 94),Z141⟩,⟨(R u49 (R u1 Z827 1) 49),Z4508,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1783,(R (R Z5249 u38 38) u102 102),Z1783,Z1783⟩,⟨(R u113 Z2635 113),Z6577,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3762,(R Z7500 u88 88),(R u15 Z314 15)⟩,⟨Z1046,Z4743,Z1046,Z1046⟩,⟨Z2065,(R (R Z5383 u38 38) u102 102),Z2065,Z2065⟩,⟨(R u113 Z2946 113),(R Z6807 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z498,Z4044,(R Z7685 u52 52),Z498⟩,⟨Z1201,(R (R Z4875 u38 38) u102 102),Z1201,Z1201⟩,⟨(R u108 Z2278 108),(R (R (R Z5757 u38 38) u100 100) u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3128 63),(R Z6957 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,(R Z4242 u120 120),Z7851,Z671⟩,⟨(R u96 Z1426 96),(R (R Z5064 u38 38) u102 102),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5995,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7118 u94 94),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3395,Z7154,(R u65 Z26 65)⟩,⟨(R Z718 u94 94),(R Z4302 u120 120),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1499 u95 95),(R (R Z5129 u38 38) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2525 113),Z6119,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3637,(R Z7291 u52 52),(R Z189 u100 100)⟩,⟨Z941,(R (R (R Z4610 u38 38) u102 102) u120 120),Z941,Z941⟩,⟨(R Z1894 u38 38),(R Z5289 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2738 113),(R Z6717 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z369,Z3859,(R (R Z7549 u52 52) u88 88),Z369⟩,⟨Z1085,(R Z4781 u120 120),Z1085,Z1085⟩,⟨Z2125,(R Z5416 u120 120),Z2125,Z2125⟩,⟨Z3012,Z6847,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z555 79),Z4106,Z7740,(R u79 Z555 79)⟩,⟨(R u26 Z1296 26),Z4933,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2327,(R (R Z5794 u38 38) u102 102),Z2327,Z2327⟩,⟨Z3201,(R Z7019 u52 52),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,Z7195,(R u1 Z43 1)⟩,⟨(R u15 Z741 15),Z4364,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5187 u120 120),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u49 Z2546 49),Z6211,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3684,(R Z7374 u52 52),(R u65 Z227 65)⟩,⟨Z975,Z4676,Z975,Z975⟩,⟨Z2004,(R Z5317 u100 100),Z2004,Z2004⟩,⟨(R Z2801 u120 120),Z6741,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z404 u88 88),Z3883,(R Z7586 u94 94),(R Z404 u88 88)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4800,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u108 Z2163 108),Z5504,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3062 127),Z6884,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4152 u100 100),Z7775,(R u108 Z600 108)⟩,⟨Z1343,(R (R Z4957 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2358,(R (R Z5810 u38 38) u102 102),Z2358,Z2358⟩,⟨(R u63 Z3237 63),(R Z7057 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3501,Z7225,(R u1 Z92 1)⟩,⟨(R u15 Z767 15),Z4468,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1736,Z5206,Z1736,Z1736⟩,⟨Z2593,(R Z6439 u52 52),Z2593,Z2593⟩⟩,⟨⟨Z285,Z3724,(R Z7442 u94 94),Z285⟩,⟨Z1011,(R Z4726 u120 120),Z1011,Z1011⟩,⟨Z2037,(R (R Z5354 u38 38) u102 102),Z2037,Z2037⟩,⟨Z2874,(R Z6761 u52 52),Z2874,Z2874⟩⟩,⟨⟨Z455,(R Z4012 u100 100),(R Z7649 u52 52),Z455⟩,⟨(R (R Z1177 u88 88) u95 95),Z4847,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2214 u44 44),(R Z5671 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3109 108),Z6930,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4204,Z7819,(R u15 Z634 15)⟩,⟨Z1394,(R (R (R Z5026 u38 38) u102 102) u120 120),Z1394,Z1394⟩,⟨Z2393,Z5843,Z2393,Z2393⟩,⟨Z3264,Z7097,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z158,Z3566,(R Z7254 u52 52),Z158⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4560 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,(R Z5269 u100 100),Z1808,Z1808⟩,⟨(R (R Z2694 u100 100) u120 120),Z6595,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,(R (R Z7515 u88 88) u94 94),(R u79 Z328 79)⟩,⟨Z1053,Z4750,Z1053,Z1053⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5388 u38 38) u102 102),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u113 Z2956 113),Z6819,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z507,Z4052,(R (R Z7694 u52 52) u94 94),Z507⟩,⟨(R u26 Z1238 26),(R Z4898 u120 120),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u108 Z2287 108),(R Z5762 u100 100),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3153 127),Z6980,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z685,Z4262,Z685,Z685⟩,⟨(R u96 Z1437 96),Z5075,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R Z2475 u44 44),(R Z6019 u52 52),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3321,(R Z7122 u94 94),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,Z7130,(R u1 Z5 1)⟩,⟨Z692,(R (R Z4278 u38 38) u102 102),Z692,Z692⟩,⟨Z1468,(R Z5085 u120 120),Z1468,Z1468⟩,⟨(R u108 Z2492 108),Z6035,(R u108 Z2492 108),(R u108 Z2492 108)⟩⟩,⟨⟨Z164,Z3579,Z7263,Z164⟩,⟨Z902,(R Z4576 u100 100),Z902,Z902⟩,⟨(R Z1814 u100 100),(R Z5275 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6659,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z341 79),Z3823,(R Z7522 u88 88),(R u79 Z341 79)⟩,⟨Z1072,(R (R Z4759 u38 38) u102 102),Z1072,Z1072⟩,⟨Z2105,Z5399,Z2105,Z2105⟩,⟨Z2977,(R Z6829 u94 94),Z2977,Z2977⟩⟩,⟨⟨Z512,Z4072,(R Z7714 u94 94),Z512⟩,⟨(R Z1283 u90 90),Z4903,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z5777 u100 100),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3166 127),(R Z6990 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3408,Z7162,(R u65 Z31 65)⟩,⟨(R Z723 u94 94),Z4312,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1509,(R Z5153 u100 100),Z1509,Z1509⟩,⟨(R u113 Z2530 113),Z6135,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z194,Z3645,(R (R Z7317 u52 52) u88 88),Z194⟩,⟨Z960,Z4628,Z960,Z960⟩,⟨(R Z1918 u102 102),(R Z5300 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2753,(R Z6728 u52 52),Z2753,Z2753⟩⟩,⟨⟨Z378,Z3864,(R Z7556 u88 88),Z378⟩,⟨Z1090,Z4787,Z1090,Z1090⟩,⟨Z2141,Z5441,Z2141,Z2141⟩,⟨(R Z3017 u90 90),Z6862,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z573,Z4116,Z7753,Z573⟩,⟨(R u26 Z1301 26),Z4940,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2342,(R (R (R Z5799 u38 38) u102 102) u120 120),Z2342,Z2342⟩,⟨Z3214,(R Z7039 u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3462,(R (R Z7204 u88 88) u94 94),(R u65 Z64 65)⟩,⟨(R u79 Z747 79),Z4440,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5193,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),Z6291,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3696,(R Z7395 u52 52),(R u65 Z239 65)⟩,⟨Z984,Z4696,Z984,Z984⟩,⟨Z2015,Z5325,Z2015,Z2015⟩,⟨Z2806,Z6747,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z426 1),Z3978,Z7617,(R u1 Z426 1)⟩,⟨(R (R Z1128 u88 88) u94 94),Z4811,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2172,(R (R (R Z5608 u38 38) u100 100) u102 102),Z2172,Z2172⟩,⟨(R Z3093 u52 52),Z6902,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z605,Z4172,Z7783,Z605⟩,⟨Z1370,(R Z4988 u120 120),Z1370,Z1370⟩,⟨(R Z2369 u38 38),(R (R (R Z5815 u38 38) u102 102) u120 120),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3244 63),(R Z7082 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3521,Z7236,(R u65 Z118 65)⟩,⟨(R u79 Z789 79),Z4492,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1762 u100 100),Z5218,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6495 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3746,(R Z7471 u52 52),(R Z296 u102 102)⟩,⟨(R Z1019 u88 88),Z4734,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2048,(R Z5374 u100 100),Z2048,Z2048⟩,⟨(R Z2884 u52 52),(R Z6776 u52 52),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u26 Z475 26),Z4028,Z7669,(R u26 Z475 26)⟩,⟨Z1186,(R (R Z4868 u38 38) u102 102),Z1186,Z1186⟩,⟨(R u108 Z2224 108),Z5700,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3114 108),Z6944,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4220 u38 38) u102 102),(R Z7831 u52 52),(R u79 Z648 79)⟩,⟨Z1403,Z5038,Z1403,Z1403⟩,⟨(R Z2400 u102 102),(R Z5869 u120 120),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3270 63),Z7106,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,Z7136,(R u65 Z19 65)⟩,⟨Z697,Z4292,Z697,Z697⟩,⟨Z1490,(R Z5099 u120 120),Z1490,Z1490⟩,⟨Z2504,Z6087,Z2504,Z2504⟩⟩,⟨⟨Z172,Z3595,(R Z7275 u52 52),Z172⟩,⟨(R Z912 u90 90),(R (R Z4592 u38 38) u102 102),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1822,(R (R Z5279 u38 38) u102 102),Z1822,Z1822⟩,⟨(R u49 Z2706 49),(R Z6691 u52 52),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z349,Z3829,(R (R Z7528 u52 52) u88 88),Z349⟩,⟨Z1077,Z4768,Z1077,Z1077⟩,⟨Z2110,Z5406,Z2110,Z2110⟩,⟨Z2986,(R (R Z6836 u52 52) u94 94),Z2986,Z2986⟩⟩,⟨⟨Z536,(R (R Z4088 u38 38) u102 102),(R (R Z7727 u52 52) u94 94),Z536⟩,⟨(R u26 Z1289 26),(R Z4918 u120 120),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2302,(R (R Z5786 u100 100) u120 120),Z2302,Z2302⟩,⟨Z3192,Z6999,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3433,Z7172,(R u1 Z36 1)⟩,⟨(R u15 Z731 15),(R (R Z4334 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u26 Z1519 26),(R (R Z5159 u38 38) u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2534 113),(R Z6159 u52 52),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3658,Z7331,(R u1 Z211 1)⟩,⟨Z966,Z4644,Z966,Z966⟩,⟨Z1977,Z5308,Z1977,Z1977⟩,⟨(R Z2776 u38 38),Z6733,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z390,Z3874,(R (R Z7564 u52 52) u88 88),Z390⟩,⟨Z1094,Z4792,Z1094,Z1094⟩,⟨Z2145,(R (R Z5470 u100 100) u120 120),Z2145,Z2145⟩,⟨(R u63 Z3037 63),Z6868,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4126,(R Z7763 u52 52),(R Z588 u44 44)⟩,⟨(R u26 Z1305 26),Z4946,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2347,(R (R Z5803 u38 38) u102 102),Z2347,Z2347⟩,⟨(R Z3225 u94 94),Z7043,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R Z7214 u88 88),(R u65 Z68 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4452,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5199 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2571 113),Z6347,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3704,(R (R Z7408 u52 52) u88 88),(R Z271 u38 38)⟩,⟨Z998,Z4708,Z998,Z998⟩,⟨Z2025,(R (R Z5343 u38 38) u102 102),Z2025,Z2025⟩,⟨(R u127 Z2846 127),Z6751,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3986,(R Z7639 u94 94),(R u65 Z440 65)⟩,⟨Z1153,Z4834,Z1153,Z1153⟩,⟨(R u108 Z2176 108),(R (R (R Z5622 u38 38) u102 102) u120 120),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R Z3097 u44 44) u52 52),Z6910,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4180 u120 120),Z7793,(R u108 Z610 108)⟩,⟨Z1381,(R (R (R Z5012 u38 38) u100 100) u102 102),Z1381,Z1381⟩,⟨Z2378,Z5823,Z2378,Z2378⟩,⟨(R u127 Z3250 127),(R Z7088 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3539,(R Z7240 u94 94),(R u65 Z129 65)⟩,⟨(R u79 Z793 79),(R Z4502 u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1771,(R (R Z5238 u38 38) u102 102),Z1771,Z1771⟩,⟨(R u113 Z2632 113),(R Z6559 u52 52),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z300,Z3759,(R (R Z7490 u88 88) u94 94),Z300⟩,⟨Z1023,Z4739,Z1023,Z1023⟩,⟨(R Z2052 u38 38),(R (R Z5379 u100 100) u120 120),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u49 Z2932 49),(R Z6797 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z489,(R Z4038 u120 120),Z7677,Z489⟩,⟨Z1194,(R (R Z4872 u38 38) u102 102),Z1194,Z1194⟩,⟨(R u108 Z2272 108),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3119,(R Z6952 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z659 79),Z4236,(R Z7841 u52 52),(R u79 Z659 79)⟩,⟨(R u26 Z1410 26),(R Z5054 u120 120),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5959,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7112,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,Z7146,(R u65 Z23 65)⟩,⟨Z708,Z4298,Z708,Z708⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5124 u120 120),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2515 49),Z6103,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z181,Z3632,(R Z7287 u52 52),Z181⟩,⟨Z917,(R (R Z4604 u38 38) u102 102),Z917,Z917⟩,⟨Z1871,(R (R Z5283 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z6711,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z363,Z3847,(R (R Z7543 u52 52) u88 88),Z363⟩,⟨Z1081,(R Z4774 u100 100),Z1081,Z1081⟩,⟨Z2116,Z5413,Z2116,Z2116⟩,⟨Z3002,Z6842,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z545 79),Z4100,(R Z7732 u94 94),(R u79 Z545 79)⟩,⟨(R u26 Z1293 26),Z4924,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2315,(R (R Z5791 u38 38) u102 102),Z2315,Z2315⟩,⟨Z3197,(R Z7013 u52 52),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3439,(R Z7188 u88 88),(R u1 Z40 1)⟩,⟨(R u15 Z736 15),Z4348,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5163 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),Z6195,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3670,(R Z7352 u94 94),(R u65 Z221 65)⟩,⟨Z971,(R Z4664 u120 120),Z971,Z971⟩,⟨Z1990,Z5312,Z1990,Z1990⟩,⟨Z2788,(R Z6737 u94 94),Z2788,Z2788⟩⟩,⟨⟨(R Z400 u88 88),Z3879,Z7577,(R Z400 u88 88)⟩,⟨Z1109,(R Z4796 u120 120),Z1109,Z1109⟩,⟨Z2155,(R (R Z5479 u38 38) u102 102),Z2155,Z2155⟩,⟨(R u127 Z3051 127),(R Z6878 u52 52),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z593,Z4140,Z7768,Z593⟩,⟨(R u26 Z1309 26),Z4950,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2352,(R (R Z5807 u38 38) u102 102),Z2352,Z2352⟩,⟨(R Z3229 u94 94),(R Z7050 u52 52),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z7218,Z88⟩,⟨(R u15 Z762 15),(R Z4460 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1733 u38 38),Z5203,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2575 113),(R (R Z6391 u52 52) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z276,Z3719,(R Z7423 u94 94),Z276⟩,⟨Z1005,Z4720,Z1005,Z1005⟩,⟨Z2030,(R Z5349 u120 120),Z2030,Z2030⟩,⟨(R u127 Z2852 127),Z6756,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4000,Z7643,(R u65 Z449 65)⟩,⟨Z1168,(R (R Z4840 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2187,Z5649,Z2187,Z2187⟩,⟨(R u108 Z3105 108),(R Z6921 u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4190,(R Z7815 u52 52),(R u15 Z621 15)⟩,⟨(R Z1390 u95 95),(R (R Z5023 u38 38) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2386,Z5833,Z2386,Z2386⟩,⟨(R u127 Z3257 127),(R Z7093 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z146,Z3547,(R Z7246 u94 94),Z146⟩,⟨(R u49 (R u1 Z830 1) 49),Z4510,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1787,Z5254,Z1787,Z1787⟩,⟨(R u113 Z2636 113),Z6579,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3763,(R Z7505 u88 88),(R u15 Z315 15)⟩,⟨Z1048,Z4747,Z1048,Z1048⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z5384 u38 38) u102 102),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2947 113),(R Z6815 u52 52),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z500,Z4046,Z7687,Z500⟩,⟨(R Z1203 u32 32),(R Z4880 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2280 108),(R (R (R (R Z5758 u38 38) u100 100) u102 102) u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3140 63),Z6964,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z676,(R Z4244 u120 120),Z676,Z676⟩,⟨(R u96 Z1427 96),Z5066,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5999,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R Z7119 u94 94),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3397,(R Z7155 u52 52),(R u65 Z27 65)⟩,⟨Z719,(R Z4304 u120 120),Z719,Z719⟩,⟨(R u26 Z1505 26),Z5134,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2526 113),Z6123,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3639,Z7292,(R Z190 u100 100)⟩,⟨Z943,(R (R (R Z4612 u38 38) u102 102) u120 120),Z943,Z943⟩,⟨(R Z1896 u38 38),Z5294,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6720 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z370,Z3860,(R Z7550 u88 88),Z370⟩,⟨Z1086,Z4782,Z1086,Z1086⟩,⟨Z2130,Z5417,Z2130,Z2130⟩,⟨(R Z3013 u90 90),Z6850,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4108,Z7747,(R u79 Z556 79)⟩,⟨(R u26 Z1297 26),(R Z4934 u120 120),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2329,(R (R Z5795 u38 38) u102 102),Z2329,Z2329⟩,⟨Z3203,Z7020,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3454,(R Z7199 u52 52),(R u1 Z44 1)⟩,⟨(R u79 Z742 79),Z4422,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z5189,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2547 49),Z6219,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3686,(R Z7380 u52 52),(R u65 Z232 65)⟩,⟨Z976,Z4680,Z976,Z976⟩,⟨Z2006,(R (R Z5318 u38 38) u102 102),Z2006,Z2006⟩,⟨(R (R Z2802 u102 102) u120 120),Z6742,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R Z405 u88 88),Z3884,(R Z7587 u94 94),(R Z405 u88 88)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z4803 u100 100),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u108 Z2164 108),Z5505,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3063 127),(R Z6887 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4156 u38 38) u102 102),Z7776,(R u108 Z601 108)⟩,⟨Z1362,(R Z4963 u120 120),Z1362,Z1362⟩,⟨Z2360,(R (R (R Z5811 u38 38) u102 102) u120 120),Z2360,Z2360⟩,⟨(R u63 Z3238 63),(R Z7065 u52 52),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,Z7226,(R u1 Z104 1)⟩,⟨(R u79 Z785 79),(R Z4476 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1737 u38 38),Z5207,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,Z6447,Z2594,Z2594⟩⟩,⟨⟨Z287,Z3733,(R Z7443 u94 94),Z287⟩,⟨Z1012,(R Z4728 u120 120),Z1012,Z1012⟩,⟨Z2038,Z5359,Z2038,Z2038⟩,⟨Z2875,Z6762,Z2875,Z2875⟩⟩,⟨⟨Z459,(R (R Z4014 u38 38) u102 102),Z7651,Z459⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R (R Z4859 u38 38) u100 100) u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2217 108),(R (R Z5676 u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3110,(R Z6932 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z643,Z4208,(R Z7820 u52 52),Z643⟩,⟨(R u26 Z1396 26),(R (R Z5027 u38 38) u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2395 u102 102),Z5853,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3265 63),Z7098,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z159,Z3572,Z7255,Z159⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4564 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1809,(R Z5270 u100 100),Z1809,Z1809⟩,⟨(R Z2695 u120 120),Z6599,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u79 Z331 79),Z3787,(R (R Z7518 u88 88) u94 94),(R u79 Z331 79)⟩,⟨Z1057,Z4751,Z1057,Z1057⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z5389 u38 38) u102 102),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2958 113),Z6820,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z508 u90 90),Z4056,(R Z7695 u94 94),(R Z508 u90 90)⟩,⟨Z1273,Z4899,Z1273,Z1273⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5766 u100 100),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3154 127),(R Z6982 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,Z4264,Z688,Z688⟩,⟨(R u96 Z1438 96),(R Z5078 u100 100),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2477 u44 44),Z6023,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3324,(R Z7124 u94 94),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3352,Z7131,(R u1 Z8 1)⟩,⟨Z693,(R (R Z4280 u38 38) u102 102),Z693,Z693⟩,⟨Z1469,Z5086,Z1469,Z1469⟩,⟨(R u108 Z2493 108),Z6067,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨Z165,Z3589,Z7264,Z165⟩,⟨Z903,(R (R Z4580 u100 100) u120 120),Z903,Z903⟩,⟨(R Z1815 u100 100),(R Z5276 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2700,(R Z6663 u52 52),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z343 79),Z3826,(R Z7524 u88 88),(R u79 Z343 79)⟩,⟨Z1074,Z4764,Z1074,Z1074⟩,⟨Z2107,(R Z5400 u120 120),Z2107,Z2107⟩,⟨(R u26 Z2978 26),(R Z6830 u94 94),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z518 15),Z4076,(R (R Z7715 u52 52) u94 94),(R u15 Z518 15)⟩,⟨(R Z1285 u90 90),Z4905,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z5779 u100 100),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3177,(R Z6991 u94 94),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3420,(R Z7167 u52 52),(R u65 Z32 65)⟩,⟨(R u15 Z727 15),Z4318,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1510,(R Z5156 u100 100),Z1510,Z1510⟩,⟨(R u113 Z2531 113),Z6139,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3649,(R Z7321 u94 94),(R u1 Z195 1)⟩,⟨Z961,Z4632,Z961,Z961⟩,⟨(R Z1919 u102 102),Z5303,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2755,Z6729,Z2755,Z2755⟩⟩,⟨⟨Z380,Z3866,(R (R Z7561 u52 52) u88 88),Z380⟩,⟨Z1091,(R Z4789 u100 100),Z1091,Z1091⟩,⟨Z2142,(R (R Z5445 u38 38) u102 102),Z2142,Z2142⟩,⟨Z3018,Z6865,Z3018,Z3018⟩⟩,⟨⟨Z579,Z4118,Z7755,Z579⟩,⟨(R u26 Z1302 26),(R Z4942 u100 100),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2343,(R (R Z5800 u38 38) u102 102),Z2343,Z2343⟩,⟨Z3215,Z7040,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3463,(R Z7208 u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z748 79),Z4444,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5195,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2568 113),Z6319,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z247,Z3697,(R Z7396 u52 52),Z247⟩,⟨Z987,(R Z4698 u120 120),Z987,Z987⟩,⟨Z2016,Z5326,Z2016,Z2016⟩,⟨(R u63 Z2814 63),Z6748,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z429,Z3980,Z7622,Z429⟩,⟨Z1129,Z4812,Z1129,Z1129⟩,⟨(R u108 Z2173 108),(R Z5616 u100 100),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3094 u44 44),(R Z6903 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z606 108),Z4174,(R Z7784 u52 52),(R u108 Z606 108)⟩,⟨Z1371,Z4989,Z1371,Z1371⟩,⟨(R Z2370 u38 38),(R (R Z5816 u38 38) u102 102),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3247 63),(R Z7083 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,Z7237,(R u65 Z126 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4496,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1763 u102 102),(R Z5219 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2622 113),(R Z6531 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3747,Z7472,(R Z297 u102 102)⟩,⟨Z1020,Z4735,Z1020,Z1020⟩,⟨Z2049,(R Z5375 u100 100),Z2049,Z2049⟩,⟨Z2912,(R Z6790 u52 52),Z2912,Z2912⟩⟩,⟨⟨(R u26 Z478 26),Z4032,(R Z7670 u52 52),(R u26 Z478 26)⟩,⟨Z1188,(R (R Z4869 u38 38) u102 102),Z1188,Z1188⟩,⟨Z2241,Z5704,Z2241,Z2241⟩,⟨Z3115,(R Z6946 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z656 79),Z4224,Z7832,(R u79 Z656 79)⟩,⟨Z1404,(R Z5044 u120 120),Z1404,Z1404⟩,⟨Z2401,(R Z5870 u120 120),Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R Z7107 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3365,Z7139,(R u65 Z20 65)⟩,⟨Z702,Z4294,Z702,Z702⟩,⟨Z1492,Z5100,Z1492,Z1492⟩,⟨(R u49 Z2509 49),(R Z6091 u52 52),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z173,Z3596,Z7276,Z173⟩,⟨Z913,(R (R Z4596 u38 38) u102 102),Z913,Z913⟩,⟨Z1825,(R (R Z5280 u38 38) u102 102),Z1825,Z1825⟩,⟨(R u49 Z2707 49),Z6699,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z353,Z3830,(R Z7530 u88 88),Z353⟩,⟨Z1078,Z4769,Z1078,Z1078⟩,⟨Z2112,Z5408,Z2112,Z2112⟩,⟨Z2992,(R Z6837 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z539 79),Z4092,(R Z7729 u94 94),(R u79 Z539 79)⟩,⟨(R u26 Z1290 26),Z4920,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2303,(R Z5788 u100 100),Z2303,Z2303⟩,⟨Z3194,Z7002,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,(R Z7177 u94 94),(R u1 Z37 1)⟩,⟨(R u15 Z732 15),(R (R Z4336 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1520,(R (R Z5160 u38 38) u102 102),Z1520,Z1520⟩,⟨(R u113 Z2535 113),Z6163,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3661,(R Z7340 u52 52),(R u1 Z212 1)⟩,⟨Z967,Z4648,Z967,Z967⟩,⟨Z1978,Z5309,Z1978,Z1978⟩,⟨(R Z2777 u38 38),(R Z6734 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z392,Z3875,(R (R Z7565 u52 52) u88 88),Z392⟩,⟨Z1095,Z4793,Z1095,Z1095⟩,⟨Z2146,(R (R Z5475 u38 38) u102 102),Z2146,Z2146⟩,⟨(R u127 Z3045 127),Z6870,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4128,Z7765,(R Z589 u44 44)⟩,⟨(R u26 Z1306 26),Z4947,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2348,(R (R (R Z5804 u38 38) u102 102) u120 120),Z2348,Z2348⟩,⟨(R Z3226 u94 94),Z7044,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,Z7215,(R u65 Z69 65)⟩,⟨Z758,Z4454,Z758,Z758⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5200,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),(R Z6379 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3710,(R Z7409 u88 88),(R Z272 u38 38)⟩,⟨Z999,(R Z4712 u120 120),Z999,Z999⟩,⟨Z2027,Z5344,Z2027,Z2027⟩,⟨(R u127 Z2847 127),Z6752,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3988,(R (R Z7640 u52 52) u94 94),(R u65 Z441 65)⟩,⟨Z1154,(R Z4835 u120 120),Z1154,Z1154⟩,⟨(R u108 Z2177 108),(R (R Z5623 u38 38) u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3099,(R Z6914 u52 52),Z3099,Z3099⟩⟩,⟨⟨(R u108 Z611 108),Z4182,(R Z7794 u52 52),(R u108 Z611 108)⟩,⟨Z1382,(R (R Z5018 u100 100) u120 120),Z1382,Z1382⟩,⟨Z2380,Z5824,Z2380,Z2380⟩,⟨(R u127 Z3251 127),(R Z7089 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,(R Z7241 u94 94),(R u65 Z130 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4504 u120 120),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1772,(R Z5244 u120 120),Z1772,Z1772⟩,⟨(R u113 Z2633 113),Z6567,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3760,(R Z7494 u88 88),(R u15 Z308 15)⟩,⟨Z1025,(R Z4741 u100 100),Z1025,Z1025⟩,⟨(R Z2053 u38 38),(R Z5380 u100 100),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2940 113),(R Z6799 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z492,(R Z4040 u120 120),Z7683,Z492⟩,⟨Z1195,(R (R (R Z4873 u38 38) u102 102) u120 120),Z1195,Z1195⟩,⟨(R u108 Z2274 108),(R (R (R Z5755 u38 38) u100 100) u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3124,(R Z6955 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),Z4238,Z7842,(R u79 Z660 79)⟩,⟨Z1414,Z5057,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5960,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),Z7116,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,Z7151,(R u65 Z24 65)⟩,⟨Z712,Z4299,Z712,Z712⟩,⟨(R (R Z1496 u94 94) u95 95),Z5126,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2518 49),Z6107,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z184,Z3633,Z7289,Z184⟩,⟨Z922,(R (R Z4606 u38 38) u102 102),Z922,Z922⟩,⟨(R Z1892 u38 38),(R (R Z5284 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2732 113),Z6713,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z365,Z3854,(R Z7544 u88 88),Z365⟩,⟨Z1082,(R (R Z4775 u38 38) u102 102),Z1082,Z1082⟩,⟨Z2121,Z5414,Z2121,Z2121⟩,⟨Z3005,Z6844,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z550 79),Z4102,Z7735,(R u79 Z550 79)⟩,⟨(R u26 Z1294 26),(R Z4927 u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2318,(R (R Z5792 u38 38) u102 102),Z2318,Z2318⟩,⟨Z3199,Z7016,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3445,Z7190,(R u1 Z41 1)⟩,⟨(R u15 Z737 15),Z4356,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R (R Z5164 u38 38) u102 102),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2540 113),Z6199,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3680,(R Z7359 u52 52),(R u65 Z225 65)⟩,⟨Z972,Z4668,Z972,Z972⟩,⟨Z2001,Z5314,Z2001,Z2001⟩,⟨Z2797,Z6738,Z2797,Z2797⟩⟩,⟨⟨Z401,Z3880,(R Z7581 u94 94),Z401⟩,⟨Z1112,Z4797,Z1112,Z1112⟩,⟨Z2156,(R (R Z5480 u38 38) u102 102),Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R Z6881 u52 52),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z594,Z4142,Z7769,Z594⟩,⟨(R u26 Z1311 26),Z4951,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2354,(R (R (R Z5808 u38 38) u102 102) u120 120),Z2354,Z2354⟩,⟨(R u63 Z3233 63),Z7051,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,Z7220,(R u1 Z89 1)⟩,⟨(R u15 Z763 15),Z4464,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1734 u38 38),Z5204,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2576 113),(R Z6395 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z281,Z3721,(R Z7437 u94 94),Z281⟩,⟨Z1006,(R Z4722 u120 120),Z1006,Z1006⟩,⟨Z2035,Z5350,Z2035,Z2035⟩,⟨(R Z2855 u120 120),Z6757,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z4002,Z7645,(R u65 Z450 65)⟩,⟨Z1171,Z4845,Z1171,Z1171⟩,⟨Z2189,(R Z5650 u120 120),Z2189,Z2189⟩,⟨Z3106,Z6925,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z622 15),Z4192,(R Z7816 u52 52),(R u15 Z622 15)⟩,⟨(R Z1392 u95 95),(R (R Z5024 u38 38) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2387,Z5834,Z2387,Z2387⟩,⟨(R u127 Z3260 127),(R Z7094 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z147,Z3550,(R Z7247 u94 94),Z147⟩,⟨(R u113 (R u65 Z847 65) 113),Z4512,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1788,(R Z5255 u120 120),Z1788,Z1788⟩,⟨Z2645,Z6587,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z318 15),Z3764,(R (R Z7509 u52 52) u88 88),(R u15 Z318 15)⟩,⟨Z1051,(R Z4748 u120 120),Z1051,Z1051⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R Z5386 u38 38) u102 102),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2953 113),Z6817,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z503,Z4048,(R Z7688 u94 94),Z503⟩,⟨Z1235,Z4881,Z1235,Z1235⟩,⟨(R u108 Z2281 108),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3151 127),(R Z6968 u52 52),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z679,Z4248,Z679,Z679⟩,⟨Z1428,Z5069,Z1428,Z1428⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6007,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,(R Z7120 u94 94),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3399,Z7156,(R u65 Z28 65)⟩,⟨(R Z720 u94 94),Z4306,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u26 Z1506 26),(R Z5135 u120 120),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2527 113),(R Z6125 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3641,(R Z7304 u52 52),(R Z191 u100 100)⟩,⟨Z948,(R (R Z4616 u38 38) u102 102),Z948,Z948⟩,⟨Z1897,Z5296,Z1897,Z1897⟩,⟨(R u113 Z2743 113),Z6721,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z372,Z3861,(R Z7551 u88 88),Z372⟩,⟨Z1087,Z4783,Z1087,Z1087⟩,⟨Z2133,(R (R Z5434 u38 38) u102 102),Z2133,Z2133⟩,⟨(R Z3014 u90 90),(R Z6853 u52 52),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4110 u120 120),Z7750,(R u79 Z557 79)⟩,⟨(R u26 Z1298 26),Z4935,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2330,(R (R Z5796 u38 38) u102 102),Z2330,Z2330⟩,⟨Z3208,Z7021,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,Z7200,(R u1 Z45 1)⟩,⟨(R u79 Z743 79),Z4424,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5190 u120 120),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2548 49),(R Z6223 u52 52),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3689,Z7381,(R u65 Z233 65)⟩,⟨Z978,(R Z4684 u120 120),Z978,Z978⟩,⟨Z2007,Z5321,Z2007,Z2007⟩,⟨(R (R Z2803 u102 102) u120 120),Z6744,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z406,Z3885,Z7596,Z406⟩,⟨(R Z1125 u88 88),(R (R Z4804 u38 38) u102 102),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u108 Z2165 108),(R Z5506 u120 120),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3068,(R Z6890 u94 94),Z3068,Z3068⟩⟩,⟨⟨Z602,Z4160,Z7778,Z602⟩,⟨Z1364,Z4964,Z1364,Z1364⟩,⟨Z2361,(R (R Z5812 u38 38) u102 102),Z2361,Z2361⟩,⟨(R u63 Z3239 63),Z7067,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R Z7227 u94 94),(R u65 Z115 65)⟩,⟨(R u79 Z786 79),(R (R Z4480 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5209,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2609 49),Z6471,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z290,Z3735,(R Z7450 u52 52),Z290⟩,⟨Z1016,Z4730,Z1016,Z1016⟩,⟨Z2039,(R Z5360 u120 120),Z2039,Z2039⟩,⟨(R Z2880 u52 52),Z6763,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4016 u38 38) u102 102),Z7653,(R u26 Z471 26)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4864 u100 100),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 Z2218 108),(R (R (R Z5677 u38 38) u102 102) u120 120),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3111 108),(R Z6935 u94 94),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4214 u100 100),(R Z7827 u52 52),(R u79 Z645 79)⟩,⟨(R u26 Z1397 26),(R (R Z5028 u38 38) u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2396 u102 102),(R Z5860 u120 120),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3266 63),Z7100,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z160,Z3574,Z7256,Z160⟩,⟨Z864,(R Z4568 u100 100),Z864,Z864⟩,⟨Z1810,(R Z5271 u100 100),Z1810,Z1810⟩,⟨(R (R Z2696 u100 100) u120 120),Z6607,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z334 79),Z3791,(R (R (R Z7519 u52 52) u88 88) u94 94),(R u79 Z334 79)⟩,⟨Z1058,Z4752,Z1058,Z1058⟩,⟨Z2083,Z5393,Z2083,Z2083⟩,⟨Z2961,Z6822,Z2961,Z2961⟩⟩,⟨⟨(R Z509 u90 90),Z4058,(R Z7698 u94 94),(R Z509 u90 90)⟩,⟨Z1274,Z4900,Z1274,Z1274⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z5769 u100 100),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u127 Z3162 127),(R Z6983 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,Z4266,Z689,Z689⟩,⟨(R u96 Z1439 96),(R (R Z5079 u38 38) u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2478,Z6025,Z2478,Z2478⟩,⟨Z3325,(R (R Z7125 u52 52) u94 94),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32737 ok32737)
