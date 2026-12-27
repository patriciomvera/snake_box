import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s38428 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326229) (lf 8560090965708674318344) (lf 90117)) (node (lf 221199) (lf 1335380) (lf 882803390747803698) (lf 221199)) (node (lf 11953940565910645915652) (lf 8264916049926136627228) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241445) (lf 1004423672310235144) (lf 15638241445) (lf 15638241445))) (node (node (lf 13745036271621) (lf 3162439) (lf 8560054939110678544396) (lf 13745036271621)) (node (lf 1035927981531652258) (lf 1116999922186387510) (lf 8560199086184591867974) (lf 1035927981531652258)) (node (lf 1810635) (lf 131953475846196) (lf 1810635) (lf 1810635)) (node (lf 1957999) (lf 122606552842276) (lf 1957999) (lf 1957999))) (node (node (lf 1224988445433233416) (lf 3457393) (lf 990873288056471572) (lf 1224988445433233416)) (node (lf 30240126951443) (lf 6641530507245635469328) (lf 30240126951443) (lf 30240126951443)) (node (lf 12617996332616565440534) (lf 8264979109117012951084) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130791) (lf 909828286174543928) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429905047) (lf 109964249595928) (lf 882795694166409252) (lf 14429905047)) (node (lf 31339772813337) (lf 13825064984) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353243) (lf 8265123239698251857992) (lf 16980353243) (lf 16980353243)) (node (lf 1056863) (lf 990907373118521426) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597575) (lf 3522847) (lf 1044909887320457224) (lf 1597575)) (node (lf 1826967) (lf 16107724912) (lf 7748515317645549535288) (lf 1826967)) (node (lf 127008023109831) (lf 8265069172313467502620) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 122604942229516) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885902347) (lf 3490127) (lf 7748515293456293724172) (lf 2885902347)) (node (lf 129205167055019) (lf 963880284506996808) (lf 1044956074325377116) (lf 129205167055019)) (node (lf 16040714439) (lf 136351925076026) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 122606553235492) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 3441021) (lf 990910675210174484) (lf 5570207763)) (node (lf 8929043885775664726162) (lf 123154966773776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709622509769) (lf 8265105209906579554348) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693423836756508728) (lf 115455096930364) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 3959660571) (lf 13087506460) (lf 6789167522324991524902) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 810743593928343576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 1080983764853276756) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 127550597431391) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 990910674404868104) (lf 4630683653)) (node (lf 303139) (lf 107213927120940) (lf 891820483057057852) (lf 303139)) (node (lf 119310502125765) (lf 98967589650476) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835915977) (lf 738671709124853780) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887580933094851559428) (lf 3359067) (lf 6789140490831622602772) (lf 9887580933094851559428)) (node (lf 59927477723149) (lf 119859854393428) (lf 59927477723149) (lf 59927477723149)) (node (lf 16174882961) (lf 14362001492) (lf 16174882961) (lf 16174882961)) (node (lf 7718199347) (lf 122606687453222) (lf 7718199347) (lf 7718199347))) (node (node (lf 29139004465171) (lf 734172510832263184) (lf 7305676355290286866468) (lf 29139004465171)) (node (lf 11363464596172608667668) (lf 8855247882485865283600) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 50033349713947) (lf 9298059832039456702516) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615707) (lf 118760409915460) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944730714125) (lf 981891931620196380) (lf 118758396756006) (lf 15944730714125)) (node (lf 68723570860077) (lf 981897974504865816) (lf 68723570860077) (lf 68723570860077)) (node (lf 876647) (lf 122606687084582) (lf 876647) (lf 876647)) (node (lf 2105569) (lf 7231790284410349322248) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4764803079) (lf 3326265) (lf 738667308729532428) (lf 4764803079)) (node (lf 810742502000967812) (lf 1008905283517022260) (lf 120953527566396) (lf 810742502000967812)) (node (lf 14564270217) (lf 113261375242286) (lf 14564270217) (lf 14564270217)) (node (lf 16040943819) (lf 909808494965243924) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3162467) (lf 972875385979420692) (lf 5301739535)) (node (lf 16040452263) (lf 1117015865977405536) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970954113218) (lf 138553498501216) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980418741) (lf 1004410480989077554) (lf 16980418741) (lf 16980418741))) (node (node (lf 85771907383428) (lf 963877532305375248) (lf 8117396144929766834212) (lf 85771907383428)) (node (lf 93696104730989123407855638) (lf 774704900767711256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 981886979388637242) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 1044943972181205062) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 13087703092) (lf 8117450191423830261802) (lf 121506572230797)) (node (lf 17181376672) (lf 98966515908636) (lf 17181376672) (lf 17181376672)) (node (lf 1990891) (lf 828737104602660872) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 6789149491433807593480) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155655) (lf 3473689) (lf 7453313342881852227592) (lf 155655)) (node (lf 516119) (lf 14362632278) (lf 8117513246216660074546) (lf 516119)) (node (lf 1630279) (lf 8043591149838238384156) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 122604674187272) (lf 1892455) (lf 1892455))) (node (node (lf 9740205143286557491204) (lf 3293511) (lf 828739301277106188) (lf 9740205143286557491204)) (node (lf 1400875) (lf 963877535123947578) (lf 1044953874094161990) (lf 1400875)) (node (lf 14832722061) (lf 12214501430) (lf 14832722061) (lf 14832722061)) (node (lf 7584210991) (lf 1004411579561197604) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 3252619) (lf 7748515297854340235284) (lf 9731956877)) (node (lf 92487031319406406334308386) (lf 8264843985735028801552) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804250415315) (lf 8043681230626878980140) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880247) (lf 122610043519032) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301641) (lf 5637431320) (lf 8560181053094384680996) (lf 31337759301641)) (node (lf 1405154423445291032) (lf 15033171992) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101304989) (lf 981897974504915022) (lf 15101304989) (lf 15101304989)) (node (lf 1007711) (lf 115455969452114) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1335443) (lf 3260709) (lf 8117450172732132589576) (lf 1335443)) (node (lf 2214830105) (lf 16644595832) (lf 882806689282687032) (lf 2214830105)) (node (lf 7896134315035445444742) (lf 1080949679992766492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 1004411577950584844) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3227987) (lf 882782500026875916) (lf 10403029131)) (node (lf 8633913990596238000266) (lf 1080973874818842696) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1843407) (lf 117661166649416) (lf 1843407) (lf 1843407)) (node (lf 1657386792662171752) (lf 882796792805621798) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10134659219) (lf 3359103) (lf 1044916484659019796) (lf 10134659219)) (node (lf 33538930286643) (lf 6641602564839673528336) (lf 33538930286643) (lf 33538930286643)) (node (lf 1117015867454570696) (lf 9298276000423524368428) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775325369) (lf 120952655151164) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6107389979) (lf 810737553593761820) (lf 828753594928267302) (lf 6107389979)) (node (lf 138001260109995) (lf 927840484519739416) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 1135030259721961556) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 6272523563778688778248) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11074084997) (lf 3506479) (lf 990866692060708872) (lf 11074084997)) (node (lf 1351843) (lf 1135001675037114412) (lf 1044942872669356092) (lf 1351843)) (node (lf 15638012103) (lf 113261241024556) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803273) (lf 765693306889125908) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9887652997286160605188) (lf 3244381) (lf 972867689397911572) (lf 9887652997286160605188)) (node (lf 95119232770189) (lf 136352529055828) (lf 95119232770189) (lf 95119232770189)) (node (lf 63227757764691) (lf 16643981396) (lf 63227757764691) (lf 63227757764691)) (node (lf 1990835) (lf 1004410480452206634) (lf 1990835) (lf 1990835))) (node (node (lf 46730922074117) (lf 9664225296) (lf 765702103854563364) (lf 46730922074117)) (node (lf 12148170917) (lf 7896134284241535614992) (lf 12148170917) (lf 12148170917)) (node (lf 138003542139091) (lf 981883680853753908) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255266875) (lf 1044942872669577284) (lf 8255266875) (lf 8255266875))) (node (node (lf 33537050976269) (lf 1080971123422527516) (lf 7305739408983605051434) (lf 33537050976269)) (node (lf 68723570810909) (lf 119852807913496) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 122610311200831) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 8117233999950018412552) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3178813) (lf 8117306059743079727116) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 1135006073083625524) (lf 8117459212916736180292) (lf 8412526040113556504708)) (node (lf 1663051) (lf 123156980039726) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 118757188689940) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956875) (lf 3342691) (lf 7231952420594004721684) (lf 9731956875)) (node (lf 1433773) (lf 1135043458626453624) (lf 1433773) (lf 1433773)) (node (lf 8929206034056095482002) (lf 6641611587432091074604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136355684057268) (lf 118759201955890) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 98966516703364) (lf 1080971122617221136) (lf 891802890870947876) (lf 98966516703364)) (node (lf 101717107957911) (lf 927827290380009496) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 9298140900131284402234) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227553884) (lf 945866978798223434) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 121506572181645) (lf 13087719478) (lf 891806191956049962) (lf 121506572181645)) (node (lf 614467) (lf 113260167282716) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 122604673794056) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 7231889363602151653384) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 8560117987306438590472) (lf 1106053)) (node (lf 1319067) (lf 14631329882) (lf 118759202062386) (lf 1319067)) (node (lf 98531217821735768226848834) (lf 819740899725983772) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798631) (lf 1004392886252634124) (lf 7986798631) (lf 7986798631))) (node (node (lf 900799099506311300) (lf 3162443) (lf 8560117989505461846028) (lf 900799099506311300)) (node (lf 90068884532266470469812234) (lf 1080966176089964602) (lf 1044943972449714246) (lf 90068884532266470469812234)) (node (lf 14832672909) (lf 131953610063926) (lf 14832672909) (lf 14832672909)) (node (lf 16175194343) (lf 1004418176631062564) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 3449251) (lf 882786898073387028) (lf 10805715085)) (node (lf 102816619602099) (lf 98965710602256) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116164807) (lf 9298059827641410191404) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 1044957721445335096) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330320810210796666888) (lf 119859854393368) (lf 8117513238520078680100) (lf 10330320810210796666888)) (node (lf 16711622839) (lf 810742494416699416) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 8265105228598277226574) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 127557845188703) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3211559) (lf 7748524298456525225992) (lf 872488965)) (node (lf 6509830169) (lf 16913031292) (lf 972888582535069752) (lf 6509830169)) (node (lf 1646665) (lf 8265123215508996046876) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 118756651819020) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 3391829) (lf 990910674673303564) (lf 11476885643)) (node (lf 24741897609229) (lf 963883583041880142) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174932113) (lf 136352864600136) (lf 16174932113) (lf 16174932113)) (node (lf 16175194345) (lf 1004413778718703654) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013723795) (lf 3473791) (lf 7231871364596804927524) (lf 12013723795)) (node (lf 33538661834773) (lf 8855220860888101011472) (lf 33538661834773) (lf 33538661834773)) (node (lf 1117015867454570696) (lf 9297996778346138517550) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712016089) (lf 7248535612) (lf 16712016089) (lf 16712016089))) (node (node (lf 14698127515) (lf 900805692213190684) (lf 909818389160493094) (lf 14698127515)) (node (lf 137451504287914) (lf 1135006070465789976) (lf 137451504287914) (lf 137451504287914)) (node (lf 15101304993) (lf 9298167937122211463254) (lf 15101304993) (lf 15101304993)) (node (lf 17249050873) (lf 7305541231908302716936) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 6789068428839538032652) (lf 13221601413)) (node (lf 1351717) (lf 963877534318641198) (lf 108858899480636) (lf 1351717)) (node (lf 128106595147913) (lf 123156845821996) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425608) (lf 1004403881905946644) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11611021453) (lf 3318163) (lf 6789149498030877360148) (lf 11611021453)) (node (lf 25841409253391) (lf 1080981571400237142) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026216531) (lf 131955757547606) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 122610043404330) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980732527781374738436) (lf 878297594512916496) (lf 7748434241857140441124) (lf 83418980732527781374738436)) (node (lf 12416622741) (lf 1008885487811330064) (lf 12416622741) (lf 12416622741)) (node (lf 138003407855771) (lf 8043744285419708792884) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599003) (lf 909835982755938374) (lf 16980599003) (lf 16980599003))) (node (node (lf 85835946946058649289785356) (lf 11544059948) (lf 882798990016872490) (lf 85835946946058649289785356)) (node (lf 95509714816837451367415836) (lf 1008923970718318616) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1925349) (lf 666607518017028104) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 738665109706276872) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 972868788372684812) (lf 13355835527)) (node (lf 10846928735012479320070) (lf 927848737836482614) (lf 972892981386952772) (lf 10846928735012479320070)) (node (lf 12175328513094792527882) (lf 100067638165556) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930661) (lf 1044916484390510612) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745222791) (lf 3178861) (lf 972878684514353172) (lf 11745222791)) (node (lf 16174669969) (lf 810727101253746704) (lf 16174669969) (lf 16174669969)) (node (lf 51132995510293) (lf 7379508371979579588652) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147507) (lf 1044932977064927282) (lf 8121147507) (lf 8121147507))) (node (node (lf 3691192343) (lf 1335320) (lf 990882084149493796) (lf 3691192343)) (node (lf 100617327796375) (lf 1080949679992307736) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 927851480038883400) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020088513050138345532) (lf 990902975072010314) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 990879889489084556) (lf 13087752250) (lf 1044928579286925354) (lf 990879889489084556)) (node (lf 1663171) (lf 123155772080156) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1004411577682149384) (lf 7315726437) (lf 7315726437)) (node (lf 3440913) (lf 8560054936911655288840) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 909801896486076424) (lf 1597573)) (node (lf 1269911) (lf 15033983072) (lf 990893079265771576) (lf 1269911)) (node (lf 98531217821735768159698950) (lf 8265042150715703230492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 801717705861644300) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 3293515) (lf 990868890009960460) (lf 1138699)) (node (lf 129204361732267) (lf 927851485340483656) (lf 1044953874899468370) (lf 129204361732267)) (node (lf 43435743043599) (lf 12482936890) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 1004423674189283364) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 3219847) (lf 972888580119150612) (lf 1204243)) (node (lf 133603213615283) (lf 113259361976336) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191327264458147414166) (lf 1008900880974118956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710259417144) (lf 108858027065404) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330428900450345582600) (lf 136352529055768) (lf 118758262538276) (lf 10330428900450345582600)) (node (lf 33539064487979) (lf 981879282806915096) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 981902372551442516) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 1044956066809110620) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 8560199052099731406856) (lf 1409392645)) (node (lf 15100813469) (lf 900814494413422636) (lf 1044953873154637880) (lf 15100813469)) (node (lf 57729259970569) (lf 9298167905236374257692) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044872) (lf 1044912086343999500) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1155085) (lf 3424599) (lf 990868891083964428) (lf 1155085)) (node (lf 59926403964941) (lf 1117005970372755534) (lf 59926403964941) (lf 59926403964941)) (node (lf 1974497) (lf 123159127523406) (lf 1974497) (lf 1974497)) (node (lf 2105585) (lf 990883183862710310) (lf 2105585) (lf 2105585))) (node (node (lf 14161436819) (lf 117660831105059) (lf 747687705345048612) (lf 14161436819)) (node (lf 31339638464533) (lf 810727103401459728) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278171) (lf 8043708253324154880046) (lf 51133398278171) (lf 51133398278171)) (node (lf 136904835801273) (lf 909834883244310596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14698111115) (lf 89620667334684) (lf 8117450189224807006246) (lf 14698111115)) (node (lf 33539064504365) (lf 1008916274136809496) (lf 33539064504365) (lf 33539064504365)) (node (lf 843877) (lf 9298276025712291807322) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 630578721870413832) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7231862348606289805445) (lf 3473719) (lf 666609717912698892) (lf 7231862348606289805445)) (node (lf 10773348927598900822020) (lf 878301994975412276) (lf 120960775323708) (lf 10773348927598900822020)) (node (lf 128107668906181) (lf 98967723868206) (lf 128107668906181) (lf 128107668906181)) (node (lf 8255283307) (lf 882786897200971796) (lf 8255283307) (lf 8255283307))) (node (node (lf 1171471) (lf 3473761) (lf 765693304540315668) (lf 1171471)) (node (lf 11745452199) (lf 1008926176385433690) (lf 11745452199) (lf 11745452199)) (node (lf 102158438002440724053245970) (lf 136354072559706) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980533429) (lf 122606955888682) (lf 16980533429) (lf 16980533429))) (node (node (lf 83418980840616371656237060) (lf 900809545336029200) (lf 7231952429390097743908) (lf 83418980840616371656237060)) (node (lf 31339772796967) (lf 8855446040869469945872) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 8264979114614571089974) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 118760544133190) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 13087653934) (lf 1044928579018129450) (lf 85837127663780156267462668)) (node (lf 516143) (lf 1080987063388209176) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 747672311309844488) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 972867688592605192) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 7231889365801174908940) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 1008906383028650038) (lf 118760410021956) (lf 100617059360903)) (node (lf 15772377291) (lf 12080283700) (lf 15772377291) (lf 15772377291)) (node (lf 13429734148749317144620) (lf 1004393987374891044) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9346855575561) (lf 3285391) (lf 882786895388966932) (lf 9346855575561)) (node (lf 1974417) (lf 1008885487810838544) (lf 1974417) (lf 1974417)) (node (lf 1761367) (lf 9297969755648862617644) (lf 1761367) (lf 1761367)) (node (lf 7986896983) (lf 882806688410271800) (lf 7986896983) (lf 7986896983))) (node (node (lf 12282159251) (lf 107214061027352) (lf 7748515306650433257508) (lf 12282159251)) (node (lf 1107986675685277846) (lf 12080021528) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12839492374438441811996) (lf 963880277192114248) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 140754468946140) (lf 111057922941002) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 270359) (lf 13423370312) (lf 1044932977064640562) (lf 270359)) (node (lf 11953940565910847266882) (lf 6641602571436743295004) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7315693605) (lf 1004418174752014344) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 7305712368694143107080) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 828737102253850632) (lf 155653)) (node (lf 516123) (lf 688195) (lf 8117459203021131530290) (lf 516123)) (node (lf 15369576645) (lf 9297933718055750565916) (lf 15369576645) (lf 15369576645)) (node (lf 1876165) (lf 1044909887320743944) (lf 1876165) (lf 1876165))) (node (node (lf 40133315338245) (lf 3211591) (lf 765688909715030028) (lf 40133315338245)) (node (lf 1035923583015338118) (lf 1135014320695902262) (lf 8117513257211776352326) (lf 1035923583015338118)) (node (lf 1663117) (lf 136351522422836) (lf 1663117) (lf 1663117)) (node (lf 7584211051) (lf 882795693293994020) (lf 7584211051) (lf 7584211051))) (node (node (lf 1224996691971784716) (lf 3482023) (lf 1044916484390223892) (lf 1224996691971784716)) (node (lf 63225610018867) (lf 6715317483540607893520) (lf 63225610018867) (lf 63225610018867)) (node (lf 12618104422856248672278) (lf 7600959372857044434988) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 1004418177973239864) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870385950048390) (lf 113254932439064) (lf 7748524313849688014884) (lf 963870385950048390)) (node (lf 66524279136309) (lf 688152) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853149) (lf 9150593976835685220424) (lf 14832853149) (lf 14832853149)) (node (lf 1056831) (lf 1004423677276291154) (lf 1056831) (lf 1056831)))) (node (node (node (lf 1204363) (lf 3178789) (lf 74774038937608) (lf 1204363)) (node (lf 1826959) (lf 16643981347) (lf 972885284000137272) (lf 1826959)) (node (lf 118211393151111) (lf 963856087936303132) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 882782499154460684) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033385995) (lf 3539279) (lf 972885281047347212) (lf 5033385995)) (node (lf 6862972516324592599178) (lf 981894683016511560) (lf 120960775454812) (lf 6862972516324592599178)) (node (lf 13893165199) (lf 138550948364346) (lf 13893165199) (lf 13893165199)) (node (lf 62129856946281) (lf 1004400584578973734) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570224147) (lf 3473789) (lf 118757188796436) (lf 5570224147)) (node (lf 8929061900174174208146) (lf 131951059927056) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 136904298930391) (lf 8265123224305089069100) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130793) (lf 122609640030268) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107144219) (lf 774708756574732316) (lf 765703200144965670) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 900815587817930776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 1135026961187029076) (lf 1843297) (lf 1843297)) (node (lf 1153058960071049438) (lf 127558314983528) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 4630814725) (lf 3391789) (lf 1044953869933412360) (lf 4630814725)) (node (lf 319523) (lf 1008900885470511148) (lf 945863679390810172) (lf 319523)) (node (lf 128106595147973) (lf 100067101294636) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803301) (lf 1004392886789505044) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887652990688889487364) (lf 3391835) (lf 738671706776043540) (lf 9887652990688889487364)) (node (lf 11068532865973856059428) (lf 123156241842260) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1080987069697294480) (lf 14630469716) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2023667) (lf 1004400584847409194) (lf 2023667) (lf 2023667))) (node (node (lf 46731190509587) (lf 878287698908119056) (lf 972870989006585892) (lf 46731190509587)) (node (lf 101716973740181) (lf 9297969740255699828752) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357961242) (lf 927840484922605620) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 122610043617348) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025421) (lf 1008895937198424092) (lf 801734196187250730) (lf 33537051025421)) (node (lf 68723570860061) (lf 1008919572671741976) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 122608700391487) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 7305577260705321746440) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 7231862344203410636812) (lf 4764917767)) (node (lf 1026919682631049378) (lf 1008913530995081268) (lf 127550597431356) (lf 1026919682631049378)) (node (lf 15638012041) (lf 11677630510) (lf 15638012041) (lf 15638012041)) (node (lf 16040943787) (lf 1004413777510744084) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723147) (lf 3195235) (lf 8117369114535909539860) (lf 5301723147)) (node (lf 131403384971431) (lf 1117024659922944112) (lf 131403384971431) (lf 131403384971431)) (node (lf 981902380672499858) (lf 136355548954736) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138555110080740) (lf 891810589130145842) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 98966516703378) (lf 981891930814890000) (lf 8560118002699601379364) (lf 98966516703378)) (node (lf 93696104730989123407757334) (lf 783712100156669976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 1008908577555513402) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019261) (lf 1044957722384859206) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 88521223348365) (lf 12214255651) (lf 8560172049193664806954) (lf 88521223348365)) (node (lf 1597507) (lf 100066027552796) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1004403881100640264) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 747672308961034248) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286727) (lf 3490073) (lf 7748461248061741924360) (lf 286727)) (node (lf 778263) (lf 14362001475) (lf 8560235103986494619698) (lf 778263)) (node (lf 47834058006599) (lf 8264952078723155656732) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986815079) (lf 666609717040283660) (lf 7986815079) (lf 7986815079))) (node (node (lf 110510650499207) (lf 3342663) (lf 7305739392490930634764) (lf 110510650499207)) (node (lf 32438747504683) (lf 981891933633462330) (lf 118760544239686) (lf 32438747504683)) (node (lf 1810629) (lf 117659958689846) (lf 1810629) (lf 1810629)) (node (lf 7449927727) (lf 909817291058266148) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187983) (lf 3375481) (lf 972885281584218132) (lf 1187983)) (node (lf 92487031301390908245950482) (lf 8855139796094808195088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748119) (lf 8265042159511796252716) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 990893079467360312) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619751945) (lf 13086916632) (lf 891802893421166628) (lf 18143619751945)) (node (lf 11511308765289750364184) (lf 16107044888) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 139103322218653) (lf 1008919572671791182) (lf 139103322218653) (lf 139103322218653)) (node (lf 974959) (lf 122609640243282) (lf 974959) (lf 974959)))) (node (node (node (lf 1597587) (lf 3309861) (lf 8560172030501967134728) (lf 1597587)) (node (lf 2214830097) (lf 16912449571) (lf 7748524324844804292664) (lf 2214830097)) (node (lf 8486430125394151096454) (lf 1116978477548601372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 909804096918732812) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476770955) (lf 3277139) (lf 8560181039900245147660) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 1117002671837872200) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1974479) (lf 119860189937736) (lf 1974479) (lf 1974479)) (node (lf 1657395039200723052) (lf 1004410480183771174) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10403094675) (lf 3383707) (lf 6272640672762163413028) (lf 10403094675)) (node (lf 31339638579237) (lf 7379472327789397770256) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159866687688) (lf 7600878309163263246382) (lf 123159866687688) (lf 123159866687688)) (node (lf 17249018089) (lf 122610311200828) (lf 17249018089) (lf 17249018089))) (node (node (lf 10537361555) (lf 878301993364799516) (lf 972878685722312742) (lf 10537361555)) (node (lf 138001260109979) (lf 981883680853491736) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695200) (lf 1135043453861691476) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 6789032397843495747592) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 1044909887589253128) (lf 13221568645)) (node (lf 1368227) (lf 878301994572759086) (lf 107759387836476) (lf 1368227)) (node (lf 13490512009) (lf 11543412780) (lf 13490512009) (lf 13490512009)) (node (lf 9150666052579048063176) (lf 1004396185324437524) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10537246859) (lf 3277149) (lf 8117306064141126238228) (lf 10537246859)) (node (lf 11611185293) (lf 138551552344148) (lf 11611185293) (lf 11611185293)) (node (lf 47834460741651) (lf 16912449620) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880275) (lf 1004411579963850794) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801155093) (lf 13087408144) (lf 6789203550022498926628) (lf 46732801155093)) (node (lf 12148170901) (lf 8043708236831480463376) (lf 12148170901) (lf 12148170901)) (node (lf 121510733439131) (lf 1008905279020630068) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 1044957722250641476) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 1116999920441557020) (lf 972878685990748202) (lf 51129237020685)) (node (lf 68723570745373) (lf 123151745450008) (lf 68723570745373) (lf 68723570745373)) (node (lf 876611) (lf 127558314950719) (lf 876611) (lf 876611)) (node (lf 3227907) (lf 8559955857719852957704) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3244349) (lf 8560027917512914272268) (lf 11208302727)) (node (lf 1368103) (lf 1135014320561684532) (lf 8560181070686570725444) (lf 1368103)) (node (lf 50033081278475) (lf 131953073193006) (lf 50033081278475) (lf 50033081278475)) (node (lf 1126030764498567338) (lf 122610043224084) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9731956871) (lf 3178857) (lf 7305739396888977145876) (lf 9731956871)) (node (lf 16174669997) (lf 702640708586242064) (lf 16174669997) (lf 16174669997)) (node (lf 51132995625029) (lf 7379481350381815316524) (lf 51132995625029) (lf 51132995625029)) (node (lf 138554707312820) (lf 122610043469874) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 1237015) (lf 1116999919636250640) (lf 909817289648865316) (lf 1237015)) (node (lf 135802102669491) (lf 85767544340504) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 8855446063959214129210) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025499227553852) (lf 1004418179181199434) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 720662262378037388) (lf 12482723875) (lf 118758665191466) (lf 720662262378037388)) (node (lf 680003) (lf 10469670940) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 882780300131205128) (lf 1597603) (lf 1597603)) (node (lf 3326221) (lf 7305676339897124077576) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 828737105475076104) (lf 1138821)) (node (lf 1319063) (lf 15033172003) (lf 8560280139982768406578) (lf 1319063)) (node (lf 98530627489893313900199942) (lf 7600896313666168111132) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 747674510333100044) (lf 6912794663) (lf 6912794663))) (node (node (lf 109960357789828) (lf 3195211) (lf 828739304498331660) (lf 109960357789828)) (node (lf 90068884532267569981440010) (lf 1080971125435793466) (lf 1044953874362597450) (lf 90068884532267569981440010)) (node (lf 120959836651660) (lf 136351656640566) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194319) (lf 118758262431780) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187981) (lf 3473785) (lf 7748524305053594992660) (lf 1187981)) (node (lf 100617462112403) (lf 100065222246416) (lf 100617462112403) (lf 100617462112403)) (node (lf 118211661586583) (lf 927836086876094508) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 122607895412792) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345598996) (lf 123158389325848) (lf 8560235096289913225252) (lf 10330428900450345598996)) (node (lf 16711622837) (lf 900814488306286616) (lf 16711622837) (lf 16711622837)) (node (lf 794719) (lf 8265123242996786741326) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 127558315868264) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 972886380290555912) (lf 1409359877)) (node (lf 6509830161) (lf 810742501865848876) (lf 972892980581646392) (lf 6509830161)) (node (lf 57729259987013) (lf 9298140883638609985564) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860044900) (lf 122610043158540) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624369291) (lf 3424597) (lf 1044953870201847820) (lf 13624369291)) (node (lf 59926403964965) (lf 981897981551394894) (lf 59926403964965) (lf 59926403964965)) (node (lf 1843401) (lf 138551887888456) (lf 1843401) (lf 1843401)) (node (lf 1974511) (lf 1004418176765280294) (lf 1974511) (lf 1974511))) (node (node (lf 14161207443) (lf 3506559) (lf 7453232293481722200100) (lf 14161207443)) (node (lf 29140480991253) (lf 6862999522521609830416) (lf 29140480991253) (lf 29140480991253)) (node (lf 136354476007624) (lf 9150485876150976970798) (lf 136354476007624) (lf 136354476007624)) (node (lf 16712016057) (lf 14966161468) (lf 16712016057) (lf 16712016057))) (node (node (lf 12550627475) (lf 900827138327379996) (lf 118758396362790) (lf 12550627475)) (node (lf 137451504287898) (lf 963870381587218456) (lf 137451504287898) (lf 137451504287898)) (node (lf 17248821465) (lf 8855446081551400173658) (lf 17248821465) (lf 17248821465)) (node (lf 17249050865) (lf 972854494452875272) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11074183301) (lf 3522869) (lf 666609714691473420) (lf 11074183301)) (node (lf 10773132750418740527108) (lf 981891932828155950) (lf 1044946171204288572) (lf 10773132750418740527108)) (node (lf 14564270277) (lf 131952938975276) (lf 14564270277) (lf 14564270277)) (node (lf 1117024664621465800) (lf 81368088805396) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10537246853) (lf 3375457) (lf 747678906030800916) (lf 10537246853)) (node (lf 61026049810471) (lf 1117010368419266646) (lf 61026049810471) (lf 61026049810471)) (node (lf 63227757748243) (lf 136353804124246) (lf 63227757748243) (lf 63227757748243)) (node (lf 16309182643) (lf 990885382885965866) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371656237074) (lf 878301992559493136) (lf 972875387053162532) (lf 83418980840616371656237074)) (node (lf 12148056213) (lf 1134986279256752144) (lf 12148056213) (lf 12148056213)) (node (lf 9224371956933029675210) (lf 8265123228703135580212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 1004413780866187334) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 11543273516) (lf 891806189405831210) (lf 85837127537679366701088780)) (node (lf 11658900734476825231388) (lf 1080981565829988376) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1990885) (lf 1004384089891045384) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 7231862342004387381256) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 747674511205515276) (lf 11208417415)) (node (lf 10847144912193109418018) (lf 107214598209590) (lf 8560235113882099269700) (lf 10847144912193109418018)) (node (lf 12175328519691862294538) (lf 102266661453876) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722662957) (lf 1044957719029415956) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13892968591) (lf 3244397) (lf 8117396136133673811988) (lf 13892968591)) (node (lf 1417361) (lf 927820693310210064) (lf 1417361) (lf 1417361)) (node (lf 12544200348022960848916) (lf 810742496564248620) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121147495) (lf 1044957721042681906) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838675991) (lf 548888) (lf 1044925280483246116) (lf 5838675991)) (node (lf 135801968418983) (lf 1134992876326060056) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441861204) (lf 7896134315027861192776) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 14020102025498287898684) (lf 1004423676739420234) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 990878240020267148) (lf 13422362659) (lf 828760191998033970) (lf 990878240020267148)) (node (lf 1728707) (lf 131951865233436) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 909801897895477256) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 765686710691774472) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 945830694041911304) (lf 1138823)) (node (lf 1269903) (lf 16107044899) (lf 1044936275599523896) (lf 1269903)) (node (lf 118211393167559) (lf 9150485866255372320796) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257831) (lf 1004400582834143244) (lf 15638257831) (lf 15638257831))) (node (node (lf 1812045835) (lf 3342667) (lf 1044912086343712780) (lf 1812045835)) (node (lf 102815948431499) (lf 927851487487967304) (lf 118761349546066) (lf 102815948431499)) (node (lf 12322920488879339945998) (lf 119859250413626) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 1044925280483532836) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 3375485) (lf 972892978165727252) (lf 1543675923)) (node (lf 133603213598867) (lf 9664364560) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571222) (lf 1080958476085788716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693423836756623416) (lf 122608834625596) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1269787) (lf 10469269532) (lf 8560280132286187012132) (lf 1269787)) (node (lf 33539064422427) (lf 1008900880973791256) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843423) (lf 1008923970718318676) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 1044957723861254236) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 972892977360420872) (lf 2483134469)) (node (lf 1319057) (lf 900827139401121836) (lf 118759604715576) (lf 1319057)) (node (lf 1477237857281687560) (lf 9298239962830412316700) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 13282196226605860028488) (lf 1044957718492545036) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 15944059559947) (lf 3473751) (lf 1044912086612508684) (lf 15944059559947)) (node (lf 33538124849165) (lf 117660831105108) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843345) (lf 131955220676686) (lf 1843345) (lf 1843345)) (node (lf 1990771) (lf 1004423674323501094) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 119859854393379) (lf 6789167521225479897124) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 7896017190651223769104) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626206978123) (lf 9150512897748741242926) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302006923448) (lf 1004413780731969604) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14698373275) (lf 107212853379100) (lf 972886382303821862) (lf 14698373275)) (node (lf 33539064504349) (lf 1117002666804314136) (lf 33539064504349) (lf 33539064504349)) (node (lf 876645) (lf 9298240000213807661152) (lf 876645) (lf 876645)) (node (lf 17249018081) (lf 6051198663690790535176) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1105927) (lf 3506487) (lf 6125057699778824273932) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 837768497676632116) (lf 127557845188668) (lf 88255274414894044026257412)) (node (lf 119310502109321) (lf 100067235512366) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742795) (lf 1004410478975811604) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973579) (lf 3490145) (lf 7231889370199221420052) (lf 1140973579)) (node (lf 11745452175) (lf 1080983770423492698) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020455122562727954) (lf 138553095848026) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980582629) (lf 1004403883919212594) (lf 16980582629) (lf 16980582629))) (node (node (lf 99516339626131) (lf 900827137522073616) (lf 7305739405685070168100) (lf 99516339626131)) (node (lf 30239992635415) (lf 9298167898639304491024) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 8265069186607118663734) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 122610043633734) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 12080021539) (lf 93465736609834) (lf 85837127663781805736230924)) (node (lf 1515681) (lf 1135030259721961496) (lf 1515681) (lf 1515681)) (node (lf 1990887) (lf 1004393985495842824) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 8117306057544056471560) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3260741) (lf 7305676342096147333132) (lf 1122313)) (node (lf 127005875364007) (lf 1008913531129298998) (lf 8560280149878373056580) (lf 127005875364007)) (node (lf 129207314800843) (lf 117659824472116) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314407980) (lf 1004396186398179364) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 18143082815497) (lf 3375473) (lf 891794094777925652) (lf 18143082815497)) (node (lf 131953073684624) (lf 1080943082922508304) (lf 131953073684624) (lf 131953073684624)) (node (lf 65426781003847) (lf 819749695819005996) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896951) (lf 1004410481391730744) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429642899) (lf 98960543219736) (lf 972885282657959972) (lf 14429642899)) (node (lf 1107986675685179542) (lf 12214255640) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101305051) (lf 981894675970031688) (lf 15101305051) (lf 15101305051)) (node (lf 1056891) (lf 122609103372362) (lf 1056891) (lf 1056891))) (node (node (lf 270351) (lf 13825761358) (lf 97863783120946) (lf 270351)) (node (lf 11953868501719538221060) (lf 6862963500321660567580) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6778560549) (lf 118756383383560) (lf 6778560549) (lf 6778560549)) (node (lf 3227925) (lf 7748434226463977652232) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 548869) (lf 3408153) (lf 7231952413996934955016) (lf 548869)) (node (lf 778267) (lf 1597524) (lf 8560181060790966075442) (lf 778267)) (node (lf 13490495621) (lf 7379508363183486566428) (lf 13490495621) (lf 13490495621)) (node (lf 1876133) (lf 1044957718224109576) (lf 1876133) (lf 1876133))) (node (node (lf 40133852274697) (lf 3227975) (lf 7231925394598193938444) (lf 40133852274697)) (node (lf 1035927981061849222) (lf 900827140340645946) (lf 8560235114981610897478) (lf 1035927981061849222)) (node (lf 14832722117) (lf 138550545711156) (lf 14832722117) (lf 14832722117)) (node (lf 7584211047) (lf 1004410480049553444) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224996691971784712) (lf 3506545) (lf 81371108704276) (lf 1224996691971784712)) (node (lf 63225878470707) (lf 702640712344371216) (lf 63225878470707) (lf 63225878470707)) (node (lf 12618104422856248573974) (lf 900814489111822380) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 118759604346936) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 113254932701208) (lf 972886382169604132) (lf 13745439023113)) (node (lf 66524279136281) (lf 14362001432) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766813) (lf 9150666034429723279432) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 1044950569250971730) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335435) (lf 3195173) (lf 7748515291257270468616) (lf 1335435)) (node (lf 999887088542466190) (lf 16644333688) (lf 8117450199120411656248) (lf 999887088542466190)) (node (lf 127008023044231) (lf 981870486714220572) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 1004410478438940684) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3162451) (lf 8117450174931155845132) (lf 5033517067)) (node (lf 8633913991695816810658) (lf 1008916278633300040) (lf 127557845221480) (lf 8633913991695816810658)) (node (lf 8781650092016033906830) (lf 113263120072776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084186217) (lf 1004403883113906214) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570256915) (lf 3506557) (lf 8560280123490093989908) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 136349106503696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136903762043081) (lf 9298140892434703007788) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130777) (lf 14496292924) (lf 16712130777) (lf 16712130777))) (node (node (lf 3959644179) (lf 878296495806578716) (lf 765703203366191142) (lf 3959644179)) (node (lf 94905178124557991190806554) (lf 927837185984806936) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585337444088922204) (lf 1080987063388209236) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658067577) (lf 5460866824533992112136) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 118756383490056) (lf 9463472261)) (node (lf 352291) (lf 1008913530458210348) (lf 118760409694268) (lf 352291)) (node (lf 110514274869385) (lf 102266124582956) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 747678908379611156) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887652997286160605194) (lf 3490139) (lf 7231862348601457147924) (lf 9887652997286160605194)) (node (lf 11611234469) (lf 123158389325908) (lf 11611234469) (lf 11611234469)) (node (lf 1728595) (lf 15033172052) (lf 1728595) (lf 1728595)) (node (lf 2056435) (lf 122606955495466) (lf 2056435) (lf 2056435))) (node (node (lf 29139004497941) (lf 9663963152) (lf 8117333094534983532580) (lf 29139004497941)) (node (lf 12416622771) (lf 7600896307069098344464) (lf 12416622771) (lf 12416622771)) (node (lf 104576584825608357357895706) (lf 7896134304032744914996) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332443) (lf 990899676537126980) (lf 8255332443) (lf 8255332443))) (node (node (lf 51129237069837) (lf 1008913529384468508) (lf 828755793951522858) (lf 51129237069837)) (node (lf 33538661785629) (lf 1080977167783411736) (lf 33538661785629) (lf 33538661785629)) (node (lf 843843) (lf 122608834625599) (lf 843843) (lf 843843)) (node (lf 3187075) (lf 7748299118475156291592) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 7305649320498383061004) (lf 4765048839)) (node (lf 1026915284114751620) (lf 1080962877555081268) (lf 7453376426261984362564) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 117659421818926) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846250187) (lf 945837291984273428) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301723143) (lf 3228003) (lf 8560090972305744085012) (lf 5301723143)) (node (lf 131403384971407) (lf 1117024662070427760) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089988771729391762) (lf 138554572243056) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461781422260) (lf 1004411580500721714) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 98966046916740) (lf 1008913528579162128) (lf 828752498637864996) (lf 98966046916740)) (node (lf 93696104730988573316399126) (lf 810733698323546136) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718605909) (lf 1135009369000935482) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889492573) (lf 108858899685446) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506840682645) (lf 12215148598) (lf 882798992701292586) (lf 121506840682645)) (node (lf 565315) (lf 102265050841116) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 74771019038728) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 6789167505832317108232) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3375389) (lf 972878683709046792) (lf 155659)) (node (lf 778255) (lf 14362894422) (lf 990910677223440434) (lf 778255)) (node (lf 56630687948871) (lf 8855247889082935050268) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274567) (lf 1004384090159480844) (lf 7047274567) (lf 7047274567))) (node (node (lf 79174032212100) (lf 3375433) (lf 972878683977482252) (lf 79174032212100)) (node (lf 58827831894059) (lf 1008908582051905594) (lf 8560280150977884684358) (lf 58827831894059)) (node (lf 1613965) (lf 119858981978166) (lf 1613965) (lf 1613965)) (node (lf 7449731119) (lf 1004413778584485924) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940489) (lf 3408249) (lf 8117450179329202356244) (lf 9731940489)) (node (lf 92487031319405306755432466) (lf 94567664025616) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415303) (lf 8855337969871575646252) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 1004423675531460664) (lf 16577781943) (lf 16577781943))) (node (node (lf 31338296188949) (lf 117658683621400) (lf 972888581192892452) (lf 31338296188949)) (node (lf 12416639157) (lf 16643981336) (lf 12416639157) (lf 12416639157)) (node (lf 16980353181) (lf 1135020364117213262) (lf 16980353181) (lf 16980353181)) (node (lf 909407) (lf 120960775348316) (lf 909407) (lf 909407)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 882780301003620360) (lf 7158066364012550996100)) (node (lf 6509830173) (lf 16912769148) (lf 972886383511781432) (lf 6509830173)) (node (lf 8486466154191170060422) (lf 1134992876326518812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243913) (lf 945832893937762316) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624254603) (lf 3293523) (lf 891789699281633292) (lf 13624254603)) (node (lf 1417261) (lf 1135017070347386952) (lf 1417261) (lf 1417261)) (node (lf 1695889) (lf 123158724870216) (lf 1695889) (lf 1695889)) (node (lf 1657395039200723048) (lf 1004411579695415334) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12013707411) (lf 3408255) (lf 6789149506826970382372) (lf 12013707411)) (node (lf 31339638579221) (lf 774698306382430224) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354476007638) (lf 7600896323561772761134) (lf 136354476007638) (lf 136354476007638)) (node (lf 17249018073) (lf 127550328660028) (lf 17249018073) (lf 17249018073))) (node (node (lf 10537361547) (lf 837759151358033948) (lf 828753598149492774) (lf 10537361547)) (node (lf 138001260044443) (lf 1008905279020367896) (lf 138001260044443) (lf 138001260044443)) (node (lf 1585337444088922144) (lf 8265123247394833252438) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658034785) (lf 630578718649188360) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10000375941) (lf 3195187) (lf 6051198665889813790732) (lf 10000375941)) (node (lf 1400995) (lf 927848737299611694) (lf 118760543928380) (lf 1400995)) (node (lf 128107668906183) (lf 117659287601196) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117024664621465828) (lf 801722103908155412) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 95118293082253) (lf 3293533) (lf 8560027921910960783380) (lf 95118293082253)) (node (lf 95119165653132) (lf 981902379597906006) (lf 95119165653132) (lf 95119165653132)) (node (lf 63228026200147) (lf 119861129461846) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880243) (lf 909820589593149482) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 774708755769425936) (lf 801730897652367396) (lf 46732801187861)) (node (lf 101716973625493) (lf 8265069165716397735952) (lf 101716973625493) (lf 101716973625493)) (node (lf 138003407855819) (lf 1080962874132299828) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 107759388057668) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569877) (lf 1135014318951071772) (lf 8560118005998136262698) (lf 51131384569877)) (node (lf 11658617006051033448476) (lf 138546787287064) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 106994141370981130044981282) (lf 630578720997998600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 6272631650169745866760) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355786375) (lf 3277117) (lf 738667311950757900) (lf 13355786375)) (node (lf 30239724199943) (lf 878304194132918326) (lf 891820485607211076) (lf 30239724199943)) (node (lf 12175328519692063694914) (lf 136351119769646) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930667) (lf 990873288258060308) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222795) (lf 3211625) (lf 7453313349478921994260) (lf 11745222795)) (node (lf 1433745) (lf 9663873040) (lf 1433745) (lf 1433745)) (node (lf 51132995624981) (lf 7600842279266732589100) (lf 51132995624981) (lf 51132995624981)) (node (lf 138555109966004) (lf 990889780932476978) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 1677910035) (lf 107212852920344) (lf 945846087204700196) (lf 1677910035)) (node (lf 101717107859607) (lf 981870486713761816) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 9298167921729048674362) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020102025499227422780) (lf 118760812568650) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8117288054694580748428) (lf 12483584058) (lf 8560280135584721895466) (lf 8117288054694580748428)) (node (lf 1614019) (lf 117658213859356) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1004410478170505224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 972870987127537672) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 882780298319200264) (lf 1204357)) (node (lf 1319055) (lf 15033720928) (lf 882806686598266936) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 9297996768450533867548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 1004393985764278284) (lf 16040927463) (lf 16040927463))) (node (node (lf 109960827576454) (lf 3244363) (lf 882782497342455820) (lf 109960827576454)) (node (lf 102816082665643) (lf 1116999922454822970) (lf 990902975944425546) (lf 102816082665643)) (node (lf 1695823) (lf 138550679928886) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 122610043355172) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715081) (lf 3506553) (lf 8117459186528457113620) (lf 10805715081)) (node (lf 133602945179827) (lf 102264245534736) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804116164759) (lf 963864884029325356) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440295481) (lf 107758515421244) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10330428896601853558792) (lf 131952334995480) (lf 990910676283916324) (lf 10330428896601853558792)) (node (lf 136351858475188) (lf 927836086473162776) (lf 136351858475188) (lf 136351858475188)) (node (lf 778331) (lf 9298140911126400680014) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 14496399455) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 8117459179931387346952) (lf 2483101701)) (node (lf 10805813393) (lf 878300894926897196) (lf 8117513249515194957880) (lf 10805813393)) (node (lf 40136939708425) (lf 8855446047466539712540) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 990868890211549196) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624500363) (lf 3359063) (lf 118756651925516) (lf 13624500363)) (node (lf 33538124898317) (lf 1008919579315667022) (lf 33538124898317) (lf 33538124898317)) (node (lf 1974473) (lf 13825114190) (lf 1974473) (lf 1974473)) (node (lf 17248952553) (lf 118758396649510) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013756563) (lf 3539327) (lf 7748380198661611896868) (lf 12013756563)) (node (lf 33538930286629) (lf 7379508356586416799760) (lf 33538930286629) (lf 33538930286629)) (node (lf 1794139) (lf 927837186387722286) (lf 1794139) (lf 1794139)) (node (lf 16711884985) (lf 891820484734795844) (lf 16711884985) (lf 16711884985))) (node (node (lf 14698111123) (lf 927848736091652124) (lf 1044926379994873894) (lf 14698111123)) (node (lf 137451504222362) (lf 927843783054671896) (lf 137451504222362) (lf 137451504222362)) (node (lf 15101272225) (lf 9150593986731289870426) (lf 15101272225) (lf 15101272225)) (node (lf 17249050849) (lf 8117197971152999383048) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 7231790286609372577804) (lf 13221666949)) (node (lf 10773348927599370608674) (lf 1008913530592428078) (lf 118761349333052) (lf 10773348927599370608674)) (node (lf 15638012101) (lf 136350985551916) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621449416) (lf 81370236289044) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11611119757) (lf 3408225) (lf 8117315071340380995604) (lf 11611119757)) (node (lf 11142328850567594852366) (lf 1135024766928781398) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222141603906) (lf 123159932829786) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980582643) (lf 1004423674591936554) (lf 16980582643) (lf 16980582643))) (node (node (lf 83418980840614172431630340) (lf 837759150552727568) (lf 8560090981101837107236) (lf 83418980840614172431630340)) (node (lf 828761849185206420) (lf 8265123208911926280208) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8191345281055680184474) (lf 9298140896832749518900) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 945864779774967878) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 13087637548) (lf 118758664798250) (lf 85837127663781805736280084)) (node (lf 516155) (lf 1008926169741606936) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 738665112055087112) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 7305649318299359805448) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 6789167508031340363788) (lf 13355901063)) (node (lf 10847144907794593103878) (lf 963877534855512118) (lf 990910678431400004) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 109963242962996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930605) (lf 81371108990996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7600842263877932630150) (lf 3260781) (lf 8560117993903508357140) (lf 7600842263877932630150)) (node (lf 1974445) (lf 79170474541072) (lf 1974445) (lf 1974445)) (node (lf 1531274456545771540) (lf 8043591158634331406380) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 8121147479) (lf 122607492759602) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691175955) (lf 1597464) (lf 90167201726500) (lf 3691175955)) (node (lf 828762948696850582) (lf 11543085080) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12839366271999406669852) (lf 8043708267617806041160) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599005) (lf 1044946171204460618) (lf 16980599005) (lf 16980599005))) (node (node (lf 990879889489035404) (lf 13423108168) (lf 972878686527619122) (lf 990879889489035404)) (node (lf 1613893) (lf 136349911810076) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1004413776705437704) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 6789203534629336137736) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 118756383096840) (lf 1204359)) (node (lf 1826971) (lf 16107462768) (lf 101162318004280) (lf 1826971)) (node (lf 127007486189767) (lf 927827290783072284) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911047) (lf 1004403881369075724) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3359055) (lf 76973062193164) (lf 2885787659)) (node (lf 129205167038635) (lf 109962102210632) (lf 8560280157574954451026) (lf 129205167038635)) (node (lf 12322920488879339913230) (lf 123157785346106) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 1044957720103157796) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812111379) (lf 3391869) (lf 8117513229723985657876) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 117657408552976) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061472918) (lf 1116987273641623596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693419988264484920) (lf 111057050353724) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1946378259) (lf 10940022812) (lf 990882085223497764) (lf 1946378259)) (node (lf 32439015923739) (lf 1080958476085461016) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 1135024762163740756) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 120953527591004) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 8117513223126915891208) (lf 4630618117)) (node (lf 1843361) (lf 927848737165393964) (lf 990893080339775544) (lf 1843361)) (node (lf 1477237857281671176) (lf 9298275991627431346204) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 136905372803303) (lf 76973062479884) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 15944059559941) (lf 3490135) (lf 6272631656766815633428) (lf 15944059559941)) (node (lf 59927477723173) (lf 119852807913507) (lf 59927477723173) (lf 59927477723173)) (node (lf 1974417) (lf 136353267253326) (lf 1974417) (lf 1974417)) (node (lf 7986896947) (lf 1044926379995160614) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 136352529055779) (lf 765702100633337892) (lf 1220629)) (node (lf 11363464596172608782356) (lf 8043591143241168617488) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 51133398212635) (lf 8043681235024925491252) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 945863680263340100) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 963877533110681628) (lf 990910676418134054) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 113255335444504) (lf 68723570860085) (lf 68723570860085)) (node (lf 942181) (lf 9298276029010826690656) (lf 942181) (lf 942181)) (node (lf 2105593) (lf 6789068426640514777096) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1543577607) (lf 3522871) (lf 6272631652368769122316) (lf 1543577607)) (node (lf 99517413499013) (lf 927848737702264884) (lf 14496399420) (lf 99517413499013)) (node (lf 128106595131529) (lf 102266258800686) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 891794096455729172) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973575) (lf 3514795) (lf 765693307761541140) (lf 1140973575)) (node (lf 16040452267) (lf 1117012567442522202) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222074355730) (lf 131956428636256) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980582581) (lf 122607492366386) (lf 16980582581) (lf 16980582581))) (node (node (lf 99516339626117) (lf 927848735286345744) (lf 7748461263454904713252) (lf 99516339626117)) (node (lf 65424633258023) (lf 9298239956233342550032) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 9150485882748046737466) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 990900776048754758) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 12080930868) (lf 7305793452179133595690) (lf 86322065875085)) (node (lf 2105529) (lf 94568469331996) (lf 2105529) (lf 2105529)) (node (lf 1892547) (lf 801715506838388744) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 8560027915313891016712) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13745036271623) (lf 3293509) (lf 972870987395973132) (lf 13745036271623)) (node (lf 127005338427527) (lf 1080963977066709046) (lf 990899677409542212) (lf 127005338427527)) (node (lf 8634058124478159274122) (lf 119858847760436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788191944845590572) (lf 1004400584444756004) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10035172900632860393480) (lf 3408241) (lf 909808493555843092) (lf 10035172900632860393480)) (node (lf 1466419) (lf 85771570872336) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 7896026213243641315372) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 891813887665029176) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 107214597963800) (lf 8117450188125295378468) (lf 12282159239)) (node (lf 1107986125593821334) (lf 12482723864) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103322218715) (lf 1008916274136907848) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056887) (lf 118761349439570) (lf 1056887) (lf 1056887))) (node (node (lf 778273) (lf 13826023502) (lf 7748515314347014651954) (lf 778273)) (node (lf 11953940559313576148996) (lf 774704903452196892) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908965) (lf 122610043125768) (lf 1908965) (lf 1908965)) (node (lf 3277077) (lf 972875385174114312) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90119) (lf 3424537) (lf 7305739390291907379208) (lf 90119)) (node (lf 188431) (lf 14362001443) (lf 972892980178993202) (lf 188431)) (node (lf 1026930679425286276) (lf 810733700471226396) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 74774039224328) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205138888510980100) (lf 3260743) (lf 972875385442549772) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 107214866645050) (lf 945864780647383110) (lf 8486322024707295297670)) (node (lf 13624713357) (lf 109963377180726) (lf 13624713357) (lf 13624713357)) (node (lf 7584211023) (lf 891802892548751396) (lf 7584211023) (lf 7584211023))) (node (node (lf 1224996691971768328) (lf 3539313) (lf 7305793440084505690132) (lf 1224996691971768328)) (node (lf 63225878437907) (lf 7895909104260166680592) (lf 63225878437907) (lf 63225878437907)) (node (lf 119311441748167) (lf 7896107278036934131756) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 118759604609080) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301653) (lf 113262784528408) (lf 8117459195324550135844) (lf 31337759301653)) (node (lf 66524279119897) (lf 14630469656) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980386013) (lf 9298276015816687157320) (lf 16980386013) (lf 16980386013)) (node (lf 1007727) (lf 1044957723190165586) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597579) (lf 3227941) (lf 972885280778911752) (lf 1597579)) (node (lf 1318945) (lf 16643981379) (lf 8560172056890246201400) (lf 1318945)) (node (lf 8486466157489772093634) (lf 1008892084881096732) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9076870068535266164902) (lf 891789698409218060) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3195219) (lf 8560172032700990390284) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 1008916280780783688) (lf 1044956067077619804) (lf 8633859947400709554314)) (node (lf 1695945) (lf 13422461000) (lf 1695945) (lf 1695945)) (node (lf 13577380161132323242088) (lf 122606687060006) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570453523) (lf 3539325) (lf 990873289130475540) (lf 5570453523)) (node (lf 1482805) (lf 138548129792016) (lf 1482805) (lf 1482805)) (node (lf 136904298930377) (lf 9298167914032467279916) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130745) (lf 14967046204) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107127819) (lf 878297595318222876) (lf 801731997163995174) (lf 6107127819)) (node (lf 102816351084699) (lf 1080959575597105176) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457348640) (lf 1117015860944044116) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658067569) (lf 6051162634893771505672) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 8560280116893024223240) (lf 10000343173)) (node (lf 417827) (lf 1080971124496269356) (lf 990899676335603772) (lf 417827)) (node (lf 14564270279) (lf 109962706092076) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899593) (lf 1004393986301149204) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887652997285959254020) (lf 3178845) (lf 7748371182666264117268) (lf 9887652997285959254020)) (node (lf 11611234445) (lf 131954482479188) (lf 11611234445) (lf 11611234445)) (node (lf 50033618231379) (lf 16107044948) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990867) (lf 882798991828877354) (lf 1990867) (lf 1990867))) (node (node (lf 46731190542357) (lf 10939924496) (lf 8560054952304818077732) (lf 46731190542357)) (node (lf 99517816152213) (lf 9297996761853464100880) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510733439179) (lf 8265069185507607035956) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332411) (lf 1004423676336767044) (lf 8255332411) (lf 8255332411))) (node (node (lf 18143888187405) (lf 1080953531236483100) (lf 7231952432688632627242) (lf 18143888187405)) (node (lf 68723570810925) (lf 117653516222488) (lf 68723570810925) (lf 68723570810925)) (node (lf 843811) (lf 14967046207) (lf 843811) (lf 843811)) (node (lf 3195139) (lf 972858892499451912) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 972867688861040652) (lf 9597689991)) (node (lf 1026919682161262724) (lf 1080971125033140276) (lf 972886384317087812) (lf 1026919682161262724)) (node (lf 8560262138234951729288) (lf 119858445107246) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 1004418175557320724) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301985295) (lf 3309923) (lf 828743699323617300) (lf 5301985295)) (node (lf 1071952929991475342) (lf 1135039060579942512) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1089990970752647314) (lf 138555109113976) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138555110080692) (lf 1004418177570586674) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 810733704834072708) (lf 1080953530431176720) (lf 882795691481989156) (lf 810733704834072708)) (node (lf 101717107957927) (lf 900805692213133336) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294557) (lf 8265123232001670463546) (lf 51133398294557) (lf 51133398294557)) (node (lf 68726792364093) (lf 122608834936902) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682637) (lf 12214362166) (lf 8560181056392919564330) (lf 121506840682637)) (node (lf 581699) (lf 109961632350236) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 74773166522376) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 765686707470549000) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 8117396129536604045320) (lf 77978150488493595035746308)) (node (lf 86441664369572614215221262) (lf 14631067738) (lf 1044953872751984690) (lf 86441664369572614215221262)) (node (lf 47834057990151) (lf 9297969746852769595420) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 738667311078342668) (lf 7047274535) (lf 7047274535))) (node (node (lf 900799099506311300) (lf 3424585) (lf 8117396131735627300876) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 1008913531397734458) (lf 990900776921169990) (lf 90068884478223274941366282)) (node (lf 1810573) (lf 123157516910646) (lf 1810573) (lf 1810573)) (node (lf 16175194347) (lf 945846088077295652) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940489) (lf 3424633) (lf 8560172037099036901396) (lf 9731940489)) (node (lf 92487031319406406267060242) (lf 95667175669776) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 119311441649815) (lf 9150485875051465343020) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 1044936275599810616) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 117660831105048) (lf 972892979239469092) (lf 31337759285257)) (node (lf 136901614297269) (lf 16912449560) (lf 136901614297269) (lf 136901614297269)) (node (lf 1135030266232520860) (lf 8043744299713359953998) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 122610312216668) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1089541) (lf 3162407) (lf 7453376393276635529224) (lf 1089541)) (node (lf 2214797329) (lf 16912449603) (lf 8560181064089500958776) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 8265105201110486532124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 1004418175020449804) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476787339) (lf 3342675) (lf 972892977628856332) (lf 11476787339)) (node (lf 33538124898341) (lf 113262784577614) (lf 33538124898341) (lf 33538124898341)) (node (lf 16174932169) (lf 131954818023496) (lf 16174932169) (lf 16174932169)) (node (lf 1657395039200706664) (lf 909818390569893926) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161191059) (lf 3441023) (lf 747687702123823140) (lf 14161191059)) (node (lf 33538661834789) (lf 6641611572038928285712) (lf 33538661834789) (lf 33538661834789)) (node (lf 136354006221000) (lf 8855274920576303972398) (lf 136354006221000) (lf 136354006221000)) (node (lf 17249018041) (lf 127558314950716) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550643867) (lf 878304192388087836) (lf 882796790993616934) (lf 12550643867)) (node (lf 102816283967642) (lf 1080962874132037656) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101305049) (lf 9298140915524447191126) (lf 15101305049) (lf 15101305049)) (node (lf 8657969249) (lf 7231754255613330292744) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11074117765) (lf 3227955) (lf 6272559594774731063308) (lf 11074117765)) (node (lf 1466531) (lf 107214061338670) (lf 1044943972181000252) (lf 1466531)) (node (lf 119310502125705) (lf 119858310889516) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992019110461640) (lf 1004400583371014164) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10537279629) (lf 3342685) (lf 738671709997269012) (lf 10537279629)) (node (lf 1433647) (lf 1008923977362178134) (lf 1433647) (lf 1433647)) (node (lf 50033483997203) (lf 123159664394326) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315731) (lf 1004418177033715754) (lf 16846315731) (lf 16846315731))) (node (node (lf 83417800140907063963435012) (lf 878296495001272336) (lf 7231925407792333471780) (lf 83417800140907063963435012)) (node (lf 12416622757) (lf 981863889644453904) (lf 12416622757) (lf 12416622757)) (node (lf 120410684874907) (lf 1135006070466052148) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 122608700719172) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 11543085091) (lf 828755797172748330) (lf 51131384569869)) (node (lf 11658900734477227884572) (lf 981902372551442456) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1892581) (lf 1004379691844468744) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 6789140484234552836104) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3326269) (lf 747674507984289804) (lf 11208351879)) (node (lf 56628540203047) (lf 900827140072210486) (lf 972888583340376132) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 138550143057966) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129722712109) (lf 1004423673115541524) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13892706443) (lf 3309929) (lf 7748461254658811691028) (lf 13892706443)) (node (lf 1974447) (lf 783705503086870544) (lf 1974447) (lf 1974447)) (node (lf 46734814781461) (lf 6715425585324827770924) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 1004423675128807474) (lf 2023543) (lf 2023543))) (node (node (lf 1677910023) (lf 286744) (lf 118758262145060) (lf 1677910023)) (node (lf 135802102669479) (lf 1008892084880637976) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 9298239979323086733370) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672121417788) (lf 122610043666506) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990879889489084564) (lf 12482797626) (lf 990885383758381098) (lf 990879889489084564)) (node (lf 1630403) (lf 119857237147676) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 891787499385962504) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 8117333079141820743688) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 891787497708158984) (lf 1335429)) (node (lf 1826977) (lf 15033172035) (lf 118759604322360) (lf 1826977)) (node (lf 98531217821732469624815622) (lf 7600959364060951412764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 1004396184787566604) (lf 16577798375) (lf 16577798375))) (node (node (lf 109960827576452) (lf 3260747) (lf 118756651532300) (lf 109960827576452)) (node (lf 96218878664843) (lf 1135009371618508858) (lf 990910679370924114) (lf 96218878664843)) (node (lf 61028197556295) (lf 109963645616186) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 990882084351082532) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187977) (lf 3187075) (lf 8560181044298291658772) (lf 1187977)) (node (lf 102816485367955) (lf 109960827043856) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798002144061571270) (lf 981879282807242796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693423836756623464) (lf 122608700391484) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10330428900450345598984) (lf 131954482479128) (lf 1044953871812460580) (lf 10330428900450345598984)) (node (lf 1531963) (lf 94563637493784) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 9298167932724164952142) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 14967046252) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 891787500258377736) (lf 4630585349)) (node (lf 1319069) (lf 837764099630121004) (lf 990910677626093624) (lf 1319069)) (node (lf 57729259986953) (lf 9150593952646429409308) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004680) (lf 1004423672578670604) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 8560280119092047478796) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 1080977173353726030) (lf 59927477723179) (lf 59927477723179)) (node (lf 1646737) (lf 119860592590926) (lf 1646737) (lf 1646737)) (node (lf 1974505) (lf 122610043371558) (lf 1974505) (lf 1974505))) (node (node (lf 14161240211) (lf 1335363) (lf 972868789983297572) (lf 14161240211)) (node (lf 33538930286613) (lf 7600869285471334072336) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398278219) (lf 7896134300734210031662) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956054201) (lf 1004411581708681284) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12550627467) (lf 85767544397852) (lf 91266713354278) (lf 12550627467)) (node (lf 1126002723126591642) (lf 109956800512024) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9445746397716005191840) (lf 9298167939321234718810) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105597) (lf 8559919828922833928200) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 972858892767887372) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 1116999921649516590) (lf 1044950569250865212) (lf 10773348923200854310916)) (node (lf 13490495625) (lf 138550008840236) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 122605479100436) (lf 1925227) (lf 1925227))) (node (node (lf 6346382602072256233604) (lf 3440993) (lf 6789167512429386874900) (lf 6346382602072256233604)) (node (lf 11142328850567594819598) (lf 1008926174237950042) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102157552558725185994768402) (lf 131956025983066) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712097973) (lf 1044957720505810986) (lf 16712097973) (lf 16712097973))) (node (node (lf 83418980840616371454885892) (lf 878304191582781456) (lf 828752495416639524) (lf 83418980840616371454885892)) (node (lf 1499191) (lf 9298140877041540218896) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 9298167918430513791028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 1004418178912763974) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 11678277678) (lf 990885382684377130) (lf 85837127663781805736280076)) (node (lf 516151) (lf 1135026961187029016) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 1004392885984198664) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 7748371176069194350600) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 765688906493804556) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 981891933365026870) (lf 1044953873959944260) (lf 10847144912192639614982)) (node (lf 14698537163) (lf 113261777895476) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314408036) (lf 122605479493652) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1187857) (lf 3342701) (lf 828743702544842772) (lf 1187857)) (node (lf 16174653585) (lf 963849490866044944) (lf 16174653585) (lf 16174653585)) (node (lf 1531274456545656852) (lf 8264952087519248678956) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 8121147447) (lf 122607895019576) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 107213926793240) (lf 7305793448880598712356) (lf 5838921751)) (node (lf 1107986675685277862) (lf 11677319192) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12839492374438441861148) (lf 8265069196502723313736) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050845) (lf 1044957722653294666) (lf 17249050845) (lf 17249050845))) (node (node (lf 270363) (lf 13422362691) (lf 118759201669170) (lf 270363)) (node (lf 55531042054213) (lf 138548935098396) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693637) (lf 945830694914506760) (lf 7315693637) (lf 7315693637)) (node (lf 3522833) (lf 801715504489578504) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 990866690986704904) (lf 1335431)) (node (lf 1237135) (lf 16107044931) (lf 7305793459875714990136) (lf 1237135)) (node (lf 127008023060679) (lf 8043708243428550230044) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 76972189777932) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033271307) (lf 3457359) (lf 7305793435686459179020) (lf 5033271307)) (node (lf 102816082649227) (lf 109964249694280) (lf 1044950569519480914) (lf 102816082649227)) (node (lf 13893198023) (lf 131953878499386) (lf 13893198023) (lf 13893198023)) (node (lf 8855513644349823500462) (lf 90167202013220) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 3416479) (lf 8560235087493820203028) (lf 3422724115)) (node (lf 8929061901273753084066) (lf 119856431841296) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 1135001672419541036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 122609103093820) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946378251) (lf 10469531676) (lf 1044925280752042020) (lf 1946378251)) (node (lf 67623924949035) (lf 1135001672419213336) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 1008926169741606996) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 122610311331932) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483200005) (lf 3309867) (lf 8560235080896750436360) (lf 2483200005)) (node (lf 1335331) (lf 94563637493795) (lf 1044936275868319800) (lf 1335331)) (node (lf 13490512069) (lf 95669054717996) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404873) (lf 122604942622732) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 24740957921293) (lf 3539287) (lf 6567779561946705330196) (lf 24740957921293)) (node (lf 59926403915789) (lf 119857706909780) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101141137) (lf 138552290541646) (lf 15101141137) (lf 15101141137)) (node (lf 8255332435) (lf 91266713640998) (lf 8255332435) (lf 8255332435))) (node (node (lf 15944596496403) (lf 107212047581200) (lf 7231889378995314442276) (lf 15944596496403)) (node (lf 11363464594523139899412) (lf 8264952072126085890064) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 67626072694859) (lf 8265042163909842763828) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615731) (lf 1004418178778546244) (lf 8389615731) (lf 8389615731))) (node (node (lf 1286173) (lf 981874339434151964) (lf 1044953871946678310) (lf 1286173)) (node (lf 33539064438813) (lf 963883575726948376) (lf 33539064438813) (lf 33539064438813)) (node (lf 827459) (lf 9298276037806919712880) (lf 827459) (lf 827459)) (node (lf 2105585) (lf 666607515668217864) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2617319431) (lf 3277113) (lf 6789140486433576091660) (lf 2617319431)) (node (lf 125906229502117) (lf 981883680853491747) (lf 1044956066809086012) (lf 125906229502117)) (node (lf 15638143177) (lf 109962840309806) (lf 15638143177) (lf 15638143177)) (node (lf 7181262891) (lf 1004411578487455764) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 3539297) (lf 7231925398996240449556) (lf 3154255887)) (node (lf 11745419407) (lf 1080987068958376032) (lf 11745419407) (lf 11745419407)) (node (lf 120410953375891) (lf 136354475212896) (lf 120410953375891) (lf 120410953375891)) (node (lf 16711983285) (lf 882803389875388466) (lf 16711983285) (lf 16711983285))) (node (node (lf 810733704834072708) (lf 107212048072720) (lf 972878685588095012) (lf 810733704834072708)) (node (lf 65424633258007) (lf 10469212184) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332555817045) (lf 8265069188806141919290) (lf 53332555817045) (lf 53332555817045)) (node (lf 9298289549712696230074) (lf 1004423676470984774) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572230805) (lf 12080144436) (lf 972885283060613162) (lf 121506572230805)) (node (lf 2105505) (lf 95667980976156) (lf 2105505) (lf 2105505)) (node (lf 1892515) (lf 1004400582565707784) (lf 1892515) (lf 1892515)) (node (lf 3260681) (lf 738665112927502344) (lf 3260681) (lf 3260681)))) (node (node (node (lf 40133315338247) (lf 3342661) (lf 8117333081340843999244) (lf 40133315338247)) (node (lf 819750800901554310) (lf 1080971125167358006) (lf 1044942872938086468) (lf 819750800901554310)) (node (lf 1663173) (lf 123157382692916) (lf 1663173) (lf 1663173)) (node (lf 13429788193594314358828) (lf 1004403882979688484) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10035172900632860393480) (lf 3441009) (lf 118757188403220) (lf 10035172900632860393480)) (node (lf 32439284441139) (lf 6420169578360718196752) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003799) (lf 7379535393577343860780) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130803) (lf 1004411580903374904) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642887) (lf 107214866432024) (lf 8560172045895129923620) (lf 14429642887)) (node (lf 1515577) (lf 13422362648) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 8265105225299742343240) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056879) (lf 122610043732050) (lf 1056879) (lf 1056879))) (node (node (lf 221207) (lf 688163) (lf 972885283597484082) (lf 221207)) (node (lf 97926681115941660810297348) (lf 8043555121041219354652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 990866691188293640) (lf 15638241477) (lf 15638241477)) (node (lf 3293461) (lf 8117369107938839773192) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p38428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16742cf84e0a7af188c30f87a28617091c18553d589de409a9e9c3f3025e13929e8c7530765431e9e890c709d6432a9e8c4f109de46429afc7b326bd4f3e3db83e0a79b0fcc27253cb8c1a018431b808911de1f8646887e0a7930fbc226861908554f1e125861b05014f1606f82d68c23184435e835d11d3173413b87d711d14f0e11a858d277d4f063a983b4a77f06bc0f853bd8cd202d415453bb8f4a1db2134c2490c0a0d2413453b98be618da9dbc69b0d2e17b21fdc3e507f54a26122809d0521499e9449277086e499a9d1c2b927454ae695c8466a51310e421a9288a76b42340c79056a76710e42f983fea763014c0af53af8f321e4439d53ad8f4e1db29d5c03d27494ea636286c907614e9e12280a505214e962fb8400a74717dc32e83e5048a027401e82911072100243ec8d110f94e86303805704cd1ffe46887fea73f1ad435887a284c3013c130539d809e09a29cdc87f100321c4400539980ae09923afc5d90bb61d7a95dc62525754e5e0a681d484fb1e6c13e82e691cb1f0411e83e0908b1edc3bc483d8ac22e1a3f9c2330f5e164c34483d901be0e5c46988d91256240c40b884512521fcc480939505ae040c08286ab0d5a0a24307805f013a00c432e85f1052220fc41e88d112121f444728833001e173413b81750df6083c3c7819b0e7a0ed29cac68907b2037c16a5393923a247c47e53918d1219d4355538f8b261ebc2d5538384920d4c9c1538da5e2208a9c5d3730f621e8a9c4c3ef0b42167c2175387814a0a3a425c91710954e16124834d2707014c1335381827213a21b0c3d706c14dfe3ed8876a6fb00dc1fe4283849601dc1708282a6f70b249b25379925621129bbc5930b56074c9bac8d5101f247c40752f9a5f222729b9c74f0e9a17b29b8c24b05054aee12592baa6df17f4399864ca6db1d442c28778a6d71a2435648db91ba236a9b4c60126cf0b2c9b2c04f04c94d8e3a581a907414d863ad935f8d1e1e8a9aec59d0eba1e8a9adc6d302720c820fac6c30bda1c0437441f383e608440fa53458b9a4d1433e5359823e055a9abc5f504b14d563098065082d4d4e958932d810e246641287db92321f6a08ac11526594d46999908ca69f1d4c3d1534d8fa6209a9a5c88110e94d2615d9216a68f17542e7844b08554d16478891711c14d0e120803b057e096a9a0c65b0cf14cfe32e82b90cf14cf608b808ca677043c046533781ae07740f18224a6670b0490b48f387fa19f4448c8790fa7242447941158bde1814301915f24460f940218115112220ac3e9887d07f92246302915f0c06488c02185ef11224ac2994d0f10676485a41cd329107122463028257a2be4c9c91d4115912218148af86032446010c120923b0bde17542e78431086610e4916900d00da10ac24f92310cb6045412b9327857a485a448c60522be180c911804307ca17bc44883fd08624cca448c60522be48ec99386032446010c2f787c590fa1f4c41592b0822b20ac3e9887d0c0a457c301922300860f942f787c521e20ff430192230bfa48e42eb85d50b9e3c242188433087248b4806806d0856011c251802d25e6045404747c590561f4c43e88230f8a2244302915f0c06488c02183e50bfa48e42f785d50b9e4cdc91883fd086210cc21c922d201a01b4215849508e2027c8469339808a4c8299bc60324464cdc2788481246d4cde302915f0c06488c02183e50bfa48e42f785d50b9e0ffc2188433087248b4806849f00da10aa99ac70f03020de2999d32d0036004c21c900d2663045c048532f90464ac2996c5fd24714cae4489329922e21d2993c2b3057e472c055908ca64b006c0098090a647224448b8822a643043c047531f8da21d74191531d8e1e060428d531b845a083c2d488171256234a98cc76d262f041448e891f0fdd4c560ab931390521ff647c87fc9033151410788c3123e2062988c891122e1f92987c7230e561e8a986c71f2617202c46e89148cff119404a41698c02098a0b1c169002a058a04bc0ab01ad025604b8011012919ee33f85bb0cf54c2632d867ca60f02ac16c82a6a60b057c01192f30222035a979c12b0252089241bc637105f4bcc4174083810602040708836a607168434e84a4a6030adc8a252ff894e2e0295bc24f06964ada41bcb81094e2dfa3ebc7d7106d4bf641a888991a2222296cd2d910714bee3c786ad12524be649588faa5ef245c44848818f8a220297ac12d02c94bce48b88eaa5e3245c41c52ef856e459a976c32702cd22ae441889290c31f5c43047cf8f9e22aa476c60d08291f263e488eca5d704bc0b052e980460582441c7c911054b9e2548532a5cb09241a68260a5c7180413252e187da101a96fc3ed08aa101a96ec67d25b7224496cc91711e14b5e3d386ac9063246441852d58d6e193a969c24904c14b46096816691331f4c44c52cf8f561c6a132c24904c94b3648b882e909f213c965c90910794b261248268a58f1ea43d78676a58b041c961c8d92583240c3f952bf82f605fc01652bd82fa05e401652bb80ee0a12376c343025a0c82373c6ed0ba61b9a95cc42d094e10ba95bc12d0d920c8295ac213043207c2959c215043607c2819c433087240ca958c24104ad4abe3c892ad835e0eca955c04d02cd4aa695492ab006200d482652aba5523eec01d8fa4a55300cc01c803f1f4d) (ReplayFast.packedGroup 6 0x5172a2fd45f0935518e3d394632829512e3a1891f0d120a2c47d937910c6512c16a546583761d742ac46af828e0752354c6af0efe1aa2a31c8d511b223e4480876f0f0e1aaaa30c04904cd517e2348492a8bb50549ba81d6a8b7236c424545981c2126aa2bd2c1020951563d78687289a1ab2a29c5fd0ca151463a88558a89f1a1c205849ca78b01249e2544da88616b221dc40b0875512e10083a2a893068c3a09447898e150aa22d4292887236c4825441a6d650fe3fb8104a87b22743f6543b822e0252a1cc68d05ad50de9608810a86b1f3c43d54338e82150aa18d3930edd50bea14876f284723e446a540ba82a50169618104a79700549e653c58c02099a9d9c7d511a54e96033806904494e461038104a58b4b14a0a5387841e239a483c1030d561fde3fb8906a6fb011406b9377803602329afc0e102094d5e02492d2a6a71ea42b79428a66f04e43698322a60b0134982531b809a4cda983c593263523ce1f288f2926b092ca1149338dea502a308c2430c2124c621b93ca925f08b49bb492b806a4d4a2d4c7ad0b51247e3d39390923b1654a024917806e4eca488c74f26bd24261ec93c492070f949d248ed87ca4df246ec65f270d23461f388ec918b09049ab4873849a4c1a129c24104a50b561ec82d4852309141484293848a0a4a147c245051d11d61f4847488230f9c208441787ce105a1b1c3d706c509de121827684e7090c1394275848609d2138c24304e10b5e1ec82d688e30fa4238436587ae0d9212cc24104b10956120825484b7090412d430f848e0c3a186c24706190c26123830887fb0f941fe43f987ca0fe2200c3e5080113661f584d888270f9c209441587ce105220cc3e7083113561f584d489bb0fac26e44d787d6135a2a2c5950a89126e2cc849a903721cc40d486790e6219a42ec87310b9214e43988528fef21cc3fb420f91ba083a409c8dd1025228646e88a090e3237446247f591ba1fd2405c8dd1015003e438800e90df21c4437482d90e220b23f5c8710fd51f8e43887e28fa323443e848cd91a223323f4c8d10fd122b646888ac9203240c480489f9206227a423c903108d22ce48888b290a3244442848b9922222e2447c911111d23e648f891c9187247c46148b1923e22c2421c91f1085238649588e08fab24ac3ea48c19256230245ac92b11692276495889c90c724ac431485592562152465c8f9119521b647c886c90bf23e442f48c99212232244ac909112921ae484886a8fcf24243f34821922e20823e1c9170f85229648b88a48f1f24c43c7492d926a1e3a494c92d0f1d239e499878e91c724bc3c748e192521e3a2e6c8e30b99208647085cc903f239c2e6420f903e083a40ec81d041d206e410820e902f206c10747d5902e083a007c7d5001d1f463e8800e8f9b1f3400747cb8f96003a3e3c7c7001d1f0e3e1800e8b5708b42c985ab11aa247c48e942d8e861db2a15c49f08f90e961ea83a487430f541d043a387aa0e8a2a1c5950a85140e2cb85028a03165c28045058b2e141224ec599093911be1f4846e88e70fa4239446d87d211b226dc3eb09b550a62c985a88b4b164c2d245a78b26169aa0cc24d2831101e1f68406a7bb1e6c9ee53db84964f6a9e1c0cf27854f9e1f993e6a73b09249ce426184920982a0ac233271d4e9e32f93a684fb03c413e53818da64e029a1c5f926854d1e0369346a63f093c98f536387aa4d8a0b4c24902d14d561f39354a5cb014c97242678492099a131c24904c512962d084a48547093415142a7849a0a9a152c24d0549154e2ce855288fb0fc423e46ed849e1bb2270c3f309c10a1612582848503092c140428784960a1a154c24d05510c76127831c8643093c19044e987e613a2271c3f309c509fe125827e885b0fbc216451f8b3e147a28ec59f0a39146e2cf851a864b093c192431f849e0c7a191c24f06450aae12682aa885f0fbc217442b87de10aa213c3ef084d10a61f7842889cf0fcc27345178b3e145a28cc59f0a3116de2cd85b68ab716742ad45578b3a155a2aac59d0aa915662ce8558a7d70fbca0a53d987e64f629dec24d277917ae2f593eaa70718149c153a184924e8298ec59f26394d6e127935aa84f064ca12c8d7100f24444035423a5760a1430d846685071894141542180820ffaa0fc15727360ffa45ec8dd1179215e4888856a83b06bc0f5541b84fe0a0400885cf04cd506616d80af054d505e035807708cd505603b8625085d504e07880ed00590ffe1f283fea82300642ea8264a81f1774010937089cb0fcc272540d83420752a05c7ad0b2e501426388c1118624ac48f88d3116e16a40fc8502a8131eb42b68fb5280f08b446f81d5102b21cc40a540583521d2c2638542a8071d4c1d8540185420ec29ffd0c722f24314276917c8b5b164c2d644078096101a9fec59f0b3614a29fdc61b0ca14fe6348868f0bd94fd646b890f9222243a7dac593045a15b42d440cd819a07ca7d2d3f51f6a07340e78fa49f6b3f240e48fb4a7ef186c32653f59f7e3eb40e5901ea7e701ac023808ca733181c9cc53f187ca01040aa939b07fd1396369813909c94fbe02693ed858e025a9f5c5dd00420a129f4c04900d60232420c87110814f9e09784e6a7cb0064010808ca7c7011c0b093e1803a02329efc59f0b3614b29eec7950ef14f6e0358284a7b3)) (q (ReplayFast.packedGroup 6 0x58ee01a92b0ac73183431a563780d6584ab1ac01125c158ceade883f907e1fa4ae0563183925702b17c6c72799586e32d961aac5b1d9caf3562b84b258a6a4a83fcac4f1cc43255625a6fe0ffab11c03707fe4dfc0435621806e21fc43b87e30f9202241c293b8907320e41fe561f8c0a0d4c964561d80220992b0dc6a10cf1586642b8816ac2f049c3e15615821e584e023961188c2023ab07c1732aca58369858192ac17151c27056018086580412c560980c20222b03c5e10dc958160089603803a0592b00c8250f9256b2affd4ef04b157deafb8258abfb01840c78088abf702ac15555f9813a030aafbc437105657d643e88ecabe719a405a82aa8b9b173431b55f18cba2082a5bc65f08e1216ea5b885aabdf17d4a5d88c4abdb246495855eb91061f1a456c8ad105557a63e8882aa62700fc19c818f2625579e2fc825b269a4c22af2c7130a65578e2fe92d4abc3027caefc82b0fd2031aaeec6dd0a65576e3068410abb3029432f8472abaf027c06355d58a0e574e2d7852a880f180c22b8406a64301b499055d180260aaaae7c6c70dc5573609c86d30649572e2d78532ab9323ec35655c78c0a0992ae2c2a5054617440098264ab8707245ee55c1813a031aadfc2c5259156f61cc865d251156ee1cc830cab731f9c41355b783d24aaaadac0ab05454c4e0aa9313118956ce21b860d2b63018420b55af807e05549898258ab5b10cc30693b8ab57141c9e94bb18d82049c26c4bab975615845d855a98c06116c20355a7808e180c22d92e0ab4b16343bc55a3802a099aad0c45d0bfe101aacfc6c727cd5676024959b8c0a099aaccc6c9063d565e34486aaaa7b0f543a188e08d9b1b44366476f8e861dbaa61c6f50e2d4d4e07394c2917715843a087a9045a4d4c1e4947c913f08cc070953d0b5908d6067823503e11dfe07088bb116a227c469849d0efe560aacac05f006e02249bf83faab2708c4ac8c193100e235c2d6553383761d742ab40eb8f5254ca074c0e901d600b2ac7c7bb2b0d56363a183a0ab171c341be55898f521584a145587847216da07fc22b11a623643ea92c1038203faac2c23329e1560e11985acab031bf40bb8362aaff05cc37a8502aafb2e3c33a8b8aaaf715bc6655579a8461dcaabbc6870d5555d64808810aae71e1c3535571870a05c437b8362a0af07340e7905697ff15842b78bfeaadf18c4673556d8cea1dcaab5c1810a3d2dce2b08b72aad31d04a1755678462065aab2c6f50e3533f60b8817319f904ce09b81330449558e22b804b012555860f893bf035a0aa2aafc7ad293308c4a4c555d835e0892aadc1af0769538e04294e2aab354341fe5557835e4f42aaac6c90dd119560d18567272d194e32985cf0ca9554e070822b2aa34d4caa7d2c3020553b63d7823329d95376a6e8102a92308cca488104aa9b011406b53b38b2605cc9d985acaa97017c13b5549810a065aaa3c14504520752aa2c22d26a5550e3a0876ea63f1e6498f8378aa83011c047553f82f20dd2a1fc0df287e247aa9ec49b2a77227c46c553981aa4efaa9bc2ff26c554c62b582312a65249e0bb953090a7214c493553583021472a99d47d285154c62cb83d50dfa0bfca97c36110ba24b2a17c7a9285d54b61f983f10aa954ae0d781eeaa5306e42ac41c5a582071407f55278f4e08ac33a80bf120d228e40d88a2aa4b05dc37e9386a86f0414a1b81d4aa4720540eb552190262192a8fc807102d518e33a9462aa3b013404b551b902a1db2a8cc04d01ad16ae2b785aa8b9b1f242e654b5893a126c30694b508e5545e0d283a0aa2b030ca89c7eb10fd5446148805f2a1f1f4441f550d8c6e542e3e48876aa131d6c14e83b4aa0f4e940465505a84650a2a6ac22d028e53547da5503836215fc0f8550183760ecaa7fc5d10bc21ba2a7ec60504c551ee15382a30cd251eaa7dd2d304c6004c2e882a6a9f322e446b54f78bfa1ba2a7ac14703a553ce46188d4a9e3038408154efa92a0ffaa76c68701c2241aa75c05304cd53a645a94e791a616b2a72c1ab035a00b2a71c171032d53860d881f0a9bf08941b882e6a9bb4b0440e54db84d60deaa6cd4970209535e0d793c0a9ab50940cc54d38c061ba2a5ec68901be234c46c9379258224049ca94bd020553463c987990ef1533e3f588f6a99b03540f993bf03e21de40d6874f2706532e15582cca9931ed4a63c7530ef1531609781648e0f1c1c3d154c38d1a126a366c6cd0f45530634682d4a97f08dc9df54bd85721aaaa5dc63729731f2441254b791b616b2a5ac899103d52ce01e80c6a963199c15554af8f32146aa56c7510afa1de2a55c0df0d12241aa54d43d020551fe1e1947ea94f037c08154a58f3e0b9aa51c7a92851528630192e0a93f0214082549d827a0642a26d44d0d55526e1198085293316b4a128196a92f201c3f85495905a21faa49c085020e524696185aca91f4de43f64299853219aaa46d2bd06f5522e073849ca91315bca4254878eba156aa42c22d017e5054a2e88d904024b0408154838816520637e81770a0951fe3a1856f0f5251f646a88f90ed951663439458a8f706ec2ac4815902a249aa3cd07d057e47aaa3bc1d7286e040aa3ac06b26e151ce23b8554a8e3186c9b8546f83621562a36c687093551ae312842ca8d317e415f934328cf4d3433e545d845a) (q (ReplayFast.packedGroup 6 0x14aa40cc7af289913ee05c84928997018c301805525c210c42298457087e12dc25a8f6f27b20fa404f8f8f1efe13ec7cb8dfd1eb617c432d803100c21834b2288191136221420b84cb001e09041228e9517a63b4240cc8950fce206227dc09f0b36167c2ce85a10a6e367c6c48abd1b322d3c6d0823301c21a1c3d78f5b07d2164427d8dc71f2e16b42f8865b11a6227447086bf296930969ec80b9042e08742ce8e6f1cc607b473385371c0a30942758e5b2dee39aa702ce051cdd38ee3b38e569c0b073c72b4dcb8bea00ec12d4d9d8a6e59da40cc7d31031308e364812d06960c8a5e9c2c52dad206604f865b2c8a11cc40c82ad057e2f3eb6b8e909033027cb20454186ce4ada29cc5fb2d051266ae095131205125e11892c7092d039648788e280c73e4c03196f71e95018e79780631d3a17ec0218f930b36167c29687351e225bec19a8fa3057a58a412d4063a7b23e1c03184eb1f365b3c73996fb2dae014c1a982ad02ca058c09681bf03d23bcc71d8f2f1f4600f42fb83fd2c6621fc76b87eb17ae5bcc063406381ca018c01e8041008638ec7398e9d08d70b2cb6b40e58bee3e8a031d6fb27b23e1c2cd859f07fe21fc4168f930a5a1cd47888063023204840938e731de60d2c0b280531d3a2f4c12c40639f265becb7c83ff10ea11acb7f8f630b3e4f647c383eb0b3a16840318d89157a3664071840f0f86039405080a32de903962ce859f1b3203941188dcb27661ebc25a8da0881b237c2d340639f265bec1ff88752dfe3d8c9ec8f872e0214e407296f908d608c42cd859f0a5a1cd478893d91f0e372c2c880630a6e12642d3846111a638140c487d480c7039411888a511024f647c383eb1b9616447bb8bd71dae0914071840d09b2170c35d86c1082e3bcc2a086bf00c620622a0c59f0aba15842b18d9d18461b74a6b8323025a2f3a206c3eb09a2103229cc5390a823e6ab7ad6f51eed5c062d08cb4882b01943098414adff111cb7c446b8b363312206c59d0b42103c20687c310420264235865708fa3ddab7ec58d03dd5be62cd859f2df15bee2cd859f08625be62958f92adef166c2cf84530a5515062a081a91eee2f5c2448ed71f464e8c71d56f597ae3b5ab79c09f1eed5bc69fa871eaddf06fc0b156ed82e608c43d496eba84e50a2b74c65b11521f3c44a887b08e6000448156e780da4e22b72c60300aa5b8e22992e0adc3167c2d0806d088a10a2b6cc0b9042e08742ce813d039607b429b84ed184953062f084e8985b166c2ce8c2d1b46158c6d44bd78b3a168457bc0b50cd211f24c4c6c9064513f63b0858e892f13f427d8499092e4e1a41ec01b01ad03967c9859b0b3e14ac41e8f7701ca111c7b1483d890220f2072caf727b23e1c5eb8f4b01ca38ec2cd859f1f2614ac2188fa3013e00f41f585f70cb60ff443a887d25ee5a3c239840d098e13444c4881e97af122c41e40e5891e20f2071c0e301ca1f0a41ecbd71f36167441e8f9b0b361674b6c8bd497af3e6c2cd859d2db62f5ca608bdaa703167c2ce9380adbf167c2ce85a1084e10a42ec801b08f95b7602187c508015b6e3ce87970ef12db65b696db17aa15bc5eb56db8ac615a45ed56d98aca2f2aa60c55f17992f4e19a8f2e97a31b243754bcf842e08740f74bc781ce530257bcbc715ee3e6c2cd859f0b3a2f3c2af8bd095ef166c2cf855d1f2614ac25a859f0b362f442d08bbf17a61a1c25b96cd15ed5b5e029961e889f113cb5d4bc78b3e2f1ab6ac22d2da75b2ca1456d18b3e16742b0856b1b3136be2cf859d1b3a157c6d756cf89de4f647c356cd8f5e5054b65d4430d595b2603596c7808e4cf2b60c59f0b3a5b029d8c12d27615b1638993dead8713bc71793d98d8e4f62b60c12f09c55afe389852cad7b1cd4296538187e64e02714ce2927d63852b5dc06d08515ae63d48772ad6f1ed42c59586ad6b158461256b38eba06ec1da56b18cb6594e2fb9652a8d701dca3556af8b2615ac2d48b73a7ea1c6a5b6cb6d16e62dbab56c7b90e754d3e3d9934ead5717cc26186a107f25aa6a858634ad4f019413a56a58e721942b22c09f2c895a8e1588ff2ad430c344279288ad3f172426d569d8c3210aa98ac2bb26295a6e3a88552a62b0cec0e4931504b55a6615385d926e15a5e24a968e824b027c061409b87d6049404d87c2ad2b1ae43d196938a661c0c295568f813e5a3ab48c60d086e018420a568f8cb611c2944c65d05724a22b46c36705095a2e307954aad13183421b8636ad0f20c43e3568586ce0c82ab5c70f2ad54e3604e82b105224e34b41c04304b54b7604f865b25ba11c2b40c03b006a3ebab3cc127065e0c34b3c825aaaab0d2caaa567fa86a1002b3ec831104959ee02185fb080159e64258822acef049c36084daaceb0264155567386b20e2ab38c5fb2ca3010cb28566fac92096ab36c439011159ae32e867cacd31cd437456678e6a1b9a6b6cd691ada158c60a5665873231caaddc6c12b75598e21895caacc317442f086e2acbf118404a565d8fae21fab2cc18f2cb1596e9668274acb310e49f856578cba19e2b2ac5db0ba61942b29c401112219e2b28d64904b14c860229320ac9f01b4047564d802a0074998564b89de1002b24c82b10fa1002b23c2bf2561591629b8472ac8710e41fe534da69a19e2b20c0c72c7f15a4984563d8bf2) (ReplayFast.packedGroup 6 0x4e26302834928c1116e27795a91e210346068803f258d0346017860f0c1a113c756806b0c5235b401c80411c523c4422d939901a202426edc60f0c1a3bfcad38e471bb63ab411087a106f218249ed859b0b3e14ac307860d1dfe569c7238df1031e376c5c1860d27b23d5c27784531e21376e30785b90c12167c2ce85a127d6109c9c4844f1d46376c2188441003a047c0c78f1127e213bc2718eb29be3167c2d08df127d6376aad3c60f0c1a18a409e8d6d258e132c714859b0b3e14acb818043006a3c4422095a71be15c0e21885b904b220ac43e9703091a3c42b81c5b907f93a9e78d859f0b424fac7534eff8b3e168477f93eb1d4938a62cf85a11c515c061a192f4adf70d0c09696f9809a0592affc0432bfd4b1e2cf85a1258d5b7e05582a6ac3f5b04af88f03066a3c8aaf8c73527bd4b162cf85a12d753dee7bd832b066a3b727bdcef7065e3b6a73bc7e31115397e08693f29807300c73b4e0d80860ff2601c4cb1c1a018c72f8c031ef6180c72d40ad8b3a1684056847c9ef710c46018e5b1cf701449704e5f9ada390c2658e0d00c6397c2468e5a9cbf17d402183fd10fe20b495882bd1cad35b66b6848f1cbd398e2198f429cbf132c9c18e0c9c9722049aa4e3f84664b12704c2450be257c26b6c79d0f2e1de470484cb1ada11ac71b8e3f0ece38826b6ce0900a6132cb0f80530f3a166c10b821d0b3a0b2c1628e37076a385c0f88e211ada0e6470d812d068e0c8c2e982669c773dec29b8f8a9c13132c706804f0c0a099426582cb1c19132e26580631c1239ec71d8bd71c9617c42428e5b007a300c73183fc9c77018c7048e7b09962f5c7258e6f1cbe197415c85f1007a300c71d88f29cf738245fd84cb17ae018c9c18e7b09023a64b6f847f1d095b7e32e82b9013a17c41f2803d2d823a4427593ab274621d443f8879072e22943f587d31846031c33e8e7d0ad259dab67c5690ade367ab3cc3b51845398e32e82b9013a00f4731550baa164ee2b01c60527094e3601889309c1339dc5fd93831d412fee265806317f617d45eb96031c1200ec958882b10fa0ff423f8f4ea65f17d49974e0988625b7c7b384371c1236647cb4f9b81720b3272fc47f1cb5300e7cd84331cbd2feeb3c84cb17ae580c01d80630bea2fec0df8c0297f759e42658bd72c0600ec03185f517f6300eae087e91056591a5fdc4cb2cf22f5c12880b9059a2fec5eb96030f3a1e5c2cd859d09021de47958c031a4e158c6924c038b3616742b48bff1a452fee32e8bd72c06018c2fa825101721e743cb821d059a0ed423f84810ef22fec0e796cf1e8e19f41e483c327192fee01d95c117f6300c3f483bd10564d0ab67c8f111ee4bc4416928907764d0ab3cc4cb17ae018c7258bd7090211fc76a8ed9007617d47649679105621f420084eb2d823b3ab3cc03b2e015906035933cac070afc1588ed8aa27166c2ce9678a86f1004a8980c69daf196c04f8e638b361674b7c4df5845650da265c4cb1cc65904b7d8ed700c617c4b018df5013e196cb7a970309163a14b678dd71b323a52b7ac59b0b3a20ac41387e92de95c0e0318ed72c065c062f896469beb580c0318ed70be23a34b2380632e0237d46cc8f6eae0320ac43e85f109163cecb7fc43911d95bee9c18e62adf321fc43c87eb2deb1f4c063867d2de706fc27e56a187325a82b67c0632c82132c7318ed70cb6027cb0185f10b36167421c88ed11e621fc3b087eb2cf3031c0df858eac87183c02f8274ac0700ec01e938309163a1276bcf7b1dae580c01e803b1e9e4e847505603ac063824b3c8f7b1dae027c1f480632c8621d443f87eb105a5b1c75080532d9e059c0df80c6ad9f046409687c3048e3bd2b21d6031c123dec76b806327063a842fa9643265d56feadf83b4ac8759e404f83e9048217d43e1811902ca0154b218f4eac07580c7bd56c78bea4ac2b01c0471dae580cb634ed7813e0fa4b608f8b00c60c9c76b834d06863a8477a82410076372c09388230f86016cb3c96c71c1159e62cf85a100c2017c7b393eb1d813b5e19396c11f16018c11087a11e260d4c1a58f331d420de477a82410bea00ec6e581270d8259e441187c30732212c02d8ed906160d6476b8ec0ac83398c15696411e660aecb6b8ea0ac4310e4b105641855a0afc1608e632dae3a02b14c37b064152d61569398a58f183c3068fa39cf24fac7444f93aa260ff2731c4cb1cc63e4c2458e5b007a018c2f9843307fa39dc04f88790fa6166c2ce8fa3037e163c3b092c69f4739dc72d803d00c617cc21983fd10fe1fac7d180c69f27132c7c984cb1cc6397c03180b90b36085c10e859d0be600f47cd83fd1cee52d43b081eb0b1d52d643c87d30be64b1e9848fa38582395a7cdc59f0b4210c421c842900da374a7c9c48b1cb5391e2cf85a10c1e183472393eb1cbd3e1e2cd859f0a553dde230943a9147228c24d440f881e1f0a227c59f0b42113a7b1c0e129213d2e2cd859f1e5f1c4c23085309e23167c2d0860f0c1a3bce75593eb1e6d3b5e16c827e9da337f4030860d086617cc2cd85a12d5603dcb114e9d8b3e168475b93eb1eb539ce0238e6b80d6024a733c12d0645381608b84c29b8f5bdc7c74c259d764fac7af44cb984a132c27d4da180b6167c2d093eb08523aec225805f1c0136662cd859f17a711842954abd8862)))) (q (q (ReplayFast.packedGroup 6 0xce477b444f81560b6415143f9886617cc1fc95ff089e00dc6cc8dd6889f10cc2f980d107fe21dc3e496c50c6d0fe621985f301a2113c73f83f910fe21dc3f187c90c6e0e1c6cc8dd7006e5822227c327086617cc068879d0f2e010c49883ff10ee1f2431b87130ef21b9a005c18d0c5202dc2758c03089e002c2a089311e1a0cd47954931864e01340f492d11ef51506193804d1cfe3a640f48e8102ce0ca40968e7c889f166c2ce80431d324f7c0f4858f0dba058a005c4330be60f9c068859d0a8222fc440844f1042002c1208247082e39f4263834b14bd113e2f9859f0b3a132426686c11aa20d2c2278e7c917f21d41fe45418be6195c32d80ad1d1a113eb629600852f06341f380d104421e843148eb7117e132c6b68c031c2a39e4b6082410bea3acc49895f106f64adc75186c1089e3aac14b82591d82208c2a08820926308843d095f11d4a0dec1958bbc917f02dc0c6844f1d5610cc31482970be60ffc43b87c91d6e4f7c38995ac8c6714dcb4f9644889f5bdc75b42978082010c6b68e78827709fc16c83b4816f113c05b813b06763c5c9ec84ef1e4504ee05b844f031a166c2cf813b052e3d0cb5e8930852f4f6401f85f50b36167c2778f7f2d7a22fa09dd3d9016e17d40c6859b0b3e04ec2778f7f1e5e580209dc0b7007e17d42278f4304b23d2c41287c90bea03442cd85a10c6e18cc21886a11c0902de714844f027a06341118221043a1e849ec8f3f1d223acc2f9804109e210cc12486051efe3e0c72f88bf009201ac9c4826502760de42f5827f005a0a5c9b38481016d22fe78188bf1bf1397e9ec84f11f063dfc30280410b3a16841a78abd04ce098c2f08013009e0ab47c5847d2d863dac76b83fc9c53113c09e818d042e087427781211d0a3aac7a186050b8a24c41a78abd04ce1b2478b804f1dc20cc471281eb03922f82498c9310be23d3a55ec605069e59a2498cded00663bec45fd3df031e1c4c49845c58c0a09242628221043a1e84024806b1c8e4e24ace82651e2e0de4770813b064e17ac13f86c1005a0a5c9b38ec91c4a5a847a7444f89165bdc2274485911220aa227d3d91f1e13b47bf418d8c5206342278d6d090a171455e88be9be3181c02b96e2890b063422784850b8b181c02b92e108a63a72242c8bf1d3a0f942e28df1122e21dc3e4848527bd376e1a78266890b17146f8843901a21c4c9dc444f8b3e16847d1418d8c52063460184852d82113a2a0c6570cb602b4758448587d6063431484cb1c52121424688be890b06342428629180617146f880350bea245c43f882d04b25b1c6ed85411d4d376e76082bd1d4d22fe2cf85a11de5121631484cb1c52300c2cf85a12d82113c24293eb117e3cdc275848f1ebd22fe31488be890b18a460196c1089e132c714804d090a3aac275848f1d751216756860325c2110474e418d8b8a37c401a85f50b3e168474e818d27b2113c27784ed090a4fac75584410c0658d421444859e6e3d7c24884851c523d4c7b382bf2c8e027c32d96f4831b063474e85c51be24c4caf88efe831b048408f8e6b089e1b4c0c645c59bb63c6c6ed8ecb1d12171472f8e289d97376c7568bfb822e4fa22a0c32f066a06342a08efe8b8b376c2e285db0c5217d45fd8e6b007e4c549ec844f09de3b2c79b4e6b8b3e167408c812109d2113a6edc44b25891716b7385c5031a376c9c48e889bb717140c68ddb1dfe5b9c73596e71d5a01ac3148f110996300c71496151d393c46b7385c5031a17d49c0844f007e0964415887d1d96592c79b4ecbab523a722e2d6e71d5a01ac11087a105fa17141bc82848b8b5b9c75693db28ea17147448e47869e56722e2c5c5007e0ccc2fa82cf1d5a397c71482d91d960ac404e825b10464bc4425828f0b92391a72fcead1a8701ac022933a8b8b3ab431484cb1806397c71440d18c521824307860d01a217146f896e71a8635b496394611e220632a30c6090c1e18342e28df12dce350c6ed94611dfd376eb738dda9a87183c30685c51be2034419386091d5a350cace92c69a870ccc19c818d1a863bfa788c32f1e3537061658260979307245af418d8b3e16840c645c58c1a183c74e95f10c1a183c06882210b3e1e842d086291dfe17146b68c03258e0caca3093eb06f62ef695b8ea28b8b18343078eff031e18343078e9d2dee3c4421c80371b8216e42e285c70b3616742d093d927be113c38984ef02420ffc5e58bbd179221d443f887701c620043f187c902a2022431d81a30ac601743d79306a8c3034430686291ada4b1c735c3351e35012e0258e6a9eaf0d3c9d04abd89de2af2723c35706ce3b9408f830a9b8b01247354dc18b3e16846e293eb1b810346306860f1d3a57c40684ddb9d5a350e035968c957b4f6422748bf8996123471444db90f21f4c33b445b83d2058a068c60d0c1e034474e418d9dca4fac75140d18c1e183477f85b91bb64e040688df1031a113c22d96f71e21116e09084ef2cb1113e2cf85a11d664fac7ab418d8c52569c60140d19bb64e04306844f1eae569c723845b01a2183c77f85b90b36167cad48f11031a20ac43e8abd07fd06369c0860d089e3d5c22d80d10242371430585b90b8617142e385911f0e10c41ff93f110ea21fc0c68187114a200426d84d902ae14140d188bf1036038c6a1834904b24b1a6a1c5a11a85) (q (ReplayFast.packedGroup 6 0xef42d54d9984663662498c5fb12613d9e01d96469c0b00fc70240ad8be602b27a9c03d080136beb688dae9e9717dc9844f3f856e56f279dc3cb29113cde2b394489e5f0924a0d45a98b2616a2706c5fb1c190a3e15c828e9e3700d4b634f1380865a02788c2392a053c363ad94009dff0f949d5491787ca245a46ec24511b921ce16388729deb01249714ef3827a35b276cc5f32dfd3b5e2fd84f112610a3e04e865d051d3b4602381649d9f17cc765c04304b13b1638795349d8317f4398846527f53aee30a86170f453ade36483450dd13ace19596729d631bdc1b04eada85254ec24e4eaba5264a8429b92988aaf06c42ab4ea78bba17543254ea58c622872751c07508513a8610c821303d93a762c184e69d1b18742154e8980e2089273cce7921c20cbc8644e7986760cc48a94e6b8c1e09d272fc34303dd38863668322931f092c1f7862526e526364c6898f0bd9385e2b691209c2b3f647fe832f2039373e263856722390cf617f833c9b871a542f64d9981be553ca0a4d518cea1e9c3554a5f81c21a1c24e49b7847a1f042db4931808659ba3ffc0ab05511ff611b83e08fbf2474a7985a68d7f08b40ea4297845a075a09dc7ad2ac9038e3d6823129d255fa056c4332841002e00580ad27b2038c7198f7f091618a42658f8f2db211fc7b740e3891a02b6005818d07ce03443148e63027617cc07184cb1ada300cb6082971c663a547cb8f7f1dd6090402186c1015a208445f40ad8cae196c0568f6e852f18a40718c03001606347318d6d02760a5c95b83670be63a54784804307fa21fc41682590b8b0cd479344d1868a0c82207c121023e3b9a071c29709a2167c2ce80e30d8e13a400a964081c7134409d80b70016063473185f300820ffc43b87c910ea229414b8f7f0242171407184d90d823bac9c4840e8b8b034431a440f9d2a350c71993151e4d038e0058f7f0242134409d840f016e063473185f300820ffc43a829707ce3e3c090807b027a166c10b821d0b42350c08b8e3303da072c4db8c1d184e2c1407184d38f5e5242207c4d1027602dc005818d1cc617cc02083ff10ea4bdc14b83e71a86045c71993e91d2a12041208f6f1f2e5a3c04f840e89a304ec005818d081218a423380b700163b440c6413b9e86002e00596f702763d3a24bc6c90dc904ee005813b2dee3a142fa824127b23cfc0c683e7092e02dc090803f09a24ac441184d31d92171471284831e7602943e1805b00c237b4319c0451261171600596f7031a0f9c09d8e850bea125c05b84d31d9200fc9ec8f3f09a24ac441181210482166c2cf809d0f8601845e98dec89a700fc9ec8f3f09a24ac441387d310561fa43ff8823114a4bdc0908bd71e76196c2698e250c66027c33e8f470ec2544a269c03f27b23cfc0908f170676055c0e6848f1e8d125e2fa824127b23cfc6e18629099638942418d991e7637b401a84972d8e134615e8f16892f018421b865b07ce03442cd85910b3a208c4158827110220843f087d32d22105c26486bf09a61344b0487d11b3e028c24b413badee18a46b680b7027a002c9ec8297031a3cfc09085c51bda10dc019813b1df6063cafe87df0ffa055419b8f16827735b45de804f1c4a04f410b821d1e2e07ac0e48bea8017385409d800b031a10cc2f983e70c52385c1288d6d0c0a02dc02081211cbe0ffc43a887f10021fac6a893890092297c1324d519bd235446e74e179c2a04ec005818d0be618a473584cb1b3238447108e1700860cd4afb4e6b831a10cc2f980b7008204841ff887f100220b47028e811c22354619b8d509cbf00dc0c684330be602dcb1295fc9c2f063421985f30c52373c6eb84cb0072381405b94ee9c2b57c470a4e098c0a0d3c1314a5f824201047048e111d02297c6a84e09855a212c06882c51c2e3b747998ec50d82382270bc1210082397c3608331061a055c1cc81c91c2d397e0208e1b2c623b0a70ac13b0016063421985f30f3a08743148e1d099600e405b812107fe21fc4008e151cfe181477b81c902ae0c9c198826704c63b6c00a8e2f8d920c8c714c2c507693856314800b1c3a132c01c85f3016e04ec09093151ded35460e481568277002c0c684330be64f6414b86291c5e132c01c80b707fe21d443f92f1105a354409d8f029bb7559445a890a827718a426585f327b204ec7488f2306760aecb41413b8c0a0d3c13182ad02760b147738f8b1e4656f47674d518c52132c01c818d086617cc05b83ff10fe20b43f18801007257f46fc8e051d2256749c483271e463b9c0e493588017063421985f327b2002c6a880b700820ffc43f882d1bb60fe47488e05867209626edc18d0016354402084330be602dc1ff887f105a0a5c9ec8f0307f23a4412c8327066604ec7734d518be6166c2cf86291ada300cb608e912c3e376a005c18d00163544af88ea11e26381419a8f329c0b17cc2cd859f1d42376eb5f96009aa3002c0c684330be618a46b68605016e010409083ff10ea212c6e0832706924dec77a8f332b763b625dec6051bb5002eaf8800a94bf297c73e833b1db9297e19983311d0104ee3ce821d0d920d9c190831f003a04ea498c10d2c21002e00583f98c0a4d9a005c18d086617cc068859b0b4218a400583f9180601041ff887f0fc620b44988e7f02265aac23095fd1bad24c612c85418676) (ReplayFast.packedGroup 6 0x1ea475641d1845205140e855edabda0222bccc65b26895e5e109837a852f068414b5795a45a48e42199222868706bc1a183b2a42744948cd833324255e4e0a29422af231b2419051bb80c2017c8dd4d41823e1f0a69ecd411a7e158469e578fa4b6491421c901caf1b198c155578b8ac615b46bd4dc38bfa370abc4c61d084d5e1e2e797868e435cbc39057878ba21a7abc2c5f728915e0e31890472f034a3421a927a814f02a40538224aeff014406b407180e210aabbec663054d5dee0588224aef313bc48b577796de05345d6577584320de2bb9c4391f655dc600982a6aec70e14bb1576f828e15c43d49422aedb1d0c1e08f8aaeaf5d5c40157118ada5c42b92c7ad2e495dae2b181a3260d5da69f4871caecf198c152576582e61bd4b99c3872e655d8e3d29762982305140a58c10aec708a40a3960caec3051c63c575f809e025aa04d28103fe502218cc319255950260a39408add71ea4b75556d8c3a55b2a9dc40b2a7616b2baec6150c9d5c662b68147045e02142d3973711aa07fcb8c553baa76522abadc01f08555d6609695b6aeaf068c3ea4ced81be33b2baac5db0bc21a7ab06c1710dee5832a80c3192a015d4e1bc837702fa4dc298ac3b1262a0eca0dbc1b7054d59a63d481450ade508a40bd669102d20562b88814aea3111c28f57418f4a5d02ba7c6f52a795d061169740a72f06841dd9396add708c40a5856b2dd55d36a129428ae97106c28b529984624a62ba4c56101d55d1e125824f06ed5d1633196deae874fd438e574187925d02a11c2292852235c46a8807101e508c0c957418ade5c96b929428ae7f13d445888b6ae7b10241fa84669253230c494573b8c2a19326e1c6150c951a6634c8dc2ae730c641d957378ada051c2d39735a84a0642b99c14b2c1954c60b88231070254c2b98c04d02c105fe28d851702fe10aab97c3f307de145a522c24f07e61b4c2f64a43948629142f65427862a0de2940c231028e509c7da51898e9606a42a14bf9a31210d48bf4b618c62314a3becbf917222e5c0a68b608e434afc28e471d8e421df438e502fa05e4a0421c9264ae5b06c4273572b81ea0892b94c5810ab15c9e0a684f4ae4b235c46a890f11f21c6c3c293ba852f0a5c2d356ff8a3a5bfc28b5723815e0a9ab90d3cd0ab55c7e0a58beaae3b08c40b89710ae370684b8cc80f0d7d20563b6881503a951be0b887a9293106660a381988b0b1614a37490d921a1c6ab06d60d0e3554160a29504ae2f1eb42d6571591ae22cc27a57138046007407a5711a84e169ab5cc311266959760c0837caaf305141e495450ade235c46a8807101e06440ff86beaa0b0f24b2e4d4daa0a5ae2614c1770a0530362b79545079255e25fecc2917fa3032614c145028e35325fec14b18512fe6b888bfd17f15c460a2814719e5501ea039428ae1f05c40b98c8aae1b08c41178b20ae171eb46714297a6ea0a5a73bc0612b6639dc04357098ed61e1438d541b8c62506ab83c88928bd5c163d4856b28515c0e2638502a8031eaca0056ff82f6139ab7ac17129315b460b996d0ade30c449e856e784320df2b71c1711d611f1e3ed87c6adb315642a981b52799216e3d6885aada3102cb62c6f50a09243647c890c90b708c442d56c38f5e16b2b5fc171032555c63d785a4a4cf08c43ef485b90b655c2819d26720655abe21c843722ed5aae30695eead534bcc0c156a78dee0e1438f56a188361a7ab4fd51f03255a363098418ad0706ec0d984e6ad0300d478d843700c24cb2985c19726161c6ab39c18106f559be4878716ab73596c4115523803a023a948d04b24fe10d494847c580861f12a2fc6132d4d4c8e46d88a10b4a16b42ae81fb28bd1f163e28e0c8e7300ec39c95f8818b00ec0628739ab724ac20fcc1a32a46550a0fbd279086a4a2a0edc7390ca507669918472833307640fb81da832b06640fc8194a84707fc0ea4fa38ade5514a118fa2acd3215c758565d8ade55149ba81da8b571ea42d5565980e60a12b25d19f1fbe10e48c05647a47e404c21c9228ac6b4cdc1be563180d2147ab12cc7516fe05145f3561f80ee4dc2ac8c0732b214c3637b930d1edd58464178634ac131bdc94c5033a08640cc8134b7384621bdc3d68b730b595806487871a8683052c1a055fd8f4a1c6aafbc0130036024aadec6f702e24e1aaddc7ad2b5b08c42d6483d802220f28add15922b63f3aad3c3871881222641a888926a956461b68284aadb128403b842a911b3f648bd8435230910ee205843b0a0a22d4446515b886a456aa0dc7ab283555a60198fd2aa6b0e146215531828a5642a89c40b0a09540e0a5819283a3064c0ff81d0a9df04b419054e9988631541c28b74a4db10dc21c926ca9c711842d784c2a927008c06b5489ade216b25fec14b17f9032639a8532818b032400080c486870d0c0f55449806e5122a30c45100da5a72a25c46301295126043937fa6fe23b2a10d3f50b590396072871ea8371bdca00c6a70e3e4fa648788fea7b7240435342e385c61a7a9d9d2cd2c854eaeb5483fca6f73b64b2e9642a6b3242c38d533b80360a9a98ac0b1054d4c4e1609632a61308c49d952d1845e524a479c5f711e51f7e2af87dea58f00ec98a52998f4a5aba949c5612ad144762f996009f471e9cab64f8b8f5254c27b7c22f29c53dae1e0944a8b57))) (q (ReplayFast.packedGroup 6 0x62860428190b13f037ca6e589d8e06145ac4dc8c3116d62661c983e0aeaf5d5c0c941b98c32109a0dac1b90369625e7948f1509e23952c4ac3490765624e0a28d4ab1230e443fe588f8eaa17b423d8558b11b0dfc472588b871a23922abc6c50d8e155ac43c1bb290e1394c4358898376621e3ae83b2b10b3e242778f4caa3715c4a8d86aeb107180c97080170bd962062fe86e2b0ff077c0b0587d9e9a56a470341b5836a00b2c3dc385261961e602392eab0ef086c2ad54878376521a3aac7550eb217b2c3ac05525c161ce4168f66b0e35e8499a4d898b3216546c4586f802e00a40b052e980264ba2c36c5990b26362ac35c05304c961a602780d688df16642ca846eb0cf614c0e58897119615d2c32c03d30a64cac1fe58638a0e3d4296dc65b30ae4b6c33b5861803a0582c2fc5950b26160c2c48d80b0bb1214aed446f910a220444a887508de00041fe58538b321654c29585b8092024ac2cc01d2799615e2cc85950cb611b2aedc5990b2e576ac2ac6090c9d614e04f846ea86b50d4c275851839615d2c27c5950b2e048426b584d88de4bdc463584b825e00b2c24c8812b650696030841281434bc40508291034a1f0a185c6c1061561162758930ac43196c239554b8c1e017c43a9621259a552a303c0570c0e4b22bf0c6870ada589aa7cd6c329f2141240bc0e72fc1047608e811b023e205ac21c6d50db61a62b57c7050f45478e03b9844a3bb47748f184371fd12fe6c2196af17f1611e588808516f16116312842ab0873f747e984331fa96106385851c8ca317642e88650b07f1b3418f583d8d9e1b2c3d1583b8c360a1232ac2ff0ca960e636286c30f4560de11583cb017e075ac1ac6050dd560ce3a085650ed160c60ad815d282551f63d4856b0e8651f42d2543981ce50e2784cf0904491bfe38086ff0bd960be3de83930ff94fa69f497b686c30494988968e86030c041b056c582e65b12aa4c22f2a91107e3a8874d0f32149436d96ff083e4dcac16c05325a560ae3d79582b053112cb2758278f56560c46b88d9121e240438b878b0d596096381851cb0470144c10c5ff25c1607e0ae80d303e560762e785d302fe5bfc273801d08556016c028ca6b03718843d158198b9e099ac0bc60725c160563188c80b027092c173581183e206b423e580fa77a0b9abb4c6312ed25edaa52d4a506f9602634497b6a98718c4344980929855ede3d597b6afc31a349a997e105ad49ce93d84ed24e5603636384e0aeb7176c3254a3b8bbe5d6a51cca39147600b2c05d19f228f451c15b9172b0134fa43565807843607bac02ccc90c62331a0fcc22b079602fc0fc57b98f565ee2b1ac1811d8a4c74a669634afd31c4c1ca46438c8618f49b957e191422122b6ac00b00c505662fd84ef024256ba0a9c1590006054aaf4d5e904a5589e3d796d4a3fb048408f91fc8c2b1854b1357db99aa33842b48bf0afa715b4bf049338abe24ca171c66305c55b8e2fd97daa7630d1c9d854278e12509ab39c3852dc554063ae9500a9171a34a4548c5806a23127b3c5f91ecd0c663ab83188b0b1d442c2561f8e1e59caa66c6252c3d228e2cc88a2a6c71634a6652b9a6c64ae2be1c6152f8558c60369630af871b84be957bdaf865b0a746c4a11d195256a4a9342ae6b08c4b9a5077af7a417682e9076af9f467cbe790baa0bb0b0415b82bd20b941debf49061056641dabf4c2bf2fd1600e05883a7026a06f2c00d2452c5645babffc6150d3d5ff620d8ec4919310042b988c910f158ae2fd80432c555f9e2b6856719a951e6a3c97e6aff7068c0d08c9aaff312dc29957f78c3e0a02a22c7af288a1aaa989c1c926255fd62999032afe7122c23342e38c3e0b8abf8c6010c9d5fbe15d9082afdb15743bc57eb82e25c4611681472e215fa615c82c122795f46bf497d0a8f351e48a182b920cd5fa615c82bf1f995f9e8f590b505624662bf2c4bb0a653ede116823116bd3ec67d884331f6d5f8e416825aa96f0294a5b57e18abe2fbabefc23b279d4fc609084ef27e15f7629c94951c195f6e2fb85f3233d49fe2fa85f90bf649fabecc61f05c24dc2bebc87525ee11cabead32b08e15f4e36e8650ada71ebcb6957d19f520acc7d357cf856247c2b51cfb92d463f7aa3cc2b328f149de2f885f724ed5f36864818f22bd4cb601a932d04b15f2e8c091e5055e492abe4c2af24b9519e15f9466af431b4cbd057c7807e3f02be2d02324c645d492580371db2525446257c38f5e5b2a14bc22d052d58361c2960caf831ebc118944caf7f426c15f9172af7b42748ed82b122e95eee1458bc6af735b0c31896caaf6f18c435657898f3e18740bf9788a1c70d6487156a18346158c35f55218bf61f12a21d4430d5153d60968160a15710d48554e17828e385aa10c22929e91ce61588738836f500c0db93d0a6c70fbc1f6846690cf1874b50465587764d8ca90865482771eb4a10813a90bb0f5437b838305fe24b442e88671d6207fc1d057b5a66e55aabd9c06504ed5ec60428194af5f1e6c3ca95a48d5f15c4357443b810a18c437a817308755eb61c39668af57106c28f4859908e2162bd4c48f136d47ce87391f30666455abd3c8f90ed15e960a584f4af471b6437093f8a9131eb437a9488af4304e4273579f80e2147abbac3112eea0ecab46c0652d195e76022808eaf37) (q (ReplayFast.packedGroup 6 0x4c0493091d7056645c2980d8fd2602467294bc3ed07e64a5c93a84ef224163f615782bd23dd63ee06a8492b1f325b4218802107da00644a1808f010a63d4c7b902909de3f22c7bc4ed09d63f02c7ac3ed07e63f1481e84f1204963ce0d8952cb1e310dc93458ef87da0fc4249548fab0a523c5e358e587de0fc406f80e131c963ae3db823731d5639e1f783f302e205ccc73530381e64c0ac76c3b5075e1e44c75ce5f0ff963a61888dc6b1cf29ccab58abab1cb2abc9818a4eb1c705940f757d987221c141bc8377044205f4bec87a2b1c306ac0ad81eeafb71b3c27057d3afa65f6ac6fc7a30a9a62c2c6ec22d0ac6501ac6dc7b10a561ceac6cc0b308f9559e0b883852acd5cae053972aaf5b0f24bd658d78ad63532c6ac7b10e75634ec658b8aac0f1744b0358d182724c72c67d17b231e13bc864417b82f6630ab71c6c709cd49fe3cf87950e7545fe93f96e3230217c48bf58cd8daa1b6c2f652c58f7a4b12c65cce3070e3202076c0ed01660892c64c7030e1e0e52c63c60506a61baaa8aceff007a5452c62c12f1da1630e381851aa19b43341989154b18301041fe58bf807a62f62f9860f275557fe2fd95feb17708b42b19428b17304543269238ae2f08ccb8b565d988e2c340428b74aa171c3cb2e53eb8872542c76c483f907e4a2271bce3727d562de16292e4b16b18049c258b3893e478ac58d83d09cd62be2ed85d30c9562b635b8652ace7180c37545478d8e151c273561982e25864b39541b870a506a96cc2b70cfa4b649d341d783420f0c0eb57b5af6a4cd2ad2c7b72b4962a62e885e10dd5629e06a81f0b13310e4a2447078b3e1c1ac48d3bd0c0e124ac25c6cd0649605e16f937083f713ac0fd5813aaae0ecc3ab86ea83f717ec7a94107808e612a080c10103f6041abbdc3d702e2206ab9cc219076522c6a1484f711622352b70d42929e61512b54c7572e715a263a98844ad0f1ef4b0dc23b07c156863de9898ab2b173c2ed86eaa6770a0413f85d9267553ae3de87fca887510ca0a54bd8f7a6242a29c7b726c60bea9e2c58d03e54e0615180af2ef54b7e3a88778a58f0e34b0f52c587221c1439d529b8d12420e3d796cb305541b63d794bd3055417e2a484e09f3f17642f083232ea53e3ebd0956a9f07131cabf430b824e0c2a7b9d6a904493d7e83682af21053d1e126824905993cae160905e9deb17642e8864c9ddf17742ea864c9dab177c2eb864c9d3317642e8864a9cdf0934c094e37a63a4aea700cec51b935334b0f4dc78e0a0de26d0d4e503d53096b4382748ff700e40e480c68f8b17e49a68f6689f71cc4a29445da24649e4277929a816f014c97140a39b8e3d1c3e280630146629c22e8e008147028c05b8e990f8a35b46e38f4709de4b12051cdc71e8e1f1403185f3016e3a646b6804107fa21e43e9887f0fd621d40518e010ff63dcc27d8e37021e368476a80a51849368605b8e9900923bcc10b821d059207bc04b44fb9b8e3d1c3e280630be602dc74c8d6d00820ff443a887f0fd621e43e987fb09f530966e38f47016e3a643e28d6d00824e041f282450f8636847af80652da91fee9788dc71e8e02dc74c87c51ada010403185f317ae120c3fd8ed51c6e3e7c944828f051a570433e83c31e55028e6e38f470f8a018c2f980b71d3235b402083fd10ea4e041f28c2501463dcc5eb84831daa38dc0c5c245013a1f0a051cc251b8e3d1c3e280630be602dc74c8d6d00820ff443a92cd270203441f28dc90b225b54121959504ea1f0ca2481850316037c04f80a329b91fee5eb84831daa38dc15c8f9e8f8b1fec6e380b71d321f143008267009e124a3fdcdc71e8e02dc74c87c5278a380401b98a7184a18041f28bd709063b5471b8f9f048a02742fb88ed10ea1f0c9c094eb1cdd1f166e38f47016e3a643e28eef1ee62f5c2418ed51c6e02743fd4eef9b8e3d1c3e280b71d323e3c71b809f0ff71fec1a98e6e8ff73e0c1f29381064e02dc74c83491dde3cac12381c902ae1fe43fd87c30fce30940638e01055a3bd27c1c0b71d320d4c9ec8e6f09de3e0a962d3d91f053e3e05b93691d311f1605b8e990c02371c7a3803d26ce38da061c057302d02de0618f47091a02da061c0c30f8a3802061c5fb00865a240618063256220ac43e83fd08bb10c421992c51ebd030e05b859b0b42043c23198a8816f3e3c7a380b708fe3dca05bc0b70bf23e7a05bce37013e4b7c7008f8f1e8e5b847af83e700765a2412092b11056209c3f487d301864e043e88065258e02dcad080628187027c2cd85a10996117406180f70986586c7cf52c7a7024b1c7954f8fa5be380471b803b2d1217ec958882b10fa10042cd93d91f0613bc2658f8f08ca1cc42995679aa2a23b296fd2df184b167c2d0805f00c2309296fce370f3a087496f8f7317ae3b5404e87c51e8e4f647c183eb315a4e0409396791cdd4b7e71b83e9013e1f147a398ad27024b7ab3cd6791ddd62b601d96890482166c2d087d10f9620ac3f38f1b018603dc03186b708aa130a96fc6031c6e39bc265805525bd1f16b4485fb314e1f12c55c11705f562a635b84c2b14f10c42cf85a1087210d403181b91ebd5a2679582bd1f3d4e06090811f1dde4e047c14d4d8f523532a5cc5f51e3652e4b4455b9ab724ac2c52c23703dd55ceab9876ab14706c411c857f03dd) (ReplayFast.packedGroup 6 0x12a455c843b0b5e5ce221dc57d1d4e2aac5728a47004200641f783f30976228c0478a812ad610ea451c999155600841f6801907de12ec4b5808f010a228c81ad029206a10cc82348a3897625ac11780e102e20f5c2be8add0b2a2b24a648a950352228c3ea853710065274c7a5425a84a16a2942c08f127d41b63d594c2a07308a41178942a06308cc836497d8bce17542f185dd07de0fcc37a86f7131a55ac4be502f89560bea569c68d2a752b463df87fc92d30fbc1f986f50dee64aa21dc3ed07de0fcc8178ad1081610ec5699039010a25a4818896aa0730fb41f783f31332265c818c6312f0614dc9424ad387de0fcc81a8537206110ee4b18adb132210ec56e4ad18bce17542f183ed0bba0fbc1f9898d15a625845688acd010a18c4c839782a05f179c2ea85e30bba0fc4817840b131a2b4c4b08ad1010a18c481c502f87da0fbc1f8902eb273038406f9938a81b0f0ca064a7187de0fcc538956b1561254e1f783f312a5651e1f1893915122b443f98a4a95070fbc1f9817302e22a0a525c3ef07e6292cab58a50b28b0fbc1f98a0d2ad627a2ca1c3af076208443c883e0b28303540f9593f959a55ac53b57a7af4e2352186c6c1061964f61ec85eb14a9639606c98e4b2771a1c3449939956a640452a59378b1a2712c9ad901149d63760d198dcb26308743d15297857e45ba6cec0430bf6367288cc10f2a99154e1f683f30aa64a5c27684f124e1154e1f683f107e6442c88c911b224214dc27585529b3b59fc6ce4ecb8bf63b2a426c70506ed0c2e1ac884d06154e9e9668ae6909f17ac527484d909a20c4573430d824e0e64186884f274d64560d783aeb227644cc1558f3a49a10cc92d56dda30a10cc8cb552d8b2e165426e4eb38e263aca565c5fb2db9154e1f883f315825a6ca9698f30aa62b2c10887910b6e6452048c93f022e24fc0108019012164be259858eafaf1ea4bb557b38d421254261579788c6193ab9cd6cb022e24fab65d3e5127d56e601a85f9269a4ac2a0dc6132b714b56506840b13f924fe49f85d507da17741f7941b25aa40cab49c31106ee0dd43cc9738aa9f41c416091b2a9e718349f5541b927e27e29bfc5f711d9291e34486871572640452b4a43a6fe022249fc4b3127d28f6bcb83e0927f0fbc1f684670d6e288450c83ef07da119c31486b7283628f43d78a43305616b411882f3127d290e3d783ef07da119c31488d912021ab434384a713f928f62f385d50bc6177452384b3096e129c521894f147a1ebcc1586872d95506e15683ef07da119c35b84b71e6f17ac17d4eef8a6e5762573c6132f652b56052865f2fad2a0e541956b15a929ae51889d91442247c4ea4a6787ae0f645254a5d81be28d61198102945308ccaa79428939315bc11687a91e6e53cca14457d8afa5a6a4d2c52b2d26147a2f5c2ed0bd525b61f683f1019e163424945ebb20217ac4a58ae712da269417789a11392299c514890505d2299c52e8687146a35442c68a6a9453157446d94150b12298a4e4c2e913aa16342c4894b1442157451883c728c628624d2c2ef325e25d44d0894b045e0d5c2ae990107da0fbcc1782e927ca3bbc51089fd1462275434386752836511423385af143125b657385eb129628a44b689c90f6e64c41c689a507c127264f4838d05de2884c8089fd045e1a1c51882e911ca275450c86751031269611b89a092db17ac5738a2912da25f41c68ae70bd6252c2ae9901326a26d44e682ef13921a1cc9b82e9134964de6a8890511b6505447289c4b26b60bcc914a29945225d2c99c233288925b62c6896cb26316344d54a29945264be2c689a09453252c4f08a29146227a43d2822f07de0fccab58a0d2eca2812514c9a1145252f44f44ae78bd664bc17489d505de2b9ac8bc3f107e62a14a438aa295cf252c05f822b0aba64041f883f3322e2adc57380e102061fbc407983703ae068c549948715b5645e4a5990113fa645c518592f8bd60ba4177858712961574c808a1913aa02fc510941511b24b04ac289fcb25b0fbc1f9817102e664ae53d956b159d1dbe33a876e92a7254cab58960b25308441f058efab7624fa9f4c527136d4a364b4895b0c62257434383ef07e649ac20589612ad6254c4ad86310f5624fc9f496a6a4d70fb41f783f3251a49ac27592848bd717acc774adf95be2b843d78ae495bf1eac3d68ade8bd717acbd787fd0f7a648e2f385d50dc55ebe11b93ce8bd70ba4c919929072217acbd759298bce00842ea85dd2f5e0a141c686e8af5f08dc01385e3325207bc10d81af05525ebc173592980560064c93c35102c9506e33a89fd145225d44f489f90d0e506ac92c22f2b79648e2ea85e7324260bc37159218baa179c37558ef804e0064c7782e901ad647e4d5956b1379647605f9552b2370e4c472569b87e20fccb4d59198d0e2062a3fd47f2a89645e07086872a4d6456c8a85710ade2b12c8ac9bb0ad62712c7cc9bb31f226cab97c5250e065cbac89c8d925825612c88c73d0ab5643e1609584902b053440a590da4ae497c2759248b21715fcc7959098e06148cb9759078a6e40fac82c3f107e61d442c08552b207160cc7959018d3a64023bfc40b0efe520ac80c3ef07e203cc25258ff8432084c0f7528387de0fcc94e8433250613bc88a529da53a13bc89258fd87de0fc434984a4a603))))) (q (q (q (ReplayFast.packedGroup 6 0x2764510822f010a037c08292c111b260ac4728a188f8f5f44b5147498872479a21dc1a903422a8c4d9990b0a550a1e1bf83e30bd61ef41f0823b08760a1c4a580df13b110ee1f187bd07e30f84109940f0aa50a1e1bf85eb08760f8c3de87fd050e23944dd8a6714e605c450c83f307e2521c51897d71421154e382837a850f0dfc21d83e30f7a17ac1f983f1290e1c4c015802107da177400c83ef02c21d2419388e507c2261c2c782130aa61f1c0a3910d222a1cc494e92830be61834c74828721aa019431b911d11d6432c966834921c609da3e3c02b0032058421d83f307e2521c472858f0aa60f8c3de83e10476089c2f589cd134e27044e2896b12865c1429288d711a626f445c9379098e05cc281878b0dfa24244d5826b2d251d261bf992108770f8c3de85eb0bce00ac3a983e10422084c1d99739281e1c9436e962887c71f1c4d083e30bce175437443e387c606bcc9195570b1a63aa1f1c7c712ea1d24118843b0f5a24b4c9183e3150e26bc4ad99050b1a2a2c2af85a911ae201c4878969032604f42a9852d09f2254437b871a92d3648c4b2c37f2f5d1f1e21d87490f5a25d4c9183e30f8e2a1c7da990511ae2a2c45c895b25020e147c1895092b725d41f1817102e625423e3c3f307e2521c21d87490f5a25d42f5895b12ca213c56098e7149e5dac06f80e70f8d259621d87490f5a25d449683ef07e63ed446b890f250253540b5807b127e14b428f86ef0e35256e2f5897507c610ec1bf8385070e27a4a0789688e9325d4496992307c610ec5628a8f327a64b4c828ad91326259411799390f6e1d244be837f070a0e1c1f08a7b14c60844b7847498bd60f8c4968a8f3246009c2f189c5326e1d244ad497d8b2a25f24c9c92d3246641456c83e3151e4f0c4e281a312ea2b140a38229095a2ad42ca992d327a17ac52a87b70476039c1f0837f2d3d261e4c3855f0ada27024c3c9c50ace2b624bfc037148525f60a3975692af159c0428fc8925b648c1f1843b0042006425d8587097212cc753808f29922a1c5428a9312ae25fc042892c92d700ac00c816131f125a64f8969313c12576263850303fe50ca427c3d9109d24ee37b893a92b70a9ca6b495187de0fcc544956b14d924f6117960c92770e1494c49298b5e124a3e3caaf095a257a1f1c5e70baa1b8cc8283e28df3164c1f783f326125decc8f44cd8f8e02221f1c3e3097613322d2c6f512522472266c3e30966133401080190a5e4a12266c3e307aa13343a585a5097212cc75385870352165421d83ef07e655ac37c893d127610ec4af8ac714e61eac318987a927b2aa44ad8a6f0f561a1c07099249277008400c808f092a0f5494680e1045e02144968a7f02e20e14a8f8f6e925b0fb41f783f30c625e0c81584eb207d1d261f683f131f51be62ca843b132e25f44c087ab0d0e18c497d45a587c612ec2d284a9087626d44ae84b32d6e12e4297898715362adc27c87ab0c6261ec53845a5899a0f8c21d802107da0fbc1f883f30b4a2abc2b38587097212cc55b8ea7153618c4bc18eab24f6584c94145a589520f8a266c43b099a2b6c3d58ac107c60fbc1f984bb0b0e12cc25489631d4e2a8c559863124d6102c566956b14ee61ec4c844cd89720f8e4cc8a2115be1d841ea843b07c61334560893b15b21be42c985a5156664042568a5312c61a24119982b20624a6c46988190c5618bc47087470e924d122d2c5930df20f541f783f30d0e1694470873d2b4a270411681a11f6a237c2f58a5301ce2644984977b327d16964698fb5305627044b68962899b2b7c1ea843b07de0fcc2ca874b035213344b48ac53276239c45e85a514f655ac56784c72afe264a2d2c59515be64ec21d896911c223ec496993b127a12dc2d2493d92ca64e44c9822f2ef524e62638c288b4b5edc55344cd95be133449c84ad0b4a1a1c34485eb149916965028adf0e9616541ea843b1266157c2d288d311c21bdcca249398e9616541ea843b12be24cc4a986f71272238446998ee92731a1c344895d32022542266c1a90e9616541ea843b046660ac46984cd0dea1f7c49c44cdb056234c2ca843b07de0fcc2668abb2ad629cc37b893991c21a1c3449935155d1336c1588d3118208cc2ca87610abe5b842a184cd127a24e44b586f711c21a1c3448ab1320229424b5d82b11b2240446983e31396238435596cd0de6196c3179345206217ac525493db056237c469823307de0fcc49e89cb11c21bbc28f816b1036037c070896a93971a1c344896b94e26404525493db056234c37b88e10d021a1c34485eb3056237c11983ef07e2293425280d92ef625e237cc3ef07e61bd437b993e8877527421d8ae10b2624f41f18a8115ca2b7c5238ac911a623649bc889d258224044e588e10bd6295c54a896b04664e54acb80df25361974b9c81050be2182c2998431094e18dc55c88eb2916220441086f92b652a5621d97f92e71272e2f58a5713962b743a58a950e822ba45648a8115ca10ec570893d0baa178ca61896b05e608ec0db8eb7279d530e1f190310fe552761ec85eb14ad2b2621d8ae11592272c56e855f15022b7c2d249cba93a640c4e5549d959210ec570990515d215ac1f983f1290e2a543a1822d078603aa555c237035e63b2540c43b133312d42999738914712d4299443b897212cc2f385d50dc6) (ReplayFast.packedGroup 6 0x255c4a989d692af255c4ad8a37078a26b24adc3b90776268a4abca3314b60efc4d449538052092c1268017046e1634422879b05ce086cc71494f929e28cc52d83c114d1253e4a783bd078e28da4a7ca4907722a5a4a5c249049a41da49fc2e913ad24b605c9584923b0e7c1ad835d270d213e05f94ec900b213c56b88051385213e42789bf0abe26e2427c5630ada2afa402c56715851dc625d84b3100a275c4fa8589128e08e42f588e506fe27ec4b8822f010a4d7c3f888071ede065409e81ef0ee22792402c9470966275c17484b913ea17ac4e8899d045602fc50e89fb0d0e0384a938103145a1fb43fa8587113a24144db944f2f6e28242918a248ee7542c2974771849e092c1268219043652923b7c24f049a0ebc1d8821b0f3639ba37cc21f05cd17ae079869d1cdd17a6c4d891c8bcf03547a345e381aa3c422eec5e90bae1baa1bbc37706ea1e4c20645d58f4e19d43b545c1af5e61ba2bec6b70c99136e3d3876e805706ec01544c18d2e0b9a25fc7730ef61dc2258c38d0ff910ee3cc879332520eca205c40b113a22d424e878b2a250fce37b9600861309dc2e1830887e3141ca3543ef87660ebc1f6c6672dbd0f8e392872d0f450ede2e084da85ef13c4277923485e3183c2fa8636850f1c043134209842a601a0e8c6ed0765024e01b88f28123159c2b8856d1b6d00ae127824d0eba0eda013c5331d8900860109015086e4922010c4350866408200cc02113aa0bcc2f5802713c20f8c00c8393125a25d200cd73907c6149c50c8a0512ea009c4f082f10f5e17ac010973907c60fc421886a1050e00ac1f6801907de0e4cc1781610e621b740488fb5028e15b4a6a928121d643a487a942302e205cc54180370786651c73b409187c660bc4d04021804e0bc414383e312ea07443d7802107e227845068a05305e05cc94089a08043009c1f1802107262782010c97503a208c417896c311b224042f5802109621a8415697df14d500861569411004e0bc4350828707c61c4c01085d507da177400c83ef041202443278093200a401c7e7911d202102462f5940f12ea07441f88090841325d40e882f10f5e009c14383e307260e44b7a8a5883a3286417886a1055a12ec79b408fa2be48ec15991ca804f25d401382f1050e17ac04782312d86235c46988d511b2237c4039379101e24043d782f7040e07fc104817102e6272c5259031123e0b54a26895315060adc15c81d112da1be217bc23105e25b0c46b880705ed023e0478a1881230bc414383e30f5e5bd4a4c816b02e629d41c88552811f0f8c0478527097e5b2a047c3e332120c9c143802b0042006404881650976023c2d783f3087615f4427895f31ce0214aa498e5045e536221dc5d5064e179cb4d86ea87e702441f184bb0b5e642421d990b07e5071611994aa819b1ebcac94027ae72130401383e3004200642938092804f0064b9c83e3098200ac19381650b5e149c010802707da033451c8a4112ee052c2f18805010a12ec4a740cd80320f8c015832702ca16bc2939909038a642c1f980cd127d0fce00c802b064e059414383e307e62a844c08a9f1546052c263873521dd24fe00c802b064e05942be8a05109f0fb40a585e3100a02144b084c712c52016c7b8fc88bc70fb41f783f331ea444c21a91088afb0f8c2f385d50bc617744c5898d1322131c39a895a838b00641f1802b064e05942d785273212179c2ea85e30bba0fcc25d896b087607144c5898d029a373c4c8857d0dd507161f19909050e40e40a28805109e2aecc73895f0b2e064c04298e510123f240e2969e900b05141f19909100a15f449f8acd12ae258249fc3ef07e6373c4b184a9010a2acc2058fc2900b0c9cc90443b87c6149c4b5801900560c9c0b29909050e0fcc5508981153e05cc81c81451b9e064c5519917100a15f421d83bb101e1abc55644c1943213041f882f10f5e0a1c4ba8a0d140a05cc0a59592898327e417886a1086224fc26199010982252c17887af050e60ac11988d92582266408280df12f1130621884c0933308cc04293912935264e21b921e927f0bcc4ea42f1927e0bc451089e905f2252c4c989f912ea0a1c0b89549045e2024960810526be0364c7e89fc927f264c49f4997a8b6169a4c9c4b5144124fe49f84c192ea12c64fc808512950bc61f1839105e10bde143819302962812178ca2105e20f8c2588553281e64041f783f32ad60bda258c3ef07e655ac10f98fd05ef12d49f2828707de25d44a589f925aa264a178c2f105ee2752178c4c107de0fccab597390032008404982ad28220fbc258828707c6009c2f183ed0e620bc415389f925aa2fe408991c90562422a4c9c085200d261e8038433202125a621a8439245d256e14383ed07de0fcc9159221086a402a49cc6fd127125462b6939692870ab417d428792ea250c25d82869287250c3508a1904625b0c46c8901050e0dfc2f597df05e629aa4a1c287127f0be45104287a7ca0a1a1f8d72f07c50a1e49f837f050e0f8c3de85eb07e1103610983e0850f0dfc1f185eb29d60a1c4a183e30a4e149481c89f1129628345028a1913d227644d0859701be06842b6977b0819250e4a18027050e178c2f582ab0042006404783ed07de0bec4f8894b13f227644ea808505163fac7f484330d6e3fc24a1c5eb06fe24b617a894b13f2)) (q (ReplayFast.packedGroup 6 0x649b946af80324af22f6c019257d00b600c802c805300642f640178052005c0b2468d8ad61db2345c56f2d9919de116895089b70f0426d461589d63672180c7bd2fb105d60ba83008c2317f430a45e5871e63a22eec6cf20bd175e3a897288b8317d470244af80920992243c019059e17aca0943f387ae56f21cfc7a52e110e76116940686bf08a4b9b4341845a55e2182c2290d5d0be63d6940885a70f24b3442d184525412146c7a9181909b61c3834081af0f2c7d14025870e2dca00fc5f70ced001612685eb05f2007c1458025000a092435b91d920ee02e408984b9096a12ac2468a3b23a2474c2198959154a523c54c401f926e001614680f705f200942f5824f0492092c1268a1d000a007c14591a3238644f413682ff13ba1dbc76a8a2523b217d4318932d022e3f9a00fc28d05e62742002c28d05e60be42f5800505162742002c005003e1edc4f284b1004a00a400b89dd02ca035a012c01f000a0b442c682350362033c01285e5095a12dc23e8005003e16342eb801725c2124a168c947003e0014bd7837f051a1ecc9b682f505f217ac1ec80df13a2283c14583b90b2a06a44ee84b112e227941178171041e1f544248803178e3dbc4fd84af13e90a362f58005059e007c11b9452838b1ebc0e2423fab760e141f988d681af093c124824d238624b489e4005933a08fc4a38005049a09242ee4005800a12ec11f824f049a007ca018025002e25344aa80d70c2108fe012801701ee0be411f80d70c22274211fc00505ea23941bf85eb0492093416697a9096612a439a89fb143a27d4512868d2ed1057e3da94ac800b285416887711282164c179828d047e00140af824f049a007ca0185eb07b22a444e3896707360e641dd80df14ca1dbc571961913290b463b882f3049a17ac12482cd01720b446cc894685a3007c2ae880510890a3617a8770847f1dc414682f5047d0a36002824f049a007ca018a8d138629e41dd828d14c108fe002824f049a007ca01899d047e2a4453e83bb14ca0a361c685c0847f1dc4002815f049e093400f940305e62794127824b2a16251c3d785eb07b2037c4f68a0912e20e6c9844005927e2794127824d003e500c4f68771055a057c00f87610bd6093c124823f04960a3416891a7225e0c1417f82d30d1646dc2fc867d268a23dc00297e285a7093c12582d1234e0bfc0af839f073a17ac1468771142a25042c983d905a60b5c4a58849108e083c1af878e85a7092c2f5815f01ce09248978771055a007c3b0824d059a46dc2fc867d11e223dc97b882d296e14e48d88487235d0b460af85eb0ee228544a082d105a617ac4a0801f07b21edc17982f5133a28744a381a110ca05c44b842d38bd60b44169859307b20e7417f891d12970bd44a54941846608b4179894092971eb43d78ae30ede2992402c751100924fe127824b2a161dc4126801f280617ac1ec82f305ea27b44ce8a15143a28244b8894703421ebc06f93088b83007c12782490b820d523b8c77113a121962c987d5041e234c43294150742157439e87788ee3057c2f5828b05f1057e0af8771126f0bd44e8477182be007c2f589d1133a285450e82f30f5e251c9ca884911b65054c5d855d141e0d6e3a8884482bf057c17cc24f049a007ca0189ec82bf26741df8771003e0be411d93cf06fe057c1ad8a1482bf0934124913d049e470c014801713ca0e344ee815f125b0ccc86c435b849a0efc12791c30496468c1ad8a1d0f5e25c49408a008ee30ab41268249004a005c06b905d1296092412697ef22911846124824d077e41da1d1c3a10c220e8a2eec11305990d7632f92d8805700f4ae0401f803e0bcc4e88937003e0bcc0158a2d0cea1dc42ee402b925a24dc00f82f3145a093c12683b10e7a645401585eb0d121e9c33a87710bd60f64127824b1e6246dc8fd835d141e267447085691236550a496c93f125a279249fc01f05e62744516801f05e624dc33a89530bbb17ac12685dd23b524de00f82f9143924b6127824b049a0ec41d787992dcd179e06a849d846e538200fc49d05ea0ab400f8a150bd609241268947143a28b42f389ed125a267411b89371f36366249bc55d0ac2283c0d898a6925b092412683c30ade06847cd945c8bcf24dc2f5824f047e0934c8a87f32a8a267224ec5eb059e127417d45dd851627b224ec9d1128e17ac00f8a15049e00941268017093a02e406b991513da0a2ca4784ab13f512765168249049a1dc483b401f945a007c00b85dd011a12722eec92d05ea175c2ef84b30c9d127649682f5143a251c2ee8249049a179c4ce82cd045617ac34480df0172040c3f6889d0966123425489f513f6008424e4611851a18422eec5dd125b17ac167884f89720bea3b8c24f049a27441e583c10ee11776472837f05ea177442789dd311627945128a1d0f4e251c4b8892d096627d2496cea52619213e127824d077a0f243b8c9ed322a26722eec76f0bb917ae3b88a1513ae0bb42f5476fb05e256a2f5c76f127e27444eb85eb05de27ec4a38a1d30562364960892d12951dbe4eb82ef0bd60924012824d002e1dbc49f8953129e035c4e8905d13f6251c50e884f1339254e516895713a1253e4eb8953129d256e1278249072661bc1aa4957878227b24a9c24b049a1634bd795a50f360d4410482e6929f275c49f876f129e) (q (ReplayFast.packedGroup 6 0x2ef41318011002a0ab451b879d081e0b144eb8a39143a15044f481c91c6528e67708f4f1c4a3b240e4963293af03446f493eb1e2d1e76302879d043a26244eb83b48f430884516879d043a1e841a786052daa2ef41ca826304d60054717837c946f167c2d08431085240ca519c091091e028a516c34f145927ee22f8652837310c40dc89fa945b18040b4873305ea1934502c5db0dd127ee4fd8f5a92330afca90463b923228122c8c7132a1a0ffa2a0ca2d0a8216441938091014618ec51984cb180657c477597591c6528ce2a0859b0b3e0cecb5e8f268c7718ec2a0859b0b3e5af474a4a2d8bfa150439985911d6e57c47754a05806a017c044463ba7b215042c883270c763b9c76e8e470c0a377c50280632daa28b49d08ee0945b1e84110826b06fa03442a089f50b22393c19385f309de10e448b88770f925fa431b4a058a8227d42c88e4f006604841f58327274205a41338ee1055a00440278a051c363b940e48061145a0b147614a31802a2622516c18b0fca00aa31dc79d043a28b41da83270c0a18ea516c327144318144ebc2c504c5171601182a88a8317142c88edb04421e844eb96d504d60dec95b85410b8a164476d86c9064e1e8411089d72daa09ac1bd8321002a0c7c30292c90f3a087471449d78b8a08741118221042e1e0c78445918b8a0c9c5108331065e16444eb8e508b2328b43998591145a17f439982fd04421e8474a8169072a0df417a93f6945b02440518d6d1806132c22d8e109443171477b95f11e4d28762778f7e9423024424580a28afb1ccc2fe94f70bb615f22e2c5c52706284419683291cad284619385c51422180413380150f3a087413182c5076a26249c18edd066e393a50cc01126e12846b6a85c51ada0cb419b832704d60dfc76e86050f4208841bd879d043a1b24190831f002a56fa2e2ca112daa1e0c2e28e9494230dfc5088540942b17f45e8449985721262508c37f0f420884135837b06fe4adc7bd8e7d06523a02507c35915cd28365068041006e374a506ce5b006637b2504c2b32cd5150650485411ca20cd472b4a099cfe390c19b8e80940b167c2d08619085d280608b944a93fb17ec19c965093f737f421a8f4293f3186c32749f5b16a3bca4f8d4c108f927b616c82c705f506e62cf85a1037127a6020815727360fea4f2c63117e927862f980410801276608982fa93af4e0c73f49cd80226182048c79d01221e5cbf6459d80c65b540e8d54b1db102460e88091139a30b2048c59b0b3a02444eb855f0aca30e24ebc59d0b360244619856b186127563d786aa939b07442cd859d139a5ad461349cd8b361674b6749cb81c21a1c33a89068f071cc42c8c45f27f907462ae8217043a16740f880d5139a272c0e885911a3e158468b45918ad6157c69241d1843a157410b81f103de034c4e689cb13ae02e411a859d0b4207442b5855f1b2a275411980e10b2227643c185ac93b31eb4c178db88b231e7410e859d1aaa0ee44ec8d6883a308742ae821703e207bc06989cd139636bc4eb82350f3a07442b08b530b22353c1dc8d6513b34bd41d945918b42363407082330f2e16443fe478391b24b0451a4591843a2f340b9821703de04f43ce859106fe397c4e383b30f0635940d4969e83a31e743cb821d0b3a368c1e383c11a9207446b049d7ad823c8c24684831e2e3c7c79984eb0a6e5ba4b3b89ab1db9272e10e855d042e07c406a859b0b3a27644f089d7091a120c78b89cb1e3d27862cd859f0b3a348469184c71a31275e4e689d913ae157410b821d03de1e742cd83c70782279429b856513c2358c5eb955a93cb1e743cb859b043a16746a98d6703a312c43fe831903a127664e6855d042e08740f796c103e203542cd8f2313b2120c71d87671a4e0af45e749d98f2e166c2ce8d231b6e0f1c4ec8d5293c3166c10e855d042e07c406a8d1903de1e5c78f83c71a9627661a887fc93af166c2cf859d1b6236dc2638da893ab2d3c2b58b56939b1574b6d49cb8a6e13ac6cf49c782e6564a4e2c231070e04ea0c6c05f00c206324e1c5892b1d27063d4949a937f24944388921117225724dec6fd185126ee1c6843b2eea0de43c8840c93731ef42068dc6936b004c9bb49b3808a541a4d7c6df0dae00a24d6d4cd1d8926ae096834b02c9136609084ef09b126a656a8e0c934f06ec3ae96b3076625dc9ad9486934702fcaa849a18fca57024cec7af0d59266606f85de932b05c40b988889323203cc1b498d8bfa1baa4c5c0751d1126063238641005107e62b481f892f306ec3ae953309ca0eca4bbc0b50cd20a9a4bac7b126d925b6174936292d71eb411f496784224f3a4b1c6e1005125862b08caa92bf1b1cb4193d08bbf08cca0540798bbe186c30c807900591226a998489290d256e3a0856111c2234ca514959805224443254957848257a24aac055298922264448ae692a7186cbcb463bab46262231cc63b0b7218e24a8c61d3035253e9668e6b0f860b3cb3a494da5fa517a2f4c5e91271006600c98cc820f0064083494b8032620a4a3c019311d1d5600c8754836b00640da49418032368249fc01929c9107e00c841e8c87006432146ff80321bfa49bc019306124b600c948c923b0064c21486580325e8a34cc0190d3103a600c80e8900b00649db478f80324fe23b8c019271507d600c81f48edf) (ReplayFast.packedGroup 6 0xadc8404d638b9e58726b0cd6105820ad48e74d61a43a0ae48e24d2595aa1d2415c8aa69a472b5455382c1151934866428b8f070e339a68bcbf9154e0afc56a4c37845e2c22619c385162530c63848378985b2bf40428be698572c940428cb098531c241be4c0d8a220342601c0b105511d6e3ad875713012f5e3b8936e97a732743a18ce0979f18049b2471f8f561c7a5e6c7ad0f4a36ea5b9c7970dd105660c7815896af634499a4b4f8c326102566c0d1043a2b3259cc0a3026229e2580cb1307022bb2558c01b15612bd63d093cc95d308c4b924ae580e609fa571c70901a12b5656a8fb1087242aa570d04524f210e49524adf8f621e0a56ed2d304c6004454c4adb844a0a1256cc22d04562c8256ad09f214e10dc7d74acf86de0342566c75700511c1e383870b00512b262f082a8958f08c4c6b4ac58ad650ba54bca9720892b0e9da8fb295831e8455fc13327992aee6d38dab0ade30aa55ccc3d0ad630da55bc95108551c36386910f1f9610d488b470d8e1a10e42198fc28e1b3f0421b91068e131c3438480288ab31d540da85588ccb19940684ab5ae6a56b2397c7270e5e0342559cfd9232e10e48bd4ab18046060a39bd17b219213c48ca46ed8b3a1bb2394c7290e6e0342557c43920f12ab68548fb9087242ea545d09b15164252554d25909e243fa553d29124da40b421990368e93477455387491fd52a9e21984351fe12a8e28384288fb71f6c90e4a8d80422a349204aa1a1665dcc8514a9f81560fbc1514a9b831e408a54cc5cf05092a5e0c79122952b4074549c18f21fd1f6e3ed92629523063c5b641e798ea0f1c65941e183ce07840514a8f806e017c04394490fb216e4b2d4a8da49e10e480b4a8b88723eb218dc31b00512a263cb8028950f143c2144a858be64eaa541c01514f12a06096802c8223044408480a294fb29f45408af1029a2baa540c14702962c0253ecaf516720514582417993120c7c0bc8a7c94ff17b428f4253abbe094a53ec55306f6185c32545198bda146253dc2bf0cb61f120ecc65b03b129e62ce832094cf299c53c90ad056247a253cc2b3057e41ea53bc6b12eb929d6332847c8aa31544c984a73875a0aa2538c3ad055529be3a881bc94db0af4535c2bb216929a6199833923e9299e832918b05724502532d14520d20ae48ce4a63aace10dcb5349bbad665e8223dc47b0eb261dc2524311862226ea1f8c44107e12986068800b1d1916de3da85870b6d296e2b893ba94b31e9452bc7850e31295624382e694a70b644bb4a51888e0fc2039c07300de028a369c1390da65a12527c4392bfd1f6e8829251204629343ed88250b8245d43f1887f1db2492c6f8925c949b018421b818f00660222045c0690116292e033854094931cd42e786e8948f0124ae34a4380460592520c1dd014528ee11b941c94731c0c292873a946f5f347ec4a338dc6262c36186cd8d8a1b324c5d75b0dc5002e005898a945b002ca8349b3801626ca4a8c00b12a12566005895887c7002c1f14a1d801660fa076c00b01d92846005972a941b002cc6f49f5801662c24f4c00b1ee5275e00593809223002cc2547a380163882053c00b014d1e86005983c8f2f002cc1c478380165aba3b8c00b1d751b36005939e8b43002c9a7459f80165a522cec00b0d99166e005955c8267002c09945918016537a2b9c00b27491506005931a8997002c488422580164f5a111c00b0ee10886005930e843b002c9b0421780164bca0c6c00b2609034600587a28147002c11240918016262c2154063919615ca005c78300c610c40c683f50b42167c00596bb1eb6398c2ce4063831a002c2a082230442085c10e859b0f06112c2318f5b00c603442f993d91efe02449f884ef015a21d443b92cd0f925b542c88e951c8e3c249dc838515cd024604880a30996123c71947838b361184005459d9402018a2cdd43b001516460c685412bfd12462ed85d30c9d06e63098820831b2844005859b0b3e2f4c7a1400b801616440c68541142258ac6f6400b831a1504508800b037258ac7a1400b8122028c247800b0922284409e87830b3a132c71244918122028c2c8848b092116462cd859f086214ac0dc4491831a1504b15818d00163d0c72d8783031e16420c6c18d1d2a06346eb800b27be12440c796f70f421e5a248d3df031a390c24887978e62018a248c18d1bae002c3148091014604f42658e1109221674742400b8f2e002c39a93df0f2d1e862a08e850be610e49f893d91d211e5e0dc8dfd031a3a5401a85410122028c3cb85fb091e0ff471994951f2d1e5e048879701451e7641287c92c7106e66fe8091014606e403184390f2f122c7a141b9942206e231dc5d30c99103e01a95ee8017085c1108223043a002c7c38f088017085c110840f0446087478484531df61e0c0058062881f063473f8de3044608842cd859f042e0874784840f0a5916462a080632daa18ec462440f8e261cc401a85410122028c03184cb01a23874af7849108723bea0c6c40f0f2e085c1f0400b801603449ec859b0b3e01042f9818d1bf237f4277852b0a5a10c42c8418d808203442cd859f031a10e43ce852d0e264ee447787e110fa022448b818f09de3c0a3cec2230442085c10e8f091efe552cbbc440fabe228cc4fa8f57141a28b46b680630f421c4c1a793d90c0a)))) (q (q (ReplayFast.packedGroup 6 0x31d45bf8cad04660e0464392c50bfa05e431e884d0c8632cc0f386cc909b17f41108e7d06011b3639e875512c203aa0bcc5fd0c5231d4bae84910c9e32bc110861b0e7a21348e481790ea632ca23dd68729fa11ec6208c7f16f22c440428fd912724ebc36687b90ef24552366c0850d9924e60428c4129fa3f6435b86cd99021ebc82282bf25a111eeb43800529fa1b3493f93af227a385c5c48aed08f62e2c3dc96ad0f061c0c5bd8b850efe451a23dc233275e49fcc1588d711aa236445c88f9120217545c798d50db62b7c37787030dfe2e0c5bd8b85290626f40bb94f912722e04262840908f62e1a2eac3c70baa354270bd3af24fe0e048e28e170f7a4b1439d8b010e0602148a283391fb11b36b4394fd0d9a2eceb2e91d68d9b1c8cb4380051d4a2e2457686cd170608cc39185fd2eba12443278b8b04421bac30d861930561d4c3a8817911a62df45c396ff109a218c1dc87df2a6e2eca8ebcfd9066a4072752c723000a53f48eb86cd8c7a3a942fe86cd0dd5475e2fe975d0922193c11086eb0c361d4c0bc8e15109a021458051d3897a2e2c06b94eb16bd385e1c08adf19125ebc70b8be2a39f235440c88f90bab1e1c2ea51c9878e19d42ea93930d5147169628c8ea387597462a8c47097a2d843299238a3631a2440c51a5870e30aa8d1cff31961455e30c864ea2ab31fc5888c8518ea2de43d4808525a23f6415f9044a2932dfc1c08c86a28f12ac5c051458702021464a8c8f19161ea40b98ab4a27b1ef43c1912b988244765ba83811885445e88983812af9444e64886751929442e7e79003057a404a883d045203a43be15e8fd8a1cb458490c82bd2479438e0988322a1ab42248ab82bf243942ee190935b02f542c6a99935b311142aeb2e900ca14f442c88d84eb22412aa65549244a14b13b49385099857642ea82ed7bf24c529b693d8931233529ae535905d14d9422e2769242a1030f04a17507f808e07940ef8a2ca0bb0b0494b4dd7a0ba375a83dd1ff24e249bc18691dea0f33c448b95077a2aa2ec48c95075a0ea42940e69054a0eb073c0e4910ca0d33d3c12d4f0984323c2282fd521219141366418c71070a2de281fcf8f0a5940e6020941ea06f1a44313502d842e05923ddc7bb0f6a1b9a7f8cb891fe22d7a7f9cc75070e2dfa7f8cb7916fa16ac5c74feb8bea52ec9584fe98eea1d447e6ca75092515462a889f49f875e44098c1350262028a7d8cc83302a31d27d4c38119251fde9af87f72aed3e8e62a95a716e93a063db8e808ccb5d543cb46618cc219927cdc7530f6e03421cfc90f11f20e7a7cbc19504625d3270bc1631c2d3e1e00282229f07199c331872e9e9f010c7a74f7fa16207248904f7b99a232ec66e8ad318d53dce4da87209ebf32cc64b8cad28fe2f9a7adc5d90ba2193a7abc63b310138be01e8e2e9e9f00ec01f90549e8f06bc755463b8bb618ea7a1d2452fba45ba79bc6892f813cce93a97dd23293c9e6258c5716ea3154621976317b927964f28bf29e471c244964f1fa63a5e844d64f17802a4f82788cf1106760cbc8724f11a3f20ccc8814f09842607aa045c01b01153c0e2b89726937f15944df468d8f521a3277dc2312a053bde3d2960c928300144a04a098bf2282224cc03d09310b26164975e979b1eac5e6447b8d2a11ea268c6c909a13bce3d68fb493730e444dc4eeb800a00a2311c62301a13b9e2cb952492fb08a44be4c2584863092772c2292a353b8601b9678902b0f2440a4edd835e604a050c245014104761eb811c907f0ae441f47c5857e1f12522c3bd28f90c6e3879634836706cc18d429dab9a0a745224edb8342551a618cc3104960dd276ac5d900364dc2496d74712590ed6916900d00c248ec911900d22be48b42fc843512550c6e002831b076903a600280e89d9339e487f916f066647da761cc7f19c20f245f8431b853a0c6c1d94ebb8bda146a755c0b1055527d609989f49d4f1ea4bd394289d4b132c00c4e958f1e0342383c70701a13a463d98778868f014c1a392d29ac70a046b1827e9d132fe4386833b1519191632280289d0b1eb4ba18fb49d031d440684e7f82b605740164e7d8d921e3a73bc68f0d2226ba737c2250501398e75194cd2b16109a4d6c9ad2a152ffe68c8bff1a3d397e8de92a1232a37b493a4e5ba02a48540c790f89caf32cc656856f17cd39460da85549c9f0aec157907e9c8755ec5f542b1a3ae4264158917095632ac40514e3b96fe32cc6438c75195a329c0b896ea9c6715b42b58bf6861f049c1874e2f80824132714c70b0c4d389600280189c43451c15e91470566476270ecdb91fbd369e6d391389c37183cb08968a9b5f36bc15982bd234536e66dc8ff29c2347148ab82b3243937f61248605135e098a6fcc5cf0bb25dc41324ded808662f26f4c2b923b1378e6f18fcd056e3f426f1c2b3057a3f9a6efc3270dcd375e83b8f5f056a0aec8a44a6da0ce29b484b4a1984c64b4c2e78a189ba741d415b90889b9f173c2ed86e29b730abc8114db1af9247aa6d7d12b056e44ba6d5d1cf055e48726d3d1a5055e46da6d1c667054936867f382b91f59367633380d094d7497453591989b2b0aec8494d6d857a0afc8444d69831e2e3a59cc3a71671359682e97ce950f002c54380a2955f0b0415b8d65155e3ea26b3d24b204610e49314d658582) (q (ReplayFast.packedGroup 6 0x3ef2444c6630cce0882412cd611ba6424a3add73125d204ac09481112a311b966d591648c93192486a8d9522c91b0e09883248c9343546b68f2a892f55dc97c8a5e85f360bc5af41f98cea1e9c0fc42d385de5332062d7af0dcd021e04384b501890a86070979a810f0a845ba82a118a60be404382a11f460314218900d05a648e478d8c55188231444118881092e56cc916843f2a42488a24bc2310f565d9462542f9810e0a847d180c5086218a462a8c4118a208c408a98b927ee18648d5922d004a522444442d3822a098c8af418d82120632150c087018a0be4c6982d3190631fc4ee8b79209a08c437387b72f5e2f843618c7b0dea05cc24b83bf07c231cc108823b0ea64f0458882fb05ba53e4c1382a1081218a4571860308cd125ebd78be116f231e40b1814721fd0b4e04382f905a61924bd78b5f078a53f424b833922dd1b0e3db8e010e1e587c99a8b5713121d4c17080d08c93258469042d3810e0be41c382d32f5e2fd41e28145092f058c87f42d385a60e1c69083c70cea2b1c66442f9810e192417c8b7911de5ebc5f08c79028e1b0a17cc2f9092e5ebc5af83c5242d125e5c5875b171d0be624b8ce30dca5ebc5f983c505f2331a372cce30462045467283c72e825c945f9855d0ac21b942ab8cd6892f209408a84970f6e24e43878e012c3e3b14170898f01a124e6bd789390d8605144e28bec92731ebc6698bf502e624e224bc11504c6457c3d781152c0e125c6188a6902d6564a412c82519c61eb464886f7046205c4b998cc6904b0454131915f104a5ebc4c692b72651263653486c2904b1ebc118811504c6457c412875b19cd24e69408cc8904b125c91d8a692c1a444a324cc7f17121924bd78bf1028a1b0e0b190f08c9333743ad8ce08c8f183c9f5440f94be0384a5442d399be0e1c5c4428d851a2e341c18b7a851b0e1c7d44087818a10c4389828d24fe4ebca7e8087227a48e4806915f1e3652e4412922d0f920bc432391aa810f031425a828d29fa03141698c7f1902021c5bc840f190a5ebc63c8be102c6051c51b90ff057a2a5a207c675081e0f2ca758be0881f08c46a6856b18f1021ea7e8713086248e4806915f081e021c30691ab245a191e96292ba85a70a34a7e93af24fe0b4c32397af02c619245c18b5f078a053487f464995be5ebc0b18381146e304419a90fe8c8f0b4c14692c5222e191c3248b8b171e0f1c8e98b01305608cc8e74649a9fa2632323cb8907024712169c28d29fa457c16997af02c64ca2169c11524fe1ef43cb86ea851b031431486470c9219041698939051a31fc4ee8b79190208c439186c304461f8634097bc8d872de43248c81190a19d454b89dd0c8226f436187e0937b05a463892b724220d648e0983b278e596416c82df00360bb42a0947892e3129c63b491da9d6058a146c939018a1904324864702d218a4391828d2f5e058c4de897117122e2c5af8b8304465f8448e8b80937b28dc19a833921fd0a3606282d312721ef4324828d0e46191c324864102d22634ba381e70d871c8cba386470c921b0a4c6d11723322a5c19592b7242125861e3867524b924e6169816904ad23be6408c850eb719d491d464381560c0616e977c851b2e245c58b8f0cea0a3432142d3818a190432486470c5227446208c5116ea314c11882d3223a1c144778c4118ae1d6c50a83008eb7274432086470e7a1d6c3aa8c45189e0ef4ba442d398a22dd4062864918a631044e886410c8e18a439182d311df5ebc111891d11d7312c5ee97e118910b4e62b82d329d62f72426d143056e45ba3f0c6410c8e079a361c79b06021b244028517ad0e0bea23dd471003a3e7a1dad2bb2cb260920f3c72b0e4611ea062c51703ce145c0628c41076a447496281692d0e2eca1dacc4716ea403408a965d010a098c25e900d188e0ed491c84390916488a1dac1150c9e122c30c83b48c871ff45af4517a9fa145c06245d5891640ca28bc48f14d505e68a48c74818b03140bc81e79f46470c8064179818a05e432181e7097a145c6418c7f16f22c443d680851ec612ac63b4517818a190c0bc81e705de145c5c68b8907062dec7008b85097a2bb411987ad16ee2b4c8a34517897a53f48d291d683cf079c6418c7f16f23ec464087ad046256b4bdc88d70f1659ba0f3c5170baa2e345c48b8b070618c4c138b7b03ce2bb22eac38731963ea466f870f2c3e3b145ab9335046255b44c496c311aa236447c89010baa3e6c69045178a2e2e345c48b8b170a18c4c13906d15da0bb45bb4517870e632c66f8cd304621ebc0b996c311aa236447c89010baa34843db97af17ea051455a961b234905e606291a3018a31d4658811502f232a428b87b70dcd145e37485db0d861b1c3cb817f0942145a0bccb7f195a08c43d69765194d0316062884d188d021e01a82f100be183c47588ef259a1f8413a9031010d03160bc94fd109a031408a900d22be48e4b2e8439006a3c6c07b9223105611fc73d87e92462049484640c5909a05e406284bd215503162fe884d02f2193c30c861b29fa31046288b7518a61ebc806915f235648b401a8085086a488c91d848d0bf242349588823018a4b34a988ae6909b05e432146cd822a40348af92390872488c73d93492119190ea7e825688f7088c3cb898c83cf0bb47004179ad0e001423d8b17188e) (ReplayFast.packedGroup 6 0x10ec05b81f7010e31445ba8c5318aa164c3d780e3188e18c4ad692392086234ca9a965d06225f7c1768c4518ae30fc70086892e9e3132071c1f718a22dd4118843b18a61ebc2c9808704aa54d41888c4501c65f7c1768c57187e38043448c4d0dea54f4a7340e3887607dc6298b7518a202dc586982b11ae234c45c889d0c8e119c9cc81f716ea0954a9a80870622311407181f718a210ec6298b0d3056235c45c8b752a6a234c44e86471d8a313405b846704620bec13c827b13a2100c23f84050916312c2ac87df189d038e0fb8b7504aa54d421d8c53161a3144c1588d71172234c44e86471d8a31340438311016e0c9c6288c53161a60ac46b88b92d8a038c37a88d311b2240462287af0b260bec167888f0c5618bc26449d38d3a4c0c079980e899322744e989cf094e2f246258c490d461324a2c953d2f31223e8cb9043237e1aa42fc803500fa506a12ac4b7087607dc6298b7518a202dc586982b11ae234c45c889d04aa4e64233864788125b1452f8c4d0836312212ac1f718a210ec6298b0d3056235c4878b75201a01f405b92390c5e18ac21887af010e0c9c8af825510462204323843f245a559420b46478862021c1938d6c8877001404380b70c8e1b7cb5686ff0cae1c0c3dc927f275e1e0c36e86a103ee60bc6288b751896315c5ee888d19fa051c3d4843b25020d241a58a97146e56e47e3488d98a22f7462b947f1889191e25e81f705de12d4b2e8c5116ea2c34b868c55187e56ec21ec0df280902de31481f70c8e1adc05b83f5188e31445ba8c5304621ebc2d689d911ae223c21e84ad2cb902de32380b7095a191c05b81130d6e07dc31489d9111902de35b84910ca607dc0028087064e597417d84c3204e60bc4f69303090211dc8208a8f1fb202dc7e386dd09e22ffa547d8451dae40ec9f38fc693db3d6c5c2865293b331446298c4904625152475cc5111d6314a446cb9b173a2e543d786870d5a4c8c48246cda2be5f74911464783ee18a46288b7504621adc62996c311b224044ce85518d0e129c62442f98aa2028a0fbc1f727320be453545178ee200a217cc48d03ef021c0fb8c111b2a021c4f68517010e07dc6088d95010e07dc6089369109907de4f6871303ee0be43238ac315c1191e4f681f7010e145e36f936513b10be680692392356191c91141f793da1b340438bcf03ee29ac36e80b70a2e497485a8a972246072417c4517952a55f20fbc0870d9a27b45e79369151e441c28b888d08623d6c9b49107151e10d40028c71057a2e140fb4c71800a2e14926488d88623d6c0029369111a2e1630c89ae8a2f0c9cb15851723312a3e5c2917a8a2f145c167884d064e00dcb1585f722de44dc476805f151e21fc07b87e3011260bc9f78d60979f48ec9a89369264e457a384c70906f52d5e40c868725fd1886b0f84271d4618841bd49ed810e2f3c6e98c7101ee27b45ab93991c2e2b844f68b5727322f3c63880f71c2e2b0e93b954f158636c46fc84391a41385e80692392476488c8d5805f24ee6262638c08713da2f3c5ab86cd05f60b3c6e9939918e2385c570cae11cbd385e70b8ac31b6210e46fc4e5fa54a411493c91c10be6348270bd2771586553c6d89643106a21f44768df9a1460b049224db19f660b0480e4d21aa9623b2561d0b30582496a54acac305822a52638d00d2472488c9bd91aa979f26345abca6b13da276608980871a421b3417d82cf010e27641938bc9091a021c1938b572f1e2ace15e8ab297934a9482291c123322314b3e964296af60048779801057a45ec8cb81d1226d2766193900d22be48e404788c516ae208c8d592cd2c860b3c4ec49ed8d9a194c25b86cd1dea27b45e792e30026180463893f7016e4e6432984310c520bec1678d95055228ec6d8925d152e448c5e490b49b631b346d882c1248a40748d98a93151e02fc5af4db19f66428c8388ac3151e2e2c5c69827171131c68469333247527b6366865308aa29ac08980870d9a27b43298431064e58ac5c2cc7124f127b6366919913da2132569c69d15a527b68bd85f71fb20bec1678653086227b489b8449230a517cafa88348d9b1b3435b96ad0e02021c6d88a6b1b2a0bbc5c246cd810e36c43668dd398223652366cdb10d6e1b3404384b51b2a1a849cc8dd31bf22a865508ae105825e3a6fcc2ef2b8a0c446a6cd4d16fd374e8069239244610e48d59239211a62fc9114db1931a1b326d5c4bd107a12ac2154d959b2a36ac8f582b524b936ae16082b923a9365683e90b5056e425a6b6d15f2c56488a366c6cd010e3486608884d909a36c415e82b323a9213642691988d9b1b345354ad381e60b9a366c48d097a1efc04387fd0956123c35984b50d6e20f400283e104261b34370877929a22b4c3a9876f06f60d5431395cd0a3610a2366c7bf097a021c3fe84ab091e12d435b83270d9a1a846908bb32f1e1d6c6b0ca97057a28da6a6cc87070a32c2690ce571cbd1b368af92232c561adc3664c71857a4912618cdf9170b571435c86b3000a18141a48b851599304616c8a1506220a9476a82a297672e245768b5f171e64745c04b85887657125abc2d9142a0c44ada4ad3809a1d6c0ad80cb005929a69e782112781285616c933a8e2303444a8871093bb006c0de8072937b084c9e7498d8c0a4d9249cc2b7057a44ea477c0370082))) (q (ReplayFast.packedGroup 6 0x3e2ec7992449ec70054a9142f98a16142417c4f5b846604ea7a1c6f702e24c2a0dac1b5134d3a96036844b1d19398e21a91869a735f4c618488f911e4dc269bc4331ff134b6a858e629a573a940f945e99a5634b469c85e91a6d3cae0ae85ed1c2d3b5649b8e769b7b1e1ca224abb9c6630c255ccabb157215b42b88dbc95c71eb438d47a18f422b8a5d8d0df17624422752c165025607c2751c03700823eea73ece17139939de10d821503d5399e52181650d5e04b41be4e1186d20dac7089931014535866b0925697672ecc3af4e5fa99a09fcbfb806f0949396e13f93c7282d36fe5c78b870ac22e225e6cbcd0f521ebc6df4c0d981a0342721c233323124460988910861b3d0c18697dd20f52a165428afc8ccb0ba433247738ee60e52630c6890d0e318270ec4b30a59385e0f281df014535b61c88532952f542c54b931c9487004c5214c0d844a1a7a571d3e70a9230346b64283a5760a0c57146d18da2556a708c0a30756438a6e9c7512fb536e60e490b69b43332c5f583c918f136762938523085135b63d093d29ac3494c8fc92490c2a45ca6aad01f248e10e492f4d4f878631ca6a4d56f19c915666438cb317ce15645bf4d219a9e15846a44ced8abe15ac6aa4c319c863312367d6b32f420ec41d786cf2d052f3e1189918976706c42aa4b95939a09fa54bca972f412e160f993bf1ccd2d4622f81da955f10e4a904a97ad664cda545c3d9313d2a1659383c316291fde3d387f6861b463c8a1918d061a454a383c7990f3e1c1a541cad325764c0a4ddc9bb2b9929ce8b890c30396418233ccd210cf129be14082250ea60a0413f8ae5044a006c00e8a6e941b309c05f8b5093db02c453945c58cce0ea42e28910934f1d542ad49a38ae22fc2323c233134503be3238c468123002c051809101de00b24c9c61909f5261e00a949292d3029ca8c4749932625a44c340878972021a32ac5091419175e5c18c89070a3322206cc8f18fe0e045c4421d954e1d241598bf8810f10ec20682f5010e0874a7e4087843a27b435b82f52256021c177843b0bae375c35986550e4a0f8c2d08da28cab25dc3dc87fd010e124c1f18da3134e163a2ebc2f522561ee41f08211044e1ff417784bd155e02e435984b50956120c0bc8a8315162a149e085d7010a2a5c5bc8b7b16fa2d7c32a8b8695072a7c541809695172f3c5d98085150b378c6dc964a93db10ec4f6840d8f721032348c6910b4127b621d86b71516087400289ed150a1a44a7e87250db60b2c133801307c6088c143841d1fd12a16545821d0d6e10ec3dc86a105de0bd43fe826129f620945ee8a8518ae0f245474691800a1a3c3488018951708745454a9582e22702545c43b0f720bbc17a80870ffa2a2c00287250daa1b6c3c783e30b42368c3728c4316ea31445ee97eb18952a2e21d87b90ffa058c17a86b7097a1a8425a8c3115162a5210ec43b0f720874206c40d0aa52c060f7848f03d5107620e84210a552a5e6318c9905162a5a566c08504665014ad64a9ba6be33b40824a959ada2a145ca82b717092a1690d9215200610e45424a8b85ea3584324421d8d6e10ec25e80051cee60bc17a808705de1b7419386df07c61cf46ce84b5043a368c4468f5f152a4d9cc358a8b09562ecc6e98a9b017e2b0c5fb4a95897a375c3ad84ab1529087617a8087087614ac39286df0d6e12f40028e770f720f84108982f05de1b741938acd26ba08745808e290842163c6d083af06962a546218c4b2cba2dd45ee8c5102e20d7a54acbb3152a374c0428df99bc638726e9cb2716422bf458d83cb1f152a565f38a95079632ca6d0d6df12ee124a6cec43b05ea021c39286b70f7260bc17786dd096a36746d1888d1ebe35b66b696469b3b0bd417784bd043a2c0461886492dbe1b92618cc432cba2dd4628946f18ad2c0617a82ef069230c4ca14aaf96022c424ecd61f0a55253632e89d8882b253420a4aad9b3a1ffa545ca8b155e2ab24c9d227132640126b6cd6d242a0adc8e34d6d9ada0adc6d090029b6300f4b294da18872486a6b6d1cd08723f9221dc2f50875358635c84bd05de1ff4b6f848f107a176433384ab108a43942158e5701c6456a21dc4b50a6610ea690c89107f933f65fa838517c531c61df8ca297ff2fa41e58cbe951f31045478c84979f31445868c4917ba554c62b4bc997e20f2c6704b9da12a474415c924a970b47348e38b8523412e5691f9229235a2e1647798bc950b486c8019215235200dcc5e43b787fa0edc5424ae1846608b4575471792161c5a561c3cb07822f9254dc1e71536079c0c78da0952f318c6628b1b291e32d254ace5b2c563f440c790c2951f0f2c5f04a37806e010c7e74939a44a58ac8b046e58dca24e470842eb85d653324eec5a7258627724f6c2f503ed277651a958501be31824ecc5f9269a096a146c28d20992746911952122bd223e00e89dc8fbf180c73d4647962e02fc5f34621995e19d46594559aec632c228ac515157d13268f1862084ab04c419041f791ca021a0f3d0d920a60ae488240e3954e0af454640b7849a22244d781e6810f021c0fb80b70876038c628825518962dd4962982f18862f740b8835f2d0e597212acb7518a61ebc62582310dba315cb8288d7117215ac962982f0f7a310c5ee873b147205c40a386ef189a22c4b9e850481c7) (q (ReplayFast.packedGroup 6 0x1b743b8864c8a2f1ddc3ba87970a2d01e610d81ab00f1006625c80188f6b28143028a88803312a400c458b8bfe27e200cc4b300325adc2da87b50b1607cc0f794d127ba06ac90e994101a6428c914922b94aa0bea914c0192d6e16d42c581ef04364f74a6898ff0f6a478c91482f90a3d48a6b5b97af0e6a14ba912c6dd0a5d487600c858b022607ca508c4a915ed006600c96b70b6a1ed42c5936d0ef2120c3a781f1095263622c2d4cf0055006600c96b70b16035490e442585521764331822280331614b5b858b00324872094c09f1f25006625d84a909665adc2c580cb29a2567c00c804d000a148c2f6851f0a8201c421280f5126e281200cc58b0f6a1de43a796b727ba53440ee84bb000a12a425985b50a5e1b7400c87312df258140948217142210a416f8626a44300ecaf091d6a43b5b942494eb78e6a3ada90ad5c1299e59aa69dc6870d1234ea8a2cad30985384610d81af2289095670882549eff07cc7bf8bdc86fb166c1be51ed8346511a77dc22f139534a652381f6938312f404a48b78f5222dc4e04a7191b2081ca2b48e382e20e0477d48c3aabe22de1039490881703849af840b0fd9080e37a8741098e55fc45b88b91186238c1019432869b08bc042944081d31eb43d48d28819b47b41a680cd02260e4c1c682f3242a12f44db921114d608fa066c0cd027a0dfc2ae91ed07260d34538815b03d203a40b584bb05e648745358c5518a247fc5ba521da3da0e4c90ac4bb2ff1484690887af2e15484666e87ab19bd47fe1189425032547de5af8b7d077e2dd2538c0cd047629c40b051ed819a08ec0b28a718216085a4ebc9d7075a29c43319314819b47b4026805314d612dc17982ed027a0dfc25e8b7518a630fc62386890976314411880cd2f7205c462a8391188547b625b82f305da0dfc25e91ed18a630fc3448735188e315425e976918a547b625e84b703b60bcc1ee8047009a014c02a8013002204f41bf97e5072212ec25682ed23da345c55b8d1d1bad47b625e8b7f195e321c6568171019947ae68e80d0a3d319741484f93807a3e4ca594e2f9e9e38ba53fc70314fd262e2fe898a8d9b1b34618c2ad03ed268e4d18c30a3cf4b0c08051df812a07da8eec4eb2cf5476e2789670a3af00ec95851d5806a57b28e9c7670cf9473e398845f1465473635b89faa3930b6460894faa38f143c0c14e298a0e38a228ec4210a394716b2e8fa4a38708ac4e5428186de0a028dfccad16fe32c44b58c86a35b4ef424951a98a665d44296423f988631545ba823f18a137a66f49262a34b46dc9bd924aa34314cc8214d2da99a34b28cdc2a70546199c9564d1d8cce0a9a68dcd1b0c62347282bd2b5277e275a7bfd19b20ae3dfa8cdd0ff212e072c92c5117a22e4a9a0c1c0750305461e1b38254a2f73c244eb8f090b352afe1b48abea2b7542c0c08abf874e028a1bed0e306f9142e2858abe8b97072485445bf8b9616fc33e42778c1e09da8aac0152591452639891478c7653da074c0e91c2d451660182e6816302c47c182a8a28717e4a338f66a27b6354375513b896e030a85bd0b718e925464a8842ca16b542cac5842e9a6b42d45fa471fa7ea1c7a2f4c5e91a6929c605899310cce29c2895c429084e0044c0c511d813e58824f2c9e517cd3e3e7c79334a14764c41d68aaca11713c4845503d8cea2fda7ddc4ef207901de125807700593aae7dd8eab21462f7288bd19b056647b2889c60330e94426bc3975ca20f489417b90f2a1cb0b047e850cd9392313a502c5cf14092b3e3ae95330902156a564c2e1159d0e9e05883a71592438a83cc7070a3d04c60989078a16f311c1e28be6a0f30954baa8a789e233c44866907893e342dc54740b3826e02cc2a789f09acb43946564a679aca1f1c21b8a66a0d70b048354b6198aa2d8462350ef839615e2872ccab0ac62f9a86fcc570ade314272fce5f2e1a2e2286ac3b9078e328a855d0ab17b9349e9ae836b311134063d485ac8df30acc8e8427b8bb209ecac582a90df12a2e1178a8a93bb08cc4ee4c019802349c1e18d00a16f42ac1e38bf6a1031d0c8404eab878a0ee45f24bcf98ee31fc5e78b789b230f941f392649aaf13b49104abb8b26165c2cc8d9093472aec4d18ce09aa71b5c4c0475f8f4a1da2311c2812fee1d7c3114ab185563aac0578ab09a430594a62907c987b1eac3d38c3c99db34846768d570aca354a76ac6bb09c1272e3d389ca95d30e1c5744e3b800a3b52095c12b30fd2f362d18bcc96a31adc5a842e58cc60b92540c24f1501253e121894e87471e141d1417982f238ea773c22b28ed256e2ca895a94c71eb45314a338bfa28ca6a5c3d71dcd34866908d4aa16b33642b18cde94cb2b842d442b18562299267eccfd16bd42ce84481cf039a4142129c03b04a542ae1e483c518ad428e1dd8c44a127261c95544e983de06ac0d884e8a113439c90c81cb211141f6094851e8da304b4368507ba66a14b2368d4ef0da20c72838c58903e541b666f904d991e0e145c44ff98b8a03427ddcbe118820efc6394133af421384273950b05be04ca727c44726052b861188ae0863f0c8418f813527810b9617297228563393c15847078f261c1a7d4c449094906ce19081b3063d397eb868ae09bb74aec9818e5e8a0b1bd40b98ddb0a093e7e5908b1f12662c527cdc56b1161) (ReplayFast.packedGroup 6 0xd3c9258a2123ca580c872828a8b97436c93c428b84c242a42e5828aa1cb2f8416585caa1b728849d48abc94430d3c510509d88be3d02072c3d70dee03921aec5f706b9413e21c98bc9fbf3f7c0e681c921713f7e84e81cb24c13dee05d807d001d35266a48cb29b7336e40e681cb213536e66dc925e9e6f0bd49cc4e7788aa030a6c3d01d03923eca6c2c23703d5360e3d78a289abb124c2538af69a770124036933c9a6712d44e04d0da1f20ad486d4c1b858a4ef25dbc457018506e61f381b89703440c5a890fe936b045c4da4a6383ce0adc160904e932b39dc8bd47c787965dba37cc7c7057a1be23e3d2ef227d16760ff88d5101e508211dc2892d65009e25b87c7004d042e6a886750f4e50c2013c02702165a1a098cfa721ca3f7a085c2f31c12009c39a82ed04761ef425e84ad02160e44098811314d60bcc2ce47c7a5fa009e25d802685170ad45ee402785da12f43e38c6b0f8e12f467187c7097a33744ca95bb11a6227446b890f100e08c43d687c7051612b417684bd19763deca45840914c6009c64849958f8e12f45c547c785161f1c31887ab095a0bb463097b711fe241445c890f11422e0465c8b8918d25b44b53948b199e26546474b8185da12b463097b711f64de417997b904623edc5ba8b7717024c14bdd8b7c8f8f0a2cc5684ad0226045c17682f3097a34ec5c6921119be32f462a8c6d046256b4bde88d326f222745e3948b0512102421b87c7273234924cac409004d0a2e17982ed1a1a2edc25682ed195a32c42c98ca518be2dfc1ec80e7046256ec4699379113a50e45e3948b05120a2c4ca8c970faa066c9e04bb785e612f45db82ed0c4234325dbc4ad02260bb417984bd176e36146998d831776361c6878d3b1ed608c46ae94450aba15bca5f8c1a976f32cc17982ed1e6e12f46568caf261e241446d95712b7615ac5db530f923e317a686c4bd1a162e4c6868ceb16c24876118921c9e6f12f46858b931a1a3cdc67553058226045c179930507ba1ef4986c53303ed4c2e1c0971ca60b1ff40668a3aa5fb0e4cb434a578d120b5a33cc77b14ad062e3b78778823702742fb83e50cba071c0e0803111e619e44768ee10f4e21d407c92f1051e1a243568905041e046c02e818aa5f30d9c26852f3809e0b2c13452d5869e0982948c4f113c148a61f5929083b317e40ec424d849a48a28f6c5f726811e462b391ec8b8b1e442e245158426145274acd1d28f5399e2b592d486d71e7c1b54d299c1234a2717c06f302d1476385851c9b230fd47174af587d23642520c0050f663a5223dc1e314810ede2f883b6850711ec9e3424b84960a0a00bc0171ccd195632a8af48cf317dc33c52e38c062dca4adc7a912b5199617a86648b8b1e6c2e24515843e14522f3c5830bcd4b66469937911be0f6440d82d702d6536a96ac231294505fe381959502fd48ce29991dea16729c4aaf508f89ce48ca844d0b32112423c0e490f29493176c52452cb858e506293fd3af24fe19aa964c05f006e17dc76c84390c1e21d4c5e944912fe4fac96686a5045e5834b4551c9858a4722926c65d0141488615f8acaa28749344fc41d9813e3d9c0ec865b057e48842b49142a57f226c41696c6925710dc49551d5808a60a2495c061006a4754958892b29721e7411788230f56583cc2452bdb0e6226a956c0612bd656ca909c1f317b929b69098a6ca54f0d4406481630032599a285c6c70a154a862f69078a53347c4157919ea51f49f48248435251d4a5e177827ea523091cb0b528d95a20bea1bac17d06e9387670e852ea457239429646978cba1d9c47942998d2e0a6283fcb8f192a0e14673498b8e62262a046c047022e0254046922b011641fa915d22b27060b340f181dd136548ae2038837022e26d491582c7297e0ba4155522b858e19a4249507f808e045c4da8f1727e620dc91594bf20fe0aa2915c7fd15a21e54915507f8bc21744bd794eb0dc520de08b907e8e8f20dcb4543078e8e0c1ca8b52858b0607ca941c03d286d4a0627892778082055c9cd8400a3a717dc8e952719ec65e74299973100d2019c11c8a409b87370c2fe86c70f1d22263ff8c0303d51b460d786d1075d02de35b8889016e128416e97fe8b97172c888459d819a3b2462042558b3a0952837d271057e0af48375271a36e0aec839526f85760cbcbee4a7994f25c7c5f04a79828a5d822d2c3d50b491d2e35b860113f10a063cc8793044a0a021b5c79306d629e22d2c74b0b2a169250ac2c7142933ee9a1882b0fd2208c97b803b0cb6027c2399469018e14d4b794a1585b221cc6088a1507da5d14c548adf29fd1dfe6828b2d19f6346468a877f1a25056619c8158a4db194c9fd8086a4d7111c8f150938ece315a228c11708a2593a45ec06b2671140e22398b2813722f4107809b0a051e762fa8f1b086e1e726e3c5f5086e01848ea418d831a424a1c7c38f1b8d49961fe87e710f1494608c8166a49b117c0fb4e6b8c02455a33fc1170cfd33c61678e6a889b180430c844d2d491f9e04e92cb0fce1f4c94480c7078659aa677d3372a152a566778cf119f233dc5948a951721491e2fe87310a2e62020fac0d107c653fc0fa5243813e3d2ca6794b2a483587ca6697b4a47b111c29942998e9e0a6291ad45b272948beaf98492a4532014bc6521d8d125ef2851c7770eea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127465545bf8b5a2c5c6578cb3195a2f344f28e571e76551446a88f90b6e325c3a183c30ed916de62389f713e60ba43f98c5e8b5b32b45bf8231195e32cc5e682f316c216b446c890105da4c3a2b3c56b194d075e6568cb303ae2794657856718be3dac62385e7195615846cc82f3162d159e1768b1705d232b41198cb30e862d8431083c1158a329a0ebc56f045a55149ba81d6843b60b41a783e081db1ffc8d640718f8208f425d85b70952161c0af93dd00e20f84b4485a3096612e400c881701da159c524821c8af3087cbcf421d82be5a2400c823d111e08722b3c9892e26095210ec7c1047a1dcc1f040ed8ef21b141f08abd0e9e4f74b4492a703b600143b08327071a02541a286e114de4984912876f1c520ab427c80ed091a4b84ae882cc81db03b410e8567300a24c47ee4567a7fe159c7dd8fc88acf3b5cc228fc4843b40ac7e09029204a13b4c0240eda2fe03b410e803504b6208c4158829104e2294466886d0fa615e42b3910d237249ec93e91fd00be16fcb35894f23c1159e2b3908b0899159e1e981cd0ace443c6558cd70c6233622bcd80514da2ec42bc81cd249108768b393ff218a45f40e68bea81db00dc07693ff300a59fc83b40ed806e24c412d97dd105620a421c887d10da643494e91dd07a6073488f40718f82161c3bc874f27ba057ca689689047a16dc1f084b3254e12e40ed8817095212ec002801905d202547048071064e0d1437092250ede087471486270a1e21a40768483155a21646fc86f9107210e488b8e2125323582434c48d25c2004c1548868843b0f8404a82e903b60b6416f91e313ea087424688699bae47145ee421d864e087442ccb612cba3f2c7ee902b1dae411a10ec327043a1be441ccca7026758ac9ff4071847a12cc2db84a9102e1f041f085872d121de4a68815f0d8a01c429740ed9fd203b4249407194920e540c081330a3e478c03890e32a15205e11e85b70f82204639a83e0901b08bca4f474b863e500a337d60501ea40b231cc2292d7d184e0b185ff878a15a60a2844c87a31b644b14399823e0cb494042918d8e2af2000c399065e17e43b3865d07a221a443692f110520a44000825a89ff1adc2c5444d889a430c0e890f9220a123423f848b20a643f40ec9100889b11340e890f908a643fa226c1d1018643e21dbc5f7107223720e8c1d11f7e3ddc87f41778c26019402182430bee0f947068ded227e5484b1588750cde0acc44092cd1042234420b945f15ce2f1c1c1830302ee216475841d187ea01ec1db90c303a210c421a843921f643fc881844d0e96021c73541e78a46130a0e8d1050bee17fc82988ed10f21f4c43f87eb10ea4bdc44081d1006e394c72a81e721fa196c04f968f024a47b47a584731f26038434380fb0f4e15a40d1874103aa2034408889d11821f54470890114be50cc27f95b30d59079e88285f70bfe414c47688790fa621fc3f5887511024bc40e883b7218600dc23481e721a6472486c828f267e57e4b3582cf01be1a2440b87a7299a0b5c87d93792d2257220f3c1e722061adc02f91050bee23b443f87e3006e02245c090e715261cc44fd41e7a20a17dc47688770f9221d496683b703ce430a2ffc3b707f2430a0f3c60f2a965a2c9dc90e706ae1c4c1a7839483a30edc861910503a247241fc8a6283a3434c0e8827503ce440a13ac037209d079e86981d1055a0edc861807b07ea28c404381f708be32ba0e8c05f055a0edc86191050bee079c35088ed10ea4b342ff90e703a2440c87f860105f60b3c13a845f30a917fe02f82ad03ce28c48818cf105f50ede2ff91031db221dc3e484392c560c9c8828ee105664364156891920a600dc0f392c921a60b6443982fb0d420edc31c87610e26581a770c5ff155e440a2ffc5ff21fd25fe03d81f68bff17fc03d91050bee1adc5a8845f21ce17f439891430c96434c30c805f21f610d4706962b12fe21d41c093a68bff0ab487f9521086210d44c990fa83cf0bcc0f344438bfe1864221864e83cf12f489d90f9022e3efc93c8e6b0226414c88285f701ee4bbc77081e72392434c02f9784a5df03dc88280072f0939ae2188439086a440c73590faa4f3045c7df913b21f24bbc2188439086a440c87d85fd24f14bbe882811320a6430c89d891921f144ee89d811320a6045c7df803101ee441425d847f091643f488081f3013e04945ee87e525ee58842b185671a3144ee0899053220a0afc89d90c2a4f312f48ab5261804e0bea85fc33506520cdc85f520197e602fc62946798cf21daa8f5d24524ba24648b747478c1e1d1a8f2c2e523d547365c1917b96be05345bc50db831e072c0a945858bee0ae42c296568e7317ec01e92b1105621f477f88270fa61fa441192f10e72436c015513f8be65562893c4611ec5439639891cca1bb047c0a750db84564cfc1479289005659ac2b887a7281a55d49b550cf8d8e56aa85ec7750eee089282cc5072c5d3f7e7ef82bd055e43727efd0cf056e42f25f7c39104fd1be637c97ca94630d3c0b4493397ca2fbc5f6893317e11c1e3838eba8b973f7c8829059039e449a145d6030516172c51882cb147528c614585cb2c060d3c1308a3a8b97172c51892008b97436c51091e524960d3cb32428b8b96436c1454a31869e28c286dd6032222492c1a78331240228c65188bbc8517) (ReplayFast.packedGroup 6 0x12cc11c451d9cb212cc2cc8593094e153461042398b32165c2c9851d1afe12a46b941ed8afe06c411c81ec8a3b06d42898e59006614745528f4503961082552c5990b2a2a94254857b1ae92a9628e85930a2606d472c8033183215360e48f148a3b617c28985990b2614742a68d77128f127c249454d836a16642ca854c8a3b06d42cc85950a3a153611c81ed036212a46ba451d8a263cd40da8ea1006616642ca85931b0235dc5528557036207b410a851d0bfa18147a68f491d0661747b3451d928e1a642ec851d094a41e4299854d07c5144e0da848b03e6144a2d8d8532622575a289c0330916144c21081cb03923ca2210c5990b26108425984a71841144e289848b08fe16647368e751cc2614c4498883034a397421f84211afa030c2b88e410bf23952289c513080e3742289c48b080e37fc0e5842108a637ea242c2bb0676372a210c5990b26305c2548c18836b00cc24285950b2e164c56b8d471abe36d424f84a31a063a0c124805306a618142d88d811afe108c21081b5025e144c70b81668b630d4c02985b1205936d62cc85950b2635d42bd8d769a07340c156848515ae127c79c8f4d00761e242cc820503fa1e042fc985725ba35f444d87eb105a575c40a825a9abf00cc2428ad71a8e124c2cc8d5b893e3292681c48515ae16642c996d71d06357c68584a91a05351e019848515ae351c6ad82ad2dae3a0c6afc2bb1e29356e56b844b1bd6394c78d8db49a8f2b5c41192f730a63ce424f85990b2612cc65c4ad7887e444a242c5990b2a164c2428f352dca444c7b2847f091612cc253845508ae3d446c98abb1ec237bcc2994651d8a226c6118d5f1ab620b47718e2905fe3a1c1a98d46958b16542c981cf0ece15da242cad7090a2b14445882d1b9a3d32562c5990b2e06942098deb00b6011c5624dcd95ae4e0c7b38e82890b2b5c6e68f4d1e9217c49c18e8300760afc24296c91d51373656b8f492bb6222c4168deb1e9a38a46dad3831d052b5eb72911308fe115422b84dd110a2254c298f6c89bb576c0d28e02806700cc70584dd1c463d1c88949598ec21b9a224c6190892578a33fc6c1024e54b226ece3109ba3ddc6e644dd9c6200cc26e91cf1c7238f476c92c910ea384c44092f714de615c71385031c5513760198e0b0ec2137433f93831c1d19fe2ca8593008659ec7dd887b00c638d226ece3d0066382c26e867f0bfa1b8471c8e1f1c5a13ac71a88a98b1a058a26ec5950b2e1aec36386c91c5a386427581271c6a137424088a912b238aa33fc3f50066382c56b8e3908be1cc4953867e95af1d8471e85f70b3216542c98e1f1c5a13ac71a84810b5e16043ba8e2b15ae364c96d84a70d3236041f186311b69387e3b08e3d0bee00cc70585950b26567cad585811c4e38d421995db110e220446588750aee23b40df98791b9900ce718803321ca38e2464d1cf0e6201c429945298b2a164c27880410bee2322019c5291c6a00cc7138e1f1c4613c47e04e1f8b32101c6e6847f2d2238f47158d9b910a256644a9856806738c42948e35088e00cc27684f11c5a388c363850727965282019c9591b9a00cc71884471b36388c23f80c31c56383c71e98571c3e4afa6cdc4391af9256671884470a5238d42cb8593080e388c27889e110ea2294c278e2d0a0e5aec2548d9a8a5314a42458e228a533efc27780411c5a38c436385af1d4a38e422f85fd239e1cc43ba87770a521dc4002850912b13a962d785f3090238f4715985725ee21d41fe8ed9086210cc6e68e271d4a3f1628385dd07c614a27e0c433015b2f2c0564fbf8916388c0208fbb890238ac76d8e3c9e8f114c7184e1f857a387a0d2c5990b2e0692797d8571e7111ee034806708f53b8622380b29db7615c99589029afb16642c98d7d095235c2735c2c11e29395e2cc85972d19395615f92dc9aa3027c2cc8595309a3542059c507093e10a455d80b30b6a002a729c43f08923d22714c2bf1e3537b65e58a929ac33d2421b8dea9aa316542c9985099e316542c98df330ce37fa5e6d85326563d4a5e5d34b2bb52ec621995da970300f45494ac588c64cc2549c5f707f929be2cc859700c210d42094a6d8b324af4b4744858c1a16642cb80652562121420c430986b20cac18445178ca2595400298810bfa53dcbe1851694c73cbc1748adc907f0214406949703210c0e181873f2a5d0e8e34480df0cda19c42c98d990bbe505401888d326f2218c9ca8a57107e570402f953d0fca02841d14a498bfa1cc432649fba00a54847e7467f8cfe49b24fac2c71e8e07aa4f2c3bd1931263e7408f8e832f021411788d711b2201c960819712c7081c406494f878a1132468c4b505f5223e246846690e72f2cc498c2690d3199c1f1485987763b6a41cc6752889205e35b87330ca5062ea68862703151e1e324908917b91dce00c81628c431dd4373424b931e092a2dfc7b30ea21dc22dbc45708a607da2d6c1dd1cfe078c0054567a4fa58ac8ce41d7995a32cc65785ad162e08cc0eb8c970ace4e3c46c85b7120218846a887871d4d075e2df8cad0b5a2c5c1198cb3179a075c05c87732e0a329a3b9ccb1195e32b446a88f9102e2d843b984da902f235447c88d326f21d0c58b8233195e164c3b993ad1d4e0ef43518c752a7a1bd437b8ca9190e4b1c13582e91212317a3b9c55d0ac2)) (q (ReplayFast.packedGroup 6 0x1f3c43d84859dfe3e72056cdff08fa39b40e78239016e3c2c2428f990872245c056954b1eba140c75c448588423a5c30280b707ea117c398926c884311f473680b70bf612142108e051e1512160e78033016e00f4b24442188422d447cc442188fa39b401984851e51073e05b81cf09e23e342778f8108423d7428e83f71f31147605b81cf09e23e342778f8108423d74363810b0b6608e4019803d0bfa117c39886e9064e153426f888b110220b443a934315263a5c21a82491bfe370c08b8f630ca9137e5378e571bfe3b0475c41cf88fa02dc7368e6909d639942108e5d07ee39c40e788c7095b22045378e571ba23b0472244219dc208e21fbc0b70be600cc01e843317960ff20e7c47d016e39b473483f50b2a164c8e787610aee073cc4b4239847214721b0c4ef309d08e6085857b0472042c2cc85950952162460f4239821616bc23e8e6912a200ca085c10b0b2a164c66a410b8b2633142bf8581090211f405b80330216398473a88f514da39a472091cf1ce208e421c8e5d1a763742085c361021602dc01981c909de3c821b0c10b0afe16042408527006602dc01e85990b2e164c6178c210842309c61c84df095630d433a87bb0b6213bc7b4410b8afe160424085270b32165c2c984c5102a042c6178c210842309c61c84df095630d43b9898b107d042e2bf85810902157401980b7007a1e343c487810b26042cc368da9095636941b081c90eda248c4808f1d1db62f342f986a686c311f401980b7007a398476d8e74821715fc2a4854b0d8e1604240852708fa02dc01985930216398473a985314da226c7208841306a0d24c4a81d11c9a0b0479f8c01058a3922085c5990b26051c5e180b7029a00cc0e488cd07ee20542bf85490d8e1604240855d0f1a1e242c984ad095600145528361017e2d6c0858b5886c3157444b8360954b1814371869907c63c9244bc54908fa02dc1fa803320d2225c411898b25ee614c7bc8f7504723d44250850707c614ba1b0c033016e00f43c4859903fa08343c08e8b1d263a7c1b0898b25ba3a6c3b68439262d233640a857f0902164c47a8147177120562bf85810902149c23e80b700661e242cc820503fa1e042c98431094e12dc2108d8b1b2e2d3440a80bf2fba233447a895183923c9247ac47d016e00cc7308e750bee6192466c5930b32362c55d85251786573c0a386051c81073e23e81cf006515fe01980b70a4e11f41fa85990b26124c23b8c2130da625c0e7c1c9039e39b2293c5270956129c0df80b707ea16542cb85930afe12042c1858d30be36b46d98db71b3e1eec2778773239e20fc7d098850866141c7b2483f806602dc01e86750b623dd47b4823930c51dce01980b7007a3e543b98f6c8f7711f401980b7007a398473a87738cea16c22bfc527016e0fd42ca8593092611dc66a44df88fa02dc1fa8e75310a137c7ca9059239e3d942abc4331f41153623e80b71cea13c47ce45278b2a164c2cc8d93250a11f623e80b707ea124c29385570ee6164c2a698890afe2fc23b9c583092515fe2ab85810aba149c09e8789040a07f43c085930afe075440989250eda33822bfc5270b26327429385570b2616041e18ce08aaf155c2ca85930a4e16642538d928aaf16542c9852717aa16646c9813d03fa082c1068d81095a20fc5aa45278b32165425984a90976149c2d7857b0b122f046ba8b4b139a0214aa08dfa8a4f11f428ec0b707ea124a23ec57f095215fc23e835111c911f60b184810afe58143b987bb0a3a02dc1fa85990b2e0064ac386e73152148c29392a7239e2efc521847d1ae6351425d85572a822d24c638749010a2fe41958ddc8ee71eec3b986e71b3a561c0b145cb8f664b7a2bfc57f0b32164c65c457f88ee04f42ca81fd041608342c984a7095a36045aa883f17a914762408c2306964adc2ca85970b261474a9989ab002615fc254849f2ad636b22bfc5990b2a165c2c9847d1b26363ca7f852326391476240851c8a9b0d2c0b1451d8696058c24e959e847300cc05b803d086637b20dac5dd12a102de01981b5047202dc23f851d080e10c4889854d1cc239d453680c31c811536218848b0a9a33c42e5857f01863a5c6a88e8a8b973e746a88f788aff16542c98a6d1c523dc441581cb119a15d22a6c6030862030c97080150a9a3dc474b8a6d1f391536276854d0b961b1c9e688970a0e15fc21b987d14da37ca44bcf6d14da3e522e5cf6914da3e222bfcf6514da3d422a6cdd51d263a3c21b86c7279a141c743451d88623dd47d08a6d01863a6a05bc23908fe06d42188239222600cc05b848b1cea3de479885cb007216c415d80c31d3d02de11c81b50066180c2189113091602dc061851c816f1adc4fc8e611ee23c747578039039a2b1416088c7119e22043f58e572b823d447668619016e192a28ec5990b2a164cb478a6d112e390474b88cb039615dc3b091cf1d2508e60da8033047214747a48f450d6e17f421889f91d523c547a68ac5118e233c440882d1cae3cd430c8f672fe23a0a28ec2391e8a00cc7a685f11e2a073c3b382c1158a233c465882d11ea59ac7638f671d060b14b6b92128a2713b4c2742399e9a00cc2408f3914da3a0c11c93831cb108e62cc968f11361fac04f8e6b0ff63c520dac239094e153401981b50a2608e428e85990b2a164c9428d928a9b) (q (ReplayFast.packedGroup 6 0x3a6c1b087cf10f64772046c447254e0b0c39a80b703fa055c1498e6d09d602320abc0b70872055a0fec447021f141c29740b78742000c2ca859303fa02dc0878dfb1bde375422382c3254e37fc6e884f12cf621ec4658575039a379a087c4130066000c7ac810f2cbd02de0018033016e378411c8efc816f07f41d08003016e37ec6f78dd5058637fc208882b10fa59ec8ee84f11bee433c6e844119d960cd46f340b783fa0e842088e93016e226c4168ecb08330cd479240b78066120c05b4411800600cc20984111cba585423d89cc882310441d0800303fa104c74380330b8220ac43e841909e2123c7ae441983fa27842084413847200ca208c00300663e447b08e03088e4c820fec0030066042c0fe95a904723cd20fec003006637bc0fe8dea87ef1d9c29443a187f200ca149c4ef286a245a11cc10f23a90836462833b1e2907f6301843f1cf502b62468f3481234dfc9959856811b16542cb891710ea4b3445284d70cfe046472684d106ae0d9c11c407580ea007402681dd03c60242031c5f3006e0ffc43b87c910f6232c43f882d10ea229401980b90f1a16540fe820d0f02165c2c98a4f1e360c9c03184d709aa002408c85c32c464aacadb8635037e241c2ba82bd1e51018e79082bd1f11000e046800300c60a4c2049033015a13720d2c351318902b60d280630066120c05641ed825e649a001c1ed006601140d2808d00c6000c7be8f911cd22ec4235888b1d2620b4a6283271d9d07b60d2808d00c600cc7c88fc1039f13c40e741a580c6042e1498f40811b018c1498f410066120c031808d110a225405bcf9530ae3db2056cf6d110a22542cc859508de16ec236408d8c52018c5378e570159018e0d2810b239e1d8401985950b26123c04683f71f3a3b0405b8ebf1cea395c2788063110d0236019848f011a069421a810b239e1d841fd84310bee07b41d08e57110a2254c2b8df31ee202dc2948e608743376475c80b70a5239120f6c7310bfa3b0430d8df30c961a8496d41a582161cc404684310bfa0a4c0f688931106395c9fd8ea88217023408582930349042e1fd829302163ce46cd83a0821700cc046841107f610c42198f7530ae224c4418e57021510462088433086a380a208c2931ac1100600c853287ef0a4c7a6808d086a381a0d2c5571e9902360018293011a3cf40abc03307f63da47c4815707f23a3a0abd85726563832046c293011a055c6f581a5110a22540f6c03309063cbc7a64157811a0a4c01984831e9a3ce4c2b88931106395caed8ea91d823d22046c157006607b42f98bb126ce02320f6c03303da2214440889510ea38341fb84011d3639c40278353298910061fb8e0d0d8e1cc4a7b841130ae1002208ce7506a63a7a200ce0d07f63a2c9c18e6087f7120c01943f78b321654c6085bb0bee11b401984831ef107b601985990b2e104c02d86330b32165c208860909ba117c27d4157806616642cb85ef0bfa181404684dd0826118402d9338811b00cc440846f10ea38342418e8a800700cc2468003011a07b472c408d811a000c7a0984f114e220c0ab80031e8210c484e846109b9055e72b8ea9074217f40ab43a19cae3aa401985991e925a446a18dea811b000c0f6808d09da3d14161c48f006507b60018f4100660b0c33f88a71106395c75483a103da37aa1d0c5990b2e01840d295b3083210c47a4860909f50b0e09e8edf025a0592149c48d006508e6b458e4482cb00cc046804d02ca0d2c2468ede811b00cc2468e58800700cc00184eb011a073e2478f8c811b000c27584ef011a19fc4538883039d02360468a6f110221d476c80330472123c7cc8eed0bfa1cc4aaa42399ce239b4105c45f0e62572a046c2390066082c019810f08c23d8c04642398066123c6ff420b891e39b2102c9ab1de102de019873108ca045c9384003800621d444088a514de395c5d8984f0409000e2ca8597016e135c26a80030b7a1002046c033008a4a9c0468160816f229c4418a6f1cae02dc5d88205815a073e5d88e570066073c102873108ca3b0408b92711c8908160198e711d7a07b60879636839f395c5378dd9039e380c21984dc816f229c4418e5714de3f0405680b71c0637640e7c5fd08be055e39893fa816f01044538883016d042e45e8ebc816f118472b8033117a240c75f40ad806637ec75a8f9108c622f2019c239090211f40568e69021602b40e7847d0066166425480b703da081460e40b78216055c05682390066284405b820583963e3205bc1cf016e00cc77f887b119616542c9857509323b4a0abcf95015b073c01980b7007a16542c980ad02ae08140e58575118e232c452887b0a263bfc1fd843104723d940598f88840b08e423e80b71cba111cc5984211c8a39d46e892c9132639c20abc033016e11f41fb81571ce239d477f84ad10e9055e01980b7007a1e343c485990b2a08140fe820b041a165c2c981cb0aea231c46788cb25e2220440087eb10f629bc72b8eff2cf63d4c1fd85bb0b7210640038009296603040ab8151020a1fc43f687ef100e4de443188432a920b5c196833707420a4c16140ad839e11f405b80331cda02b42108f5d1f823e6426f888110ea1212210c461021616cc11c849f00da3a349a38d9d156e1e5c6c487510dc502b623e8e6d039e02dc01984211d2e02b41488f81309e) (ReplayFast.packedGroup 6 0x4c044464465871a0c6a231c01d0f4501d6237873508de0e4c24684ab096a478c232806308de1c9c3dc8463091e120c25c8475003a006c25e837f000a60d4c5495950dd6109cc0e94651312542c24280d500ea0aa423e4485891a12ac25a91e308ca018caca82f51b5511f64268ec9152911d6b4e842b00c60e4caca446f896a12ac8f1848d097a4754043446d8d660342232c73328c2021a175c2eb010d118e3cb86c70d265e2222dcfb91f4e0af47d64091a64a02445259540889300d4be3443d8a3e128c2bc442d965233dc6748233087a5c5a212c7310c223a64c579246884702acaa643b18ea60ec416e80d088435e844af4419a51e159a209c345157e3f0a208c891141110066d78da687f729ac7bf43f7b15607da1f9d02931ee40921d0c50d0e210d868af9237247642340ec9230864717f43b8864e844b08949b8430386061b841b086c9064606ac61182372df90d86bd78361256e535c18186e10ba21b241ed83690b364b2c2c68b8486c31d4ca6b83030dc2174406c97af072a211451d83692596078218fd2c330550c0e06c86c90dd20d14bd742c38942109a155c0d90dd109ee002878e84970b3c2f5880484470b74bb340d98f6203642c694c681b35ebc39a87330e4e1ec49b680050daa1b6c36e80190556098c12580b900c609ec40280d104462ab43ba827d109a08dc17680cb01a624fc01681ef042e03645868c5118a6312c627855f1b0509ee399824b00c60aac930424b8dba1b6c15582630e6a1ec49b680050daa29ac125827b0f1e498213dc2370dba1b6c39987270f624db400280d10eea1d3c0f98d2b2c0a290c02a8bef031650ac249424b8e6a1ccc39380050daa1b6c36e87b10032201406882230eea1d3c0f992b52566308cb028a432b3e146c212827b05ce08dc12596c91a56015449a90331726341c6828cff1a16499c68442ab85d2035436e82c32706290c1668f8305550b0e06a93c48527021c8514287a98e2ab2001c003060508e600192d881cb000c072411b8006046a101c0030405026e001809a841f000c545420d80065a7a102c00325f507f6001977a823b000c08e41ed800621720e7c00307e503fe00180fe82cb000ca9e4159800653720abc003103904e6001820e8217000c3ea40b78006206a059c00311cd02b600188e0812301a4aa0408d88021b9a031c7b9097a001436a86dd0db61e3c03187350e4e1cbc3ba875105ea0234026818d1486567cb0281e31d7612d4255866f205a10a416f818a811b1b6c36a80630e4e0bd436e8735000a1e3c3dc85a1155a4e74962831f1d922134620406385ea018c25e80050db61dbc36a878f011a350c8ea8286811b1b6c0028063091a1d4c3b787990dba021c312808d2f6a239425a98da811b1234bd78087097a20f494b40638db61b543dc80050f1e034424794d080a3409c82084f11f8d00ce2fe8a888007000c22480508007014400180331eb2123422f87311e6a3d940318e8727063c6472e83f70119018e00180511eb21cc422f8063011b145c7ae4063800600cc028848d1e6a010c7ac8f650e6217f40318f550d8e0fecc4086e91ea21d8419395e7057a3c62031c0031eb20144019848d1e6a1cc42fe91dd10ea22941b0867f1cba55547714051800600cc02880ad0742000c0288e871ec202dc0198439011a024472e804d091e0d447ae94c500c613ac7aa40918742000c0288e871ec202dc1618f5d09e2293c19d8f18811b000c0288efd1ec202dc21c83a11d0e58ac1d0800300a23a1c19a8f1880a3023405b83a10066014405980911f223c1c7498f7d02b239a4026810b1f1a07a422d94f5064e3ba476588ad0cfd042e7be8f0702b239a421c84eb00c502460598051011a1664161810b01223e647c284eb02723dd424f8cb4827300cc05b8f0f02b239c402686150409024608582c3088e02cc028808d016e166421c8d5b02723dc40488f9c827310e401b85990b2a165c09c84eb122e293c43a887f10ee4bdc45287e30f92135c26a800d001217242e1808908ea4ee41c38f0082733da40488f8882170b0c22380b300a202dc1d080330b3216542cb8e9b1d1e3a5c21c829309d639040268d71153a35e46bd8423093e3942059c051016e0e842cb80b31d26042c74d40b380a2023405b859701663c1c787810b888e141c21c8ca88167014405b80b320b23e4421c84192c5502ce02880b7025e04e40858ecb2c5620a421c885f1f2239c47788a510166063c7598ebc82170ce41958e4c80a302342cb810b00a20b0c77c8f4502ae3cf4283905914a21394754953f1dbe0d646454157821601447a480b707423a0c2fa808d1df2055c72c8165025a3b7c195867f115a23120b2c10b00a2023477c83a11d06059419a8f1482cb042c0288f49016e0e8474188c51046229433f816482af0ce40c7812109da56ba046c0b707420234085873500a23d24741844705864a9c7a28e5901663cf428988af105a0832059c2c3088e1b1c28390590166138400e813728a2373c216405180660144087c4412941023605b83a1006602347c88e93021e3df41498e6906a2055c275845b1f19055e7be82931cd210e4031410f8066043c734804d03d9043e01981cf122e293c43a832706664b34774935b0da60d5cb458eb4811b1cd422382c3254e02347cc8e7102ae043c7c241578742)))) (q (q (ReplayFast.packedGroup 6 0x488c8af8043211a0a3c978932e848312f40638159896a477a07dc0fb22be026c8068a01247248ec8d581590862115c225922302ee48b20acc09b201a045c12040fb818e026c8068115095d031e04d900d022e03ec06382ad01364034120843102b211144e84241813602548064159818e0ab41b0979513a103ee04d8a012019031e04d900d140248ec04d900d022a34ec9b3908d01f6488cbca80c681f7026c203900c818f17dc01e8a93018e21e4156858a818f0b148e5409b81f6026c91c81593046026c91c80fb26d201ec12b80c7013648e407d936913a1056604d923901f64da4218923b12fe0ab416391cb0cba0564911921722be00d407d807b0d9a23cc193832f06761d9c8fa84252eb248da0acc09b247201ec17540fb813648e403d82eb092203ec03d80c713a103ee03d8c31247601ec0fb908d0062026c91c807b058a031c17591cb242e144c911409b9e0a48ec4bf82ad086e16543528593087e48b40ac908d0062026c8af82c52396485c9d093830692109498991f4813700c403082411e365a04a5c8dc7104603e407d88812b661bd40b9809b122a55920acc4370b2610fc916806107ce25fc156923b1e0a02e416582c722be472c01a8f1b2d02371c32e8823045e220405096912b6603840b981588b2b16542c9d223086e10c44bf82ad0b2627422cac43712fe0ab491d843f245a0f9c030879d22be1234162908d2396485c9d08031048a02749c18349084a47d479f811f2a1d10de03d80c7086e164c06192228b2725fc156923b0be200dc76c887905960b1484691cb0b171f9c90b44378c5201ec4bf82ad086e48ea2bfc2c512ed124603d8c30886f10dc4e844438de21cfc3d280ad26b110de91c81f7055a4034782915f006a3c6c4118881086e10fc91683e700c25a046e396912b6603841178173088602e41638159249a472a221c1f7055a457c91c900d086e10fc9168dc71e36208c44095b302e652e437a9681045e5a44070879d00c200d41208f05211a026c48a92ce86c3122c23f848d06c110de08a8e7b091611fc1b042eb83ee0ab480686b7088648b40308455091a11fc2c58491211a122c91891ab006248dc91d865b0afd031e2ca82eb0b2642348069239086e48b423f9231013e00c421881f7055a2b5c2458425246e072c06387e910563c6c061915e8b2b40341758593211a00c421881f7055a122c23f9237246248ec32d86b70b16110c24891ab237615fe121809f07d2444c21281cb018e1f9497b87c308e6591408c8535211d0bae21881f7201a488c21a857f05d648b22c9c431201a04542c99223087215fc91c806324d9164e21881151cf515fe08a8435087248b48ab923885ef441c17b8d568af328040fb45778a46270a2bac0431d45159e020803f2ad1155e45596208a9b2ff40b1844c8a971e9c1024527821a26ca09bc1372e59147601f82bd067658b2159c2b31299025e4c3809714a9137657281b10c4511c606f8105287a4d4a212c4dd084a122c8744425a1ee1374212848f20a110962128fbd140210947de851d2182439c160803d09ba43d4878848121da027c32d92bf08e2125408b87c50d42538a212c51d2182439c1608425155e43d2212c4dd084a120487644258a3a430435b90e7058200142fb809f0cb61094bee8f930792024a212c4dd08621094878451d807a149c7de8a0121ea15dc28e8a468a4f439c1608005007a0fd426e807b0a4e152c87a86010d6e193c30c90eb086a147421281f68a970b0401e85770a3a311a26ec4dd20a2152c874803d21ee17dc87382c10acd152e2a694b521ee155c87a85f109ba41442a58fbd0062159e26e905121e61534873908903e61d9c5ee9215058a435a2abce770a9b15d487585570c32153427d90f08aaf1374828856721d2155c86090f50af22abc7de4579822e153404a45758a9a137482885570ace15d487490c1086a54822b3c4dd20a2430487990f703b211fc8764557a1820afc87b454da1ee10c486084dd20a2153448c90e88a9b114c87844dd89ba153424690e909ba10c487b85570ace43022abc4dd21e6123487490f7131a10c415682cb058e430487390d700861a5a26ed0f1119243d41fc90c10226123487490f70aae3ef421c84dd2a41155e87a8045305222f487584330aad15de21c84331f7a34ec8754575a8763ef22b3c5f71f7a23b443f882d21ce0af4b1d4557a1ee434487a81772181153623090f08a9743dc24590f308fe43b422b81d901864302293c43121d223bc28e90e7131a10c487488ef21ee2a4c43a92cd10f217dc28e81f71f7a41443f390d72392434404385270a530b3c9304527ac86117c87a451d855a0b2c16290f721ce414486b85138bee499226fc2372a55137615e90e689af00f401b80431f4d13560b99702895b1dd43bb80d0881705cc11780850815069e0d38138890b1e9c242890f0cf21c64491878b27b512163d388ff124255ca23ec4e52c3e4d6a155cbf317d22bf47218bf082cf3f1c9ea903a80d3014c3028353318e0aac0b3406780ce01a473e4475a3ce5c5a237d89d0d8e5bfa03aca792399018e03a839300c501d617a8d33091a11ba031c075091a12e425a86b71a661cd48198063072205e2237c087096a22f435b86b3097201d424781f729d60f8c50a83f900c612f441e852b05de09fc7c7875d1346) (q (ReplayFast.packedGroup 6 0x13406a81dd0222078c05380a301e200140848a7f0a66087c49b88d0843f0424c64851e821303c491e804d01aa077408881e30016115c05380a301e21494084821f05de451210fc0050b5a078c026902f0cdd042616f94cc81e303540f481dd03c60134290970101e2531481696050212115cc8a864b0a1a087c00c87c1090629845d9843c8c97632469040f181aa032c00281dd03c601342f68e7f01460444078884e8c8f55949fa85a88c8b1b24361463f86061b9a31ec7b726d918d65468bf9066a1d22319d1eb212d18766b193352455185622991228c230b04ae1415980c612e44518dc1069e12f40ac4601896a36aa1b0c3612f7d124605c849087631edc1d840af815e47920dcc243037101e610c80788b9704349be40238026008a2e1c34f0b850b0e30e82c28893010c2244515869e3702091c21b0245142e365851489770d440b196670e6a006429698c9072a06043db936d2b3e46a21f3c3e72559080e2b2820288f709243da43a7856e1f9a1a6c1bb159d0be659c891080f306b403c41c585f22b020cac21f0a15048e10883a6819b0334892910f09d6447a066d27309e24a7200bc123019a315400b8cdf00e2339c25c84bb09522e346718b25197a08bc61586750fed048e00b84b319bd033600b8cdf05ea338c17982e9164a31b42598cb101be2e340668ce7002e337c35087a7032a0d32066c01700e2337a00bc12318aa005c2d180cd1572339c5fa81c519c612f459283ed8c8e5514100899111a907160668ce7002e2fd409180d718a9048e00b85a3019a2ae46738bf50246328417a8ce3038a0bcc59241c58e860f0ca0a847b11a9048e1748c6d055a005c2d180cd1572289c51182f3164a16fc17a8ce2819b0fb45928123038a31543a980cd19c6289c51182e918da1fcca0a855d10890fb60e282f318a9071600b8bf50c220712176c0bf28b208d6a1e9584838b0334671801717ea08b40138b25017e505446a88d9101e4b040818b8d0402508466441238b460334908801717ea08b465081a1199215b40918c55077e2e340a394068247005c5fa822d199215b465080cd19c60bcc592941511b2240496088d326f2237c2d181a124222e341748c6d01be4a6c52b95970bbe20340fe85f10e8d033e1bf81f6819b0bd425e8b25002e2fd462a80bf045a168c2558cbd2b0a4b0446c85cb1a6a169a00bc01719c60fb45684017838a339cbd78017019e03349e24017838a339c2c694d12f5e1edc3d786a1046e048c62a82fb26da336400b81ad035e08d49e2821d050e1854158428785ba0aa43a780d0846b4db466c812305f6163462a81dd050e0b6496a86152601005e51281f103de034c065823505be24dc00b8394846b04f41bf8a25014617b45c689c719a507160e28c6d05da2c94119812318aa19d435085a30c6620e4a218687197a129c3008cb0838b048c62a86751ed6247c6508905035e236c0e28b25046a2e342ae8231271d071634481c5326602e42ae94be824706fc5138a23055a188c67387a905ea338c17982e9164a31b411983d901be1a242f38cd90ac256246cc85df2da664cc46987f3006217c41d19379118232849ca8a570352462404e87e700be042c09187ca8c6715ac6644623846e1edc4b646158abe33221f6c2f5096a0fb20c9c8d711aa201c407819303fe074a2cec56d2e2216742d346118ada33221f6cb8d097a30ac04a8cb106fe2c941178c551c1212e466f8197116e169c673855d05de211409883ed1bf1172e2c085ca8c03484466f958311b24b042f780f70b2620341bf80df18da0ba491941958bde021431888e50c021fc4403837f0bde0214c028f6f032a324c0a5838d1f611806117935f095232f22f7cb8b171a18c45bf45eb97162c8c0428cae8b93611c63a45738ae64cf223dc8f92759116e18195568263116c09882bf0576408a011c02301562952143c7b729a24f740f98209050e0b9a0e8c339066a0742211c045084611ec22b45c3809207da2e0c48f0ef116fe3f994148b7b18fc32245bb8d6200ca2dcc6dd115116c6380863d206d135e26b8f131fa600c48314117822e3c5a01cd2a91b22101c7a79063007243122d0c0130036290c4a0450182e6131cb9f85008b331c1449645978e626202221c44310410d063d48341004e164c5864341868216562ca8b0d097a49822cac2ed16190d063d480852b064b441a088d311b202e45ee8863258220341008207156a04f419683371476563462244c989923e3a2c9c1972b0501660698058813715bc04d458b8bb6174c9b88c288a271e94486876c89f74b541ee83db06da0dbc1b384fb24c212d425c8d6d109913ee16c89d7153d124609e855d0396484a22bc00527de02ac0ee81e3150200b454f82db042d111650791f880cf11840238067266110fe39687772b9d10de22691f306720cb48a6442da0ba0ede1b09099233d0d8615e906a85d710b46414069825e1b1c03442578e6213ec51996e30b7e194a0abc157108e0b52120c2e929950456394852c81f714cc03540c78efa058c212409b83fe061c35f408f8fe660aa035c09b201a03ec03595632476090491181150136403406380fb095e457c021806b022e0bec16782d92396023c12b9339090610c41db923084af045404d900d018e03ec257811704820bec16c808f23960b3c91d89532472) (ReplayFast.packedGroup 6 0x2c8c117814b1dee0476a75801681fb03f408e839111c9047604d895902e503f60b98cc7013632045c5814b004e2c8c1178cdd1cce15ac3d488d71166243cbd284c501fa0f245f994bd002e632cafe976523fe1bbc668816b23524c7207ecb8b02e6026c6408cc70ad62ba42a694bd002d026e0b98b8b198e026c62980fd023a3374bb68311193d0476c4580fd8136314c0b98b8b198e009c59180fd002e04741bf88e5305e33745f98e6707964dd410e411d81fa005c04d8c5302e62e2c663982f32362fcc3e38cdc81fb32440b9802716462e2c1178cc70f4a24ec2d6819719b9026e0b98b8b198e026c5f9811d01fa32440cc80170dee24ec0a4838519ba335c0c887410a25066604d982f17e503f618880fd193d06460b98cc70aca178c66b411d81362fcc0b9802716462e2c117982f002e047464f83d5032203f46488171070a1bdcafe891505d21afc09c40fd832205cc3a183d51716331c04d8bf3305e005c3d28027164608bc258838d31161e4c1748cdd18d6399c2b58ea701be235c46988d90472243c431810b25821e2c0b595fd06f2061c0c482fd116203f42c283a48323026c5f981a90bce335a0a4c173004e2c8c5c5822f198e3bdc1c29609027a628c66e411d9716331c04d8bf3305e005c0b987a5055a0c9c0138b23045e287c50d839705d20c441e68c6b192221ac1ec80df1dee05c41c286f72c1204742d6813d029257f466e807d314624543e581a719ad026e0b9802716462e2c1178cc701360f0c64f815f05d20c4466e8c6b1922399c06f88d911be07f496081c30b55026e0b98cc70ae22e2c0a381bf055a0c9c0138b23045e287c50d8005089a2734974815f19ba399cbb7971928fe235c46a8caf193e201c4078311060a0664b50809b1922066c0cf819d017a335c0c897632a125aa4c44807d1ef6005c4c08a812762255c43f805522e63b648b3421d8ae202fc0cc4197896617aa0b9cb8b198e33940cb8bf3028e009c591822f02be33742b682870422185436e8017242216a410e88d711aa201c407854319225bc464f83d50342508490082e918d6037c983817319a21c3c70092c7266a08e4a6686811d0240fa30acce5050e084c108819717e6331c0af8cdd0ada2e2c0a38c810a9a0f141dd8c53193e1d4ca8486150c3e4c2c648461f87222b7c2a9861f1c491856672819702c62e2c6638bf3028e005cc65821d08490a1e672819717e6331c0af8cdd0ada1edc5c5814707c20dfc10e801707225c74648421d86fe33940cb8bf3198e057c66e856d1716051c0138b23045e287c50d87ad0b5247fca6a819302e205b404085eb017e32447bd838d10fe23dc0b1867b1d0a185476c9110832f2e2c00c8027164625941178cc719ba08dc3db936d19ae157c2d38197195e2364960858d0c46534462982fb094e32ecac280b9278a07c49df821d035a0a1c15845ab804e2c8c1748a5d18d50fb62b783ec82bf331c0388b8b19ca057c00b86c32ec6622c648415f80e206fc0af8ce518a60f2cc8d86ca82bf06fc0af991b19022e2c03885ab19c9057e0138b2305d231ac06f83d911ca0dfc00b86cd1902622c6488b8b02e2331cbb1897d19ca057c66b46cd864e01c436146cb8a9a2e2a361cddf19011afe06f8c6a8d631a1c3d7889e8cdf17f48a490a30cdd1abe33389ec8d4f29ac3ff884c8d2f4f8c0fb46939332317233fd8c110fe1fac0e487fb001a40e233cca7922f519be3988dcf149110a621384290bb661622dcc23128524dd442c45ad870a3d0a2d5c3c90a99150e1c286388a1b1c0cba544cf8dfe1cea24ed3a126ae2864043442f870e005a0e9c2370362127407881ee81ef03dc2c080f717ba314462b954511ae22cc0e98c410b563114625834d098a3c0a10fc9092a220b520e9cc4b18a2009c07b8b7517ba315caa288d5101e08b42ae8147281a3114188875d03765404c448f2718860c5c1c9817106be01ecb2e81f70a4a1204b9040f78b2a15746288bdd189e163c2868c53282a236496088d31182235c45988b90b5a31446258c53282a23544078bdd034608b410f81d311a6230444e88d7117203dc5ba853f0b72192c07c84a7189219bca3684cf085e150a337cbdd017602f462989cf189223ac1f38a5e8c970d7c10385de8b732d84b2e8533012a194c82145ad9896087c07b8b750a7e31342d68c472cba2034103835e8b5b312c2ae84310a4a1b74a7e85b920be13da29fc7910f0a1352286cbdd18a208b4628855d0b4e236496080f705de12ac25a965d153510be10f822d0ef614fcb8a9428843f051c5ba411381be0bbc61f41098eea163a078c11301aa042402684b501e207a423581e303ba149c0df970100020bbc54f410983d203c40f181dd0a4e042410f80d5091a26dc24180cb000a06fc0269701085e129c23385ad00160e54a6286af1c6e42d2217c46b0a4e01342618001153e4c0c0058456843f03c40f181dd0a4e04240f4958f00c610bc10f843d911e130a217c0cb01e200140ee81e3009a16b400596f9205a5314251817b085e0364aca41098e66042210fc0d509064c0c93041098d6e04241c6914682130d441ca4001909a59748228fd920823ff47f68001203903c639a8e1d000a013407880cb0bd903c6078804d0212531410f982f0a65087e06a81dd009a04240f180a3025e121c25a92608213))) (q (ReplayFast.packedGroup 6 0x1444247864d00f26292288c3510e664f147ab41e18bfa373cb3081e10c99142e3bb86e68a133f7c22644cf8d5e028a17bc2f7084910d6343843488fb159c8624451a9a2132a21ac7ab0d5910a624c8fe48747439403541018e8e2422022c42908a20e4c23e809b0f7a2e0c20583a3163610d463182e9020201ec022852503ed040604d8b1b3056236496087bd1706102c1d18451072611f421a8c6305d2312c08080bf17d510d60a780df30564a6c46c8629258228e421a447d96360e8c04d84cf18c62fac23e80df07b21ebc5c18a0313fe3304c15930903421fcc64c44cf85d2312c1d18beb08fb114458d809b1e761b746654451881633141d18beb0746058c58d809b08a211f463184cf055a31e45c18145089a0eec64c8a0313fe5a242ae85be899f0bec23ec3a305d2058c6258075129e31e2228c3a31706058c665815318f10e8e58d809b08520e8c04d8b83045e60bca758c4b18f203646658675078e518c949855d03a6330a1d1d82f05d2318c63c83a30c46332a1d1c9ff14061a2415687af037e179c6618561326616fc4f283a288533314205c071199610a4c17840b0966011458d82e918c608f45c1822f01be0414631809b0fda4de49ca82890b120354ca08d2b00a60d02205c4a9196a026c5c18429163612cc2bb84a9081619d411787a701c255dc48287f5086b0114082440b9a0a34542058d128853646c5f58b830852051463c442982c601c46d0844c882f058c0a943cdb25e4fa21dac6f7070a2b8a1d2c2332b5a29c455a438b932e2f1a1bcc2312f790d0616682fa853b20f4bce42999816301c2af8c088527141c214428781e2063212bc60f227d093e57e8b210ade2c9a124cceb1a162e4c5958d1101be08c4a028d0084430e348df420b872603f20f0c6b50b75054e1e48568829f2b645708c36808b329c58d8085170500a63de84ce8013200402090dd008a00a4004814f001a20b43f58221148e18141569367052500a67bb80099002054c02090dd008a053c08c800909de0a1c3f181e10052481c7fd966d0416482a014c7e3105a010440090dd050e054c277814f0012046402281e10d8e58bc014822120b2142414e866f0b2e095c26580050b790886765915280535b8c2a485472c5e1b1c02083f5049218141278ffd1a520884014966d241d0a4ea59908680531b1c30d802905260ed4399933485271b1cae783a50a2e0a643878e5a84433ff4302824907ea59b49078221310253dc1a7829284430884125869904f644242188088849f1814b7185492c5e1b1c82c843f0a12034413d866f06f2093c2928e9d16cd093e30285812b9d0786020920d1ffe482482c9203086a0222022c0411002053c08c800902a613bc143882d0fc604f402281e1049e0d041c586c90c0a0d2497986e903e60f321d2c5fd14824fda1c5cecb1fb6464404490591cc50d0636484ef027a165c11c83411d96431a127c1e10d92093c1a48239157a5ebc5b2424f83c21b240208801029e0464127962f2dc614242a4838b0cde165c2fe8a4087171f8c416880102a613bc020814f0012046402281e1049e0d0682c829d87ea3b2c5fc8340849f078402280411002053c08c800902a613bc41687e310c21f5c12784d1053a3b2c95d8fd722ba460c52691930cde0bbc9e3429d87ea0a7476583a50681093e1fa8357049e0a747658fd7226a5a2c8c9429d8cde17f475b8086849f0d5c1b38ecb1fae4574044838b086210e43898517232507860208801029e00340a984ef105a1fac0f0824f1d96463a127cd2925e60ab4a5990ae83c30104400814f023200340a9882d0fd6093cb7186c903c218141a482390dd225d45b2424f827a4bcc24783f51d961cda022c0411002053c08c8009001a054c143882d0fd604f41fa938908fa3ddc02287370a72496410ec2bd254501169c4804503c329ac29c94b320cd011602296412c5e078402285472dc614d49c4824f0a26463489b91970c1e08742a6806d136a00b210ec4f90a224614b6e91990aae105a0f0c10d008a093c2fe84511d8a15344dd870b0a160874055829d03c25532289c6c90a720ab4289454d821a01147b94513821a3a749be447da71220040a984ef105a04f423e8f77231d11f623e8f7707ea117223ec539057a3ddc92a43cd8dba2d921d2cfd70872464a1a0c04101123f747eb85f32c5e416427c83411fa90de61bc8d3720010de621a843924090d063068417110221d4c6042a3869211f2143c4f102a508e6302834917a1087610d82151459083624184a4834f069c07e8074834f026c07e82f5089a066654789f12155057e6288c411896315c5228c44829331445ba8c4118ae0d0462340fd8136018c04d82f5029252f4568837f033208dc3dc82ef0b4203f4a7e815f132a375a0afcb751882312c0a5815e81fb03f4c16813d06fe0a8c6eb815f8aba057a0cccad106fe0bbca5e82f5046e12f403181f103e6415c0cd813d305a375c61f8c51161a310c5ba83d901be08cc0cbc171041905ce11b84df01e24efa0afcc5118865c745ba41498972026a07ec6d12efa1bb48cd409b82e62e2c66380fd192205c404d8c8107025bac66e815f17e616240a481731716331c07e8c9102e2026c64083812dd633743b08191acce26da0a4c1731716331c07e8c9102e2026c64083812dd633740af8bf3004e) (q (ReplayFast.packedGroup 6 0x50c13082592136498c0ea9249006a1134796807f23b2016c21884610236408203fc035089a0754924804107ca0b148e484af236a4084121805f001d016e13082592136498c01a844d03aa492402083e51e5a0914007805b30b6408403f811a84e317dc43f889b11ee2e04218858484c3096484d926303aa492401a844d22e60d8419c8ed724be16bc240857d24a50966247925f04b2123c92f926303aa492401a844d008213c448188790fa621d497b848324a617dc01382610592476477795d924ae14d4bd096e323f2261c1cc82ad2c7d096601a844d03aa492427881d5249200d422689fd22e50756931848d0916497c92d8453213611fc92980c303b245ca0d2c929098505f61fa917315960244c86817d2f1d00d605a837f24c64e0c036848d249245cc01a8e2124b6123c5658091321a05f68678a8c824728848ec41118902494a05acf7724b502468b99521016a58aa045d6d70899011e023810d0122022c99e4107a70645cc02185fb055a0fd42ae8acb25626434411812f0d8e069492d92cd2b56486c768924f2d920d2c22291b4816b01bc710406da13604f48b99263085a044409191d9016a11fc9249221123205f40368f771f1501b6002848100da041cc86417d951a5e3c24090cf3219048e09e873908fe4922088cf67104e1f4c41587e910464bdc2fc803b24a6076404f865b024a575cb4793410cfa588411581a30d0e0754aba92d6806b45cc1638405204200d4013848d27de0e8c924926303c6077402d8073001646d4546952122e617e490d806f04b2044441191f9259a212c1ac827106120b3c1cb95b4822345cc15685f906c21014810803504b2208c9668027055a02ac0268a8127de078c0ee800b00e6493c8da945f059e4a32037c361015645cc156832708ae0134143921b065647e45408123256e05f408893ef0a820c0ca0c806f0b32581a22bd173089a3c44156833924360c9c22b85d08c373e0ca7f45d187b6104a22bc6c9283217447c186e88747013422b428185b20a041d14619891a4924247925f0c2f13c456542c98592098602781bf01aa0984134834f23f20e6490d4615af4247e2208c411120517a611985a711b24b049af810501be17a22fec359071117ae1a882868a170ba45ba447b8a1653fc23d45e38e86296a0abc3d902ad16f681a9781087263c22ddc005264a3c8a2d6c52d00d510de99a8530866310dc85f842506760cc48a545ab879263722d0c16d02de1f422cbc48f28c91616013968f2f664d022bec2bf19f515e61ee83db0389076e35b81da8aef36f47534569ac4a11322b3d1a90a350dee0b1842506f621ca2abc53100d515365c088ed1f55152e628867519c110a6809900508523eaa2a4c35322fd1446288809a8a73462cb83913888df1c0c23744cf8c62005a17dc0270a72111c29585330a1e15242a582fb098608dc6b684a10946127c54184cf0e51152e29c84470a661a8407ed82f01f9152629c844729d614ca2a3c30306961b9a29cc4bb11c9145e07888e4874b02141d2451380aa26aa25bc16125d641f4296442395a20bbc5ca4405821a108a1d1c0ab07450fde1ee83db1ff20b6c1c68abe87470b1c3218d1d07ba034214cc1cd05310c8e0df9250863b15acb8a8e6682f757340bd831c852711041494283890219aa02cc2dd1ff100ce344841480030a0c0198059006617f435b8ef505d200149fb8001279e239411382130e1200cc35b86530002439431484a700d6026c288906c85e707cc3c34283800243942bc40338d6e00044728033171200cc18683a307ee0a0c191872b00020f8410888e529d60bcc002809b081a2fc436e8d5319c20114a8487a7193a2f4c0d083c31dc90c8e019830d0e5600041f0821311ca0e8c14190e50bfa18a43278323169e1cf404d840d191e31a466786dd07ae1a2437e854b19c100ce395800107c2085411383a307ee53ac17990e50bfa18a425b8033287629dc327861901361ebcbde8c610d1212945ef8b0f18be120c0428d87074900ce320872b00020f8410a8227074600143918629013610143f08032880b18a433084050a233184bde44b787460fdc1798629013611565bb929b15d9101634a8fa886f75ddc0a3814b18150a0e1d1872300025d1c1bd86412ea61b244c084050e460004395828314790fde00090e507ed0a0e391872b00024394a3a828303ee0f841089508880b1cac39180012e8e0dec1d186412ea61b244c086610862439470085fd064e0d2436e83132c5e5a1ca7583e132360bec10882ad134e34e4c9784551e650dee39180010bfa27e41bd82130e560f821d1ca010002439417481f6861b0e8c000c73300020d3c51882f5228d000600084b7102d087642696df14d5000635b8000812f2134ada8a6a80031ccc2fe864d0002373a011d259043a4652000c3dd17ae15f41c687330bfa193430c86171dea5cec31d93f706a20d14193800107b6205c87290a31d021d4cb7f84e100460bec55882ad059a1ccc31d85fd0c9a185c87286192dfe138440b84550862120c18640238862129c17486a71efe2ab404b8023080a29d418641e1845e53c203cc2c701d9016600281e0800315f439980590a2e01e425e805928761ccc3288351068a0d3c0df90e5046e0bd426f8889000101e6399865300b30d441a787330bfa12d422a8a0100b2) (ReplayFast.packedGroup 6 0x1f7a0dccd33091a014435b8063072a1ecc25582ef096a06e42e793dd1d2212e43a981512fea10ac2318d2c8373014403187b327ba2dca028c4b50dc239ec17784bd00e25a2422895dd2bf6014417a91de80a3577425e8095069e0d4442682f52cba014462541ab85de12d43d984bd000a12e406c80cb01a6035418180012b8e4f7422894d126da12acbd782370f2e12342f589c103de63fc10481ab03720e34aee86e12dc60874383965d02ce1dfa0dcc9c1046e0e541be81511a5a13ec7448c4082a312e40a8837f15a20bd40dc81d5804e2c5c5f38cad07da311a0dcc2f502a20dfc0138cb30372468c38286b70d220bbc92098da83730dfcaee91de82a30bd40ea81b9004e2b440a881f50a664c743df82ef0d6611944d68d272f4107d656880950f7e12c429881f50b9208ec1e383b91966116c64b423b8f7e12c41ab86a124ba0bbc35b925b0be208ec27d8a1914d508ee92d8e1b236507d60f3901c82a3054468541e7a08a0b0415e8fb302b23f620eac1b907222b420dcc2f502aa009c0ea8b2b03722f720eac39100c620943df81d4837305541c880630f7e009c0dc965d104a075617786b30f06368c1d489b8837305541c88027012a1c140318fab05de1acc35b80bf049212acc6d8e81099105566568be705ea05520cbd0b32b7505560aa817d804e2c5a0aac151017e08b40aa8bbb2e2e236496094a705de2e8a0aac0172b76236496094a705de317a0a8c02716562e4c687965d0f5a230a0a0c53314d504fe11d82d4824b458cb1592268247058c2b4411b803203642994119857a0aec854411187ae065a086c58109cd041e06b907e818319b422140b5821a0a72048c09f07cd01be8b7806f091a4182037d6e522ea11fc8b5865b013e0fa4245917108a6101c7e88031017211340f98a73012201bc8b687e50ff20484b2284ed0182054444d808500fa26c40074091a2ea45ac830809f016a5a3cb108091092a14d400684593042005427384e3004e1adc0f398ae816b041c830916b013e00c44498895110602d408f914d09ca13e428391692b664394006410780be018489783f122d102d68b583e90f96090c12385c7225e45341f884e522d213e4ad895b3086213fc00640918cb6027c1f485f100625a3cb1084950a6a0a4cbd09169229a01843068247023e1f441f3881f09f23b52037c65b013e0fa401892f72c8a5a3cb10916d092a14d414997a122d2453403082471a8101b6a328e951b4654a201ac4812031007e277901b05224072006c0b52042007c05c9263001a0d848b9803524be0754924963d012220b4bc785af090209c4929400d801a486c723806d236a090c006921b069e00d492f9263003e0754924803d07ca408402f806f2f1e16bc2409253013e041c13887eb001e575c0df8163089a05040a18c78820f003490d80a5869e01fe15694fc80df01b48da902100be090c006921b069e498c00f81d5249200f41f28b8110ea02943e1811900de0ab46f4982d29f6113416e811f23f20dac1fb406f803e40840ea9249001a486c9318b8100da46d405283e5048621d401e805f0f860d3c2fb8f2d00fe3e4c0378141027e47641628b90814b007c01a925f013e044203fc00d2436007c226807f013a62dc8ec407f889a014c0ea9249003e003490d9263170221d403691b500be090c1a7803d0bee0f947c983230f8501b6006921b069e00d492f806d270a173c71795911c2e058a036c06d2042007c8e491d9001a486c6f4834f006a497c0ea924924c63cb42268bbd002201bc218978f151a1cd4746847a80df02742fb811b1f2501b60068e47243500d601a844d00da0034b01921a80db00d4226801f017201b201ad263003e075492484f1006a48848b94035801a486c931801f03aa492427880b90aba36e424c8122803f426c241801f091a492200fc00d2436009c00f851522e6016c22680350c31016e07893ee806b003490d9263003e1454037848f24be476c8b9401fa4c6123c00f844d08d63884235925f001a486c9318351050e041c0be401fa4be4764006921b24c6494c796804109e2240c43a887925ee1f4ca5b95d90a7a14ec00f82ad25aa388200fd2f1014a17dc32d96b11e9647a446e86870eca039c96b8205120a23ec450937910c6522c16b958d0d7a06e2006d25b03aa492493185f7006a113402082592136098400f925f1b7213c41cc890323f221fc400805b24ee436c006902125060124156826880b7007c92f81d5249200d422684f104b236e40f98b6b04c200d42268605064e498c12c81d5003e124c924909b24be13c46dc849923b219a42fb839923f20dfc013818f204211840248dc5224e16ecbc8401f84c2096484d9263006a11340ea92490082009c00285af0902494c04f865b00b6240c43a887f10f24bdc40087d32c4214d403f812502a205540df81c7064e163c30281090eee1d840fa801f1e961a04bde8a0c824b498c12c909b0902494c0ea9249006a1134020805b120621d497b968f092a009c0c7902108c22704a71407f8242047c30a925680b7096484d848124a6027c01a844d04c20754924804107ca0dfc27792570c0a016c1568de9239212bc8da82a32042090c8fc818f00be0cb408f87cd10be17f202dc261006a11340ea92490c0a096484d848124a6027c2d79263008209c43f595d7024a))))) (q (q (q (ReplayFast.packedGroup 6 0x7e0078021003e3f4201ad01d001e00847e89603006a407c0038fad001e408c77f887b119621d4452871300423f441a7837f004e11340f98fa5160a181437382910dd21d8480d86bb21de3d6c26c4035800e3eb400790231dfe21e43e9871300423f441a7848120321b9c7048761055a3d2a007d01d0086019400785af011600d4046408b8b5e00847e88001001a17cc1fa80071f5a03fc22684ef2036181421f80950902408cc609019013e022a07fc02127063f42007c0211fa2407c00784f109d61134034901a801f00847e89383000e3eb4000800d0be63d4c43f87eb001e010c0108fd1007a3e94ae081f4806b00d40038fad013e022c811408d800200342f980071ea63eb2032c0211fa206dc0df8043000200342f983f5000e3eb409e81f300ca13bc80d808d090204a480c4065af5e06fc80180211fa2000400685f304723fdc08f832d24ed003e80e8065089a010c0108fd101fe003c09ac32729f903fe0108fd10c0a001c7d68491203e16bc01e8001001a17cc1fa84ef2046406c21f8095318221fc3f58481203203ae04f95d7037e022a04ac431151a4164283801d0369022e32d887510f24bdc3e984731e9614d427e400f80ca11340108fd1008633cc1a48ff7023e40740038fad0922407c2d78d19004e2cb411985a7147e400c01e8001001a17cc1fa83e51bca2e5c0c3808b203602341ff903910fe02ec07f80dd001d023621895d51519022e0038fad0922407c2d78d19004e2cb411985a711aa23e40108fd119e60d247fb8001001a17cc6f286c1011610c4aee95d30902347c27c9019097e03ac26c87412dd1022e08f803d07fe40e443a80bb01fe0374914406580425b5c7e84043800e3eb40218fe70572408a021c2ad200600847e880071f5a0fd48e48fe3010e408c80e8043088e023424f84a30942019497b88751dfe0254249808b1f8a406a045c0211fa213bc04540958b6a16cc2d781c50492407a046c447004e06942618481183615fc57b85b505b654cc2a78a8680cb001c7d68495093e082a021c001001a00847e880071f5a00f42f983f5202e2a341fe8875259a01945738ff706ae09a41a480152f210086003825102620fd40038fad000200340a0882b105a21f4a908acb151a5e3c010901f090216bc8118271203100860038fad03f613c4046400787f23f4400382ad091e123480f90150042185c226402187f23f4400382c71fce123c80f848d202a120c80c8001008613ac80e901b2b3e04bc82c8535004226a2021c3f91fa2408c00382c71fce123480a8043055a02544988411064e2562046c2590899001e0d38027011a261c2469015000200341fc8fd10bea010c00383fd10ea4b341218327026a025422681d10666400c7fb8261097205520d3c08d04860c9c0c6408d84860c9c04681a7050e07da0d3c3f91fa2090c1938095089a0ccc31f8ff6800f1234000978f011a408c24190190cb60fe47e8848d202a010c247901f04aa0004bc7802104860c9c00680270eb6261c22681d120b20ccc27892912006406c7fb965310ea069c29b9791259a4bdc7f1962106ae001c13b42558002123480a848f203e090c19383f91fa2003401386a104aa1d6c4c3844d03a20ccc94890031fee21d4966826084ab0004246978f011b090c1938135012a0232121c00107f23f44247848d203e40548ed82432ce2113401082552f1d0966867901a826b12d421883f91fa2009c24690151c1a21d49668243064e09640e8844d20060ccc7fb8261026a261c1ed8b0084c3000400692f92f223f8c1ab860f0a5209ca12cc3f90862123480a8243064e3f44706887f105a010c000800d0bea0254013804d050e400c958832b1bf23fdc2a393ec848758ac7e8423b8e6a407204ad01d0e6a02547e882cb012a26347e84095848608ec80180010042123c246901f202a5e3c04a8acb04ab433c124c4eb2035090e1289003004e0ab46fc94eb091e547404a901e84771234a90901484175a3c80c420989164052032c35900ca09da0fac2c51fcd06de9c1844c8043405c2468020834f04c41408de2828317d478d91d71f59031e21891132f1d0256226833923b6123480a40198d4200641058163034d006e00c82f505de006c9cc849d148e34a404386dd0692187200dc2ef05ea0064bd780511a6607dc00d86dd0e4a1a440b184cb054a375c3be8eab0899006e17a80191a6607dc17788e500a21ecc002801b10ca5774915844708a6021c6088dd7012a39bc21194e90eea0bca04ac70f131d006e17a80191a6607dc17788e52f5e01443d994ff0a5a031c3248dd7051a0a9c152961f00361d4c112401985ea0bbc02880191c12375c04a968908a20a9204ac2ef003238241ed80952b4201442c384b5028102560288e091bae02543d9861b28320a9412a81b6812b1a3c11182e5082606da00cc4b5097a597404a81f50412382417780510476006404683031c2a0baa11dcbdd02c61df47d295cb1f8d082625a81f500a212f406c87270daa1b6ca1d8bdd02c609ecb2e84ad1f4907d625a84bd071a0dfcb2e8c4716ea0bbc25e8b0d187e310c11780df29b23dba063cfa3018d06e600b8c510f5a08fa028c48f00a106ae2e581f680a312f425a8095037201440d582ef096a12f4748875300c607d425c808705ea20f44c381f704fe262421b41f5896a) (ReplayFast.packedGroup 6 0x1b6c0d9827b0496022c04684af0daa1b6c13d836b01b2053c27f814b049615743b08bf117d2026c4ee82ab0d621ebc92188b0811b01941dd83c50366022c04780d9029e13fc0a586d50db609ec125836b0d021574389809301ce169c46b88b3011a13da073c08b0366019404783c50776024c27f814b0daa1b6c13d836b01fe04a464780e705c6050464e4129870218e207fc0df07b203640a781b30d02200c404937925820b544848103051209ac0e1814101ce042c0b88d58812703640a786d50db6092c63484ff02961b5436d827b04960dac340879f0eea15743d887610b4e235c40388b311c613dc62d80e7181a0b8c32b81411a5e1ebc40c864b074a024a073c391137a154a046c0df0b4e236496088d326f2242451a880d017a095c288408b8daa1b6c0d9836b0492023c06c814f00ca1b7436a86db036609ec12586810aba023413483d50776055413080ff029a169c07387af0736237c756930903fa1024045812907225ed2046c08f01b2053c36a86db036609ec125855d011a05020a6c14f04c20e2c07f408d85120534104838b01190536144814d178e0a720a6c84911b655c40ec41418daa1b743a593c10722259a047c0650daa1b6c0d9827b04960dac340855d09fe1b7406c8761011e0fc40a081b504860cac1dd80e70b0e069c20285a70f5e206446988b126f222745e3835d0935023e2c386d50db606cc13d824b06d61a042ae80d90e26023c5b78b7116c62da411987af1332366494d80df03e9023e03286d50db606cc13d824b06d60eec0a68bc3130626145d28bb5011e2f120a6c22b00ca0eec27f814d0daa1b6c0d9827b0dba03640b1824b0d0215743b080e103f62e9c5ec80010b4e235c46988d911664de444e92c109ee2f1ca1c849b020a0d7413a912883f71b5436d81b304962ddc2ae81b30d021c4c5c480e1045607ea032c6d50db606cc13d824b06d61a042ae86dd01b21c4c0328b65054e2ebc5d08ba90456037c2c38bad03f71ebcb6689991b3207d640c8ead0be24e32032c0650dba03645f040658dba1b5436d81b304f6092c1b586810f3e157427f814704520cd40fa81fb04b20f6407385870592169c3d788d711a63ab445c88b31182102427a84c50b020194bb5853f02d6147c17243358b0e1b5436d81b304f60cd404d433783124c1a19ac1b30db61b5436e84ff04961a042ae871318fe08a40a385a70f5e589c32588d311620e94040937918b2095c48443298cc62ac20d9c7750e5e0f8c035858103650c8605f87af098506ce36e80d902c61ec43ba80d10e061c041f187830daa1b6c2638337066a0ca487090c9064206cc8aa44c7b01a1b7406c816309fe01d463d911b098e31f228cc6dd01b2058a28ac7f3285113fe00d8044893b1eb43234433893a49820bbc43302ed13f61e185e2863b052c18e44fb858e190a12ec25d0b8506561098194806f00dc45f408fa062023a001c6fb000513b60408f7a832708a40c944e7845a16721d0c3a101a113963d888108933178424c42038f4a080a271c085116d11b635c846c87d321a41f444c98992113218fc31f146913668be927b2d5649a2265c4551711071629781c52ad5132683a90551a1a2f72261c92f040228a20eac1d5196511f61d28baa80df01bc8b3406d92ee01b217bc70306f907463899115221a3f24a79912480f31d3c71286090dba1d4c38980791b82016c02282f727fe033423e81d10df23faa25fc7b10ef112f603a844c876b235c48783b488fb4ffcaf780cc816f0f6406f80b685671a848248fdb05663fba19cc47d0672458419b917086730cec19c921888fb443486581d10849062e9ee818a88932b2456d405b8aea112423e4027804e016a0d2c027034912be013894288ab009c22a440b804e1722014c027081500160028028808b009c022414f804e053a1a0c0270681093e013824e887b009c21e43d1800a0f42256c0270d2d12860138c2c893300142c542ab804e0aaa0c5c005031512460028e7e88f7009cbbf4473800a4a82231c02723bd11660138a6488af009c72f4451800a3caa222c0271f3d110e0138a84887f009c4c340ef804e03ba21bc02712d1108e013951c883f009c41e4411800a1462202c02715b10ffe013986887ef009c61943f1804e29f21f4c005135d0f9e013965c875300143aa43a3800a24fa1ccc005083d0df6002872086d7001434c4361804e5c321acc0050edd0cce00285ec81eb009c07a432d804e130a195c02715f50c8e01389488613009c4a24303804e2cca179c02716850bae0138b3485cb009c59d42c9804e2cfa153c02715e100b6002802c8547009c58e429d804e2c3a149c02716210a460138b1284ef009c57e4273804e2d1a134c027162909860138afe84b3009c5974255804e2d12124c0271631090e0138af28477009c58d420b804e2d4a104c02716b107ee0138b3683eb009c5a041d9804e2c820dbc02715d906d60138aee834f009c57c4187804e2c9a0aac027161505060138aea8253009c58140ff804e2c2204ac02716b902360138b308117009c5834065804e2cf2021c027163d00d63ff86631559008695787fc803f53347c7400fa046001e0079015000e37c480e4007801e405423f9019000e3eb400f901f03b23f4200fc209001f003c11d801f006a005a00fc00f00423f4400f96030899)) (q (ReplayFast.packedGroup 6 0xe41c9801880731adc17a82ef287600e49cc8141010d00e6a7582ef01fa12aca1d8161003612e402886a108ae075401c8bf901d22a9c56a83e714f604a201cd43b003612e402891132942122c01c80110026268c9b89699056256541f38327056503f635080fd097250ec00d81d5010e122c0b085b103ee01444d186b32226167c01c86c5129659cc333832714ce05620b0c9c105a653ac00d87b90972014404382ef22263cdc01c848b05ea1acc0fb879707c65284b39801313460c9c68e82b102b30f9c1594155adb234e20a6c05114d636541a794fa8283358c219812f869226e2094c595189211c461f40ff86ea4cf2074cd1700a334cc35b8050812f1124173406da2d2450415b918a80c733bc98e405185ea12d403183e702b20bbc24784b9091a04a425a80ff00a2213410e809700da17640b98d3903aa18042de40638972018c0948051001e0bd40f380e921264112094c4b500c612e429940e381c62fe2089c01718ae1e9411f40e980a202e46288595022603a451440ff80c6239421d40e78232418a04fc4830b2d01ce397960680d3489c8b1923f1232424201dc34b071e41ea015d43b08c201aa005d0130016401401580e71f9d00ae005900504a2442c0158fab0076003c03484250a26122c23f8ff5201e4024197962c80d3002c8028069001e002c802851d08fe4022034c48b201d00ae005848d2009002e809812927060fd4005812908d63f3c00782bd159604a42358fcf001e0af4026802b201e0fd4275807300d6402c18690cf025e1d2406a92ed2fb900ae034848f005501a609483f500d2123c005cfcf01fe002a015c06b07ea0c3424090091f5600f409485f707ca16bc01584310e92003c16082710fd6575c0df809f0ec24b7424a926b010e0cb204fc30d2022402c32d809f0b1e0d3429a8c232c423fd497b8899048e1b04478881f0c5a4d02015c14d001d002e1fa802b1f563f3c0438129061a3d9c48c90110136208c21884cf0e924bdc0a0806b065a06946ce85b51422004400e81610362002a0a6c3f51f560b044fd938302530fd40a6812902aa0fd40bb4155a39200aa094c14d084a40142fb8087061a40440aa8fab005604a4162800f29fa18441608327305e346c33f417787f205367e7814d057a003a0a6cfcf084a40140a68fab025248820a6cfcf200a1094247900f09e205dc4984073a00a0c340aa814d09e213ac212806b201601343ad86c7032a078ca6280a700e505de19d800e82ab401480881a707f23f3c51b8155055a0b1cb63800f1fca209c32e87d323a605320aacfe120220fe47e781f702aa1d6c17d8177200d069e04390110172011411d8017300a11d42598cc482ab1094278814d891e403a0a0c495093e5a3c804412980563eac802803d0bee13bc278806b2016403c18686c702520ff443a888125ee050427c8507200e4d547f080ff23923f3a0a0c4e12c1614d488e9008825310c43a485af029900ae7d590050bee3f94186802b028213bc278806b2016403c2d781290a9a10c43a4814d8a0e155c2ee82c307c504a601e85f70251050601590051f563f9415c865d061a404404e85f71dfe36c49d184292a2a21d443c86a50392071c0e592f10fa60a3cb3580df0e864c62015cfe51f56401401e85f700563bfc094c879074e003a015d0051f563f9415c85f702521f94478802b2cd615c40a0900f00d6210424085af04e24022094c4251f563f9404e82b925e204a20a0c4251fca3eac15c809d025347a41cb8c231fea3cfc00740ff9f56000415f9005007a17dc07f83fd2fba21fc19387eb10de003c937833b1fea10940968989072e04a4aeb83cf20121d9c240900e82530c9cb7740ffa57a10c43a498b323c65a5c80440e78186114c0354077871a4cd418992c703021c3c11b815d1c5e028c0d681b100ee40fc1be4073826e01cc24840a18f4a1bd426a8203137e60cc45a86a30e2d024e34480df07b208ccb6184d3206246c494d831f11a6237c03e808126f24e54484865d013a023c050808d1341023e0fe810b2d16168441a408d81be06840ce821e8113197404e8031011213343ec87dd25e220841d3830723d1022e84196c30f161c7a03cc23514bd01962b7941511aa23e43d4942c809f000403280790116019436e80792d124b14acc89b70a32013c27f80d90e4e4f747408ec90cf231f463f8be10ac64482045d3af108901e628c804f0116019436d86dd01b21c9439a808d1d023e1c27288e50426085403c841d094a023cc6d89a508fe3e3c9ad833101262a3438682990b79024e0278519011a1cd43928e8111ca1b6c7c38079083a023cc6d8f8f0dba01942728213134a4d6c1988215094a11fc04580d92c4a34fc602978b03a1023e25380798e4a023403286db1f0e182439a83e31d021464027801b011613fc389808f086214946e9845300b601e49ff80cd1aba375c7f5408f8e6a239400d832c811b1e6c03284be809f1b6c36e804f04cd015e29185250659013e0328057002a1ec43bc8013009e1d4c36e93dd0f461b6c2498fe9093e062c4dc8a6281173ddc03293dd080e036436e80010116058c3978e470f620e443a98a1d2876019427f84310732374c554845d319e429c73c82bd1e665f74852408b8dba019436a86db29a244f2032c0650dba03640b184bc80cb161c032808f0daa) (q (ReplayFast.packedGroup 6 0x242430793eb023a001c6a7856d133208b49c788d92582297405e89010f5e565c4699379272a197404e82450d12235c45981bf011a051c7f84143823a31fc2b6822d01364e3c46a880f037e0bcc18183f128190476149839718fe15b401b811701361a24116938f11b2240496088d326f2235c45987af000e4e5406f8a5d13322424acb899d048a4a2404e865d0062183c2f8883b25e24fac3e488f10c6e19f4566811d011a050c4bd821e811b15b41ce84f307d6023208ec22d03923e6a08bcc5905d2045a01bc29318fe026c2b68167023a00dc317982682cf18ac3429626823b31fc116809b0ada4e3c08b89df13b6235447c800709fa31cc17487f318b100de63f822d013615b49c789df13b61c4c46c89012582234c460889d000e609c0c5811d02ce19f4478888125ee25c411686b114be4d7cac2911d2b6600dc3c8416782ce026a08ecc7f01361ebc34186ab0cb61ac44b84117800e310201bc6590e821d149a2400781360a4c5bc8007010a00dc0bf8c76806f045c0278c7f006e40c408e982b11b24b04ac2852d02e900de0038117009e320c08e8673055a31fc27c982b2062234c46c889d258224045bc808502fe31dc52f9585321e10d4b8382bf057256cc440803700de181c8e891c9235d05fe2538c74800f0a4c08b804f1906047463f903108ea0b040ba8f77000d05d615680b9058229ac6ca80050c0e05a48e48007248a00349bd91b2823b04740b3c4a7179d047663f8117009e04740c582eb1906609c63f411d809e320c31886a911fe241448788db0e3a5b0c1bf8227279d045e642811d0ec2045c149411d894e19d45e741178cea31fc11981170aba15da08bc1170cea047463f87af055a059c0f9813d02ea05fca3182b5057647bc8ce94bf312105fe63f847d1a7905d663f90b91a7a4b445d54167822e056424a8c7f0172123424181550ac231f20aac6750f5e08cc41c9443252a28a471f927d0d06036cbea8ed8822f056408e81b10b0611dca39811701a65314091c2371601045e2c181b1022e07ca08ecbe118fe3cec64241178aaa2554249410d91ca00a60388393032201c42bd8589079a0e4c014810d095205d4381981d00e21bac363817e821b01c42bd8589079a148cae9402980e215ec2c483cd28760e4c0b180290b5e122c08b810d02460004819410da8760e4c00085d50219045e0b3846f301904362058be7079232ca07fd29f2b664a1a002c005287502be28486f909e24c02024c6890d15010605c81c3059a0a240ab4005800a391c01540059c8e4e24002804917f603fa002ca472b3a0014723807b08c2012430282cb00022fec69d89b5022e0ba49c482c532860104bd7871306a607ccae7933d0ffa1e4cb188d8503622394826855d094e175c2f4801a80832394826871300821b6405793cf09021dd42ae821119fa04740868410823b026c472821d2c5e156c00d864b13322dda020d04d0e2641fc04d8cfd28fe15bc3498268800b4e24024959b000a1b7400b40059c8e04742308e470c0a291c00082c50082005c002848124fd01062308e470c0a291c00082c50082005c002847924fd010623080491c8e181452382cb2706566c0008bfb1a7626d45db8155022e0b14ca18431037a15cc1ef80410dc6129c332404185ee0114c0690a7019a46f493a804104ad0556472855d03e602bc69c855d15721b5c00293af05ee11e40aa421d91ca2e0c2d68017191225ac836420b870e4b3a104c2370c7a1204422874f0906129cc08404b849642f416c804a8407026c6c68da93226082a0fdccb30cea026a0bad595084d02de37b971711ae215c119838301160d8c0ba862b184901763d798bb11b2240496088d310c64de446f81a30ac608cc1ec868901be02dc52b939514ba2664acb96cd00ba183c04e80bd0be2023c04441f58f5e164a0f3c6b10d0e11a4c8880ac83c7013c67041d7894e32e2019c68700650746267809a83970ab407e4057992e2f9c1dd8c748033006402b4029803200a2022c0190089071e00c83408137006404d41b5803210f20d9c0190bdd06b600c82aa834f00640eb41a5803235220cac0192421062e00c8fb082ef0064433416180321a7a0acc0190659025600c809482a300646b5414d803230ea0a0c0191b7504a600c8d6e81fb006493040e9a0f60a12057c7b70315021e30185131db9014600c85311d92102c7d8904280970d643358eea8073129c9734019896a006200dc017088a0a8a00cc01b003212e4a1d82f52619006e01c80190972006c17a811305de0bd400c84b90a66053201cc38d0d720bd407482ef00a2021c6eb804b0072006425c8a6b13b214c41ed870f015e456a074c4b900360522025c04b0956478c07480190d661ae4971404b8d661ae43cb84ab23c600e40a886b7010e006402580fd2876534c74492a7206503f6198911301f9012e35986b90f2e12ac8f1803902a21adc043801906ce0dcc1b8846d0c42012ca69863480970144afb964d00964c7c7e640fd9ce618d2074c03902a21adc04382f5287603a462040878d6e4e84a1d803902a2021c07e8011095610ac2e782f504c503f696980390956006425c80fd2256478c29982c5152d03f601c8151274250ec043c01909725fd201cc01b05ea00e400c8395097201441468649029100e600c839528764e6456e80868033) (ReplayFast.packedGroup 6 0x29e01480091bae0ab41a780132732124cb598a3b14d2163a051c2ad00520024a7e8dd680db039c84a4029855a0b6407e400987f20024140884d00120ab4014832707f2000424682811a8600bc04b806d014601c4aee40a3996607ecbe283c1192d01b62598001091a00241568029071a4aec07e82df07b60f741708797018a350c0098ddb064e0fe4140802f1bf217ac28486f922fe02e424780af11da21d443f8881105a01b40df802d2072048408f80a309d24544462920a814713e42bc809b040619d407f406d87f20024140848d0df20ab40008d43005e00a4193838d257637e48bf88ed10fe20b443a88810726107c14286090a5a13e4ad88ecb00d900a60048d43091a000400980a32576376c1ca80290e6a119c0ac40a3855a00241ed80fd05be0b841c8827906da0dbc05380a30196034c1d140cb855a025c21f81bd1d021b9a062c345230d00261568097089e0ab402383f900721b246a18001091a45fc04b86f90dca14246fc802f031e23b443f8861018a0c9c00481bf087e0c941ab8388818b025c4c49599087e52f4062403986aa0cc4003402f9bf21be421c8e21001a47c4157964a8027120c15680cb1c120ab4065800100261ef408380070f6e00140fb80e92b8e0d2400880b480270ab40658123090200140fb850314a603a49cc8469005e041c00380051a4a07cc15681f7104a571c1a480133286033442280391fd1033604d82ad03aa129c066800f0fb6113433a8d68819b026c561844317922ffc1768bf6805f032c02782390e26032c00282ad03ee140c9cc8a531a4a048c412848101fa0b84ca189b92b8e004400a802f0caa011414280cd0c1204b40f9913f23ee13240c783f2825b44fc5ce4123a706032a089c31520f5041e156813481d3032c15680e9020e098a074c0cb055a03a49698107869e2392074c481055a1f0411e85cf00220a1408680fd05be0b844db84b30a060712065c2ad14a6120c6eb40b59b9e03a2054c42f000d011e0238287031a0136a7580c4808f1d6c07894eb02b603f40ee851701e208dc0268487008e028c0fb852d01960cca04bc023012e1d6c026823701e253ac010851703d214b407e812d25ea2aac24380ab0666166a04fc2e701f9025e4c6818b0152025c2598023088e117c04f848f039210fc246846100b610c469c96e30672001c04d841912720c442a580b50a5a1c4c022813309b102d604d852519fa041c08940a98046072404b84b3094e111c04f848f08c2123405c873506fe34e4b3383270622026c0898457032a10642a5867528522fdc5c78203028e064a04bc0fd012e123c26f40978152027c01180970002072424680b50046025c00081c9091a123c25481d51a723554091818707961652091c1c903aa008c04b848d000234e46aa809b0172048c62883e71c7d048e04d80b907962f243d792d1171d02d604d849501722f745fb827717ce19d424784830952359c5e48d3902a902a605a84090046025c20f81c9091a02e455193c90912026c09180a917ee09dc5f487a70cea125a054c09b0152076c0c386750796359a0edc09b0456103c65f81f9196d048e04d8bdd0b2a3124115840e816b008c04b81c9091a02e405a809b02462f742ca8c57188e312410686872aa60dfc628810d2ed2005a091c12301c708340ed80e2841b23940ac412381522f9a05ac69d01e60832054c09b194a32cc8e1817c812f118405a4023824606bc054911903ee025c1d6802306021cba011c123037606bc04b98030152084410c843707fe3b240038123035e02a488c81f703760e340e497a907fe008a04bc123035e02a41088219086e0ffc10d80fd012e1e6c1d582e7045a083411392ba845b048c10d81af0422086421b841f015211ec88c83ff012e1e6c1d580fd05ce5ea40ac8935044f0c4411a4097824602a411380fd043606bc20f911903ee025c34e869b0f3e0864bd4847b02b2000495c86cf0a35089e09181af015244641ee81f68247048c0fb8227046e149a113c1ab0247089c09181c9045a0d14373422d87de0b6c1d74227a5aa089c11684232df60eba116c2272f52048c0e483db014608b41888369046b3b24003422d887e1344c448023891e34e40118f2684530b6c07e4227891e05ca091c22907260a1c091822907260a1c00383910f7a043421f822d01fa0f6c27d82db009e0be4c448235044e17fc0cc8d3917ee2fc413b94630135089e04d822716bd08d65ee823517362e6445d8b9e846b054c62b422d872213441d742298f7a1ff40d5422796da06dc1e2948517b607e45ea421d8a124c043728a911bf107263a987b70b8106c637a895c8323551446a88f90ade1d0c1e193ac805b08dc2c686232b4a5ebc3db86e106a2116ca6898e103e6607c1ac80fd006a032c13e802c8317137c2478a3a82ff4c7491e956a800f001c0b3c10d028701c4373411d8dea57f208bd82b11ae243c9674007800e31e201bc3b52829001e0038c4105d200dc62c408d81aa08dca9c99411a56014c02a82e9245e0b3201bc037000e31fc046855d0abe045c08e8bdd0c7a33d208ec8450ea2188c604411798fe02342b58037000e303c67c85e719d9023604d8c7f2ae2234c9bc8293272a09144ef809316f100de01b8c83009e321408b8c7f0ada026c0a18999006e08b49c7868911b224044ce88d326f2)))) (q (q (ReplayFast.packedGroup 6 0x413464781710c72200c4058855122a3ac417e802f02a205041d88f0d0e160f42017c6f7259d008e0a38023005e109415680472dae1922017c4bb0899008e290852500120dfcb0f906c804315b401140198042006411b82ad00a200bcb6b81ea805f0134c17802f055a06bcb308c0280a301440268021069e1ff43ca8009055a027a028c04d00320ab471d80fc804300641568dd7045200646eb804d305e08dc01782ad2cc2008400a88888043006411b82ad1bae0134c178011005e5984ab08001085a11840988431064e00241a5821706a2385c1bb80210c9223948e382a50a5a41fc04d82cf09f219d402885b70a7258ac053404d805e599c00c807f1bae072c16d823700120ab432488e529d60a348ad852c80230ab400880fc803302940e582ad012e00bc026801905ba02ac154866700e500660e5801108c200646fc80090802123437c82ad014a001c023805b0862025c167802f08be45fc1fe90d510ea4ecc00640a580020c9c1568047091a072c00c801108c2016c21882cf001245fc05286f9080237e41fe962b10ea4b34b21980a814b60bc1568097005e02acb3082a8805f0ab408d8209001208dcbd780fd0b1a00bcad293dd01e21d3c7088b008107004400482ad15a64ef4727406d882a42b2025c209005f163400e40278cea0f1c5634023813652140db401d88a6124a009c0092349004600e80110e2662b405a80232876009c00980a5085a123401740278022007405a802328761c4cc56800d055a009c96a804b15664a92025c01d00221c4cc5680b528761234013c00d055a2a849cc83b68047004438998ad055a2394025801308c50076004801d03f601c40ac8ad300221c4cc5682ad195a008c016801316fe329c0778be708c60dfc2734023803a07ec0388cad02fa026c15680232f5e42dc5f394850ada329a011c00702fa00740fd8071195a27dc0ac80f300122b4c04d80110e2662b416782ad07b6004c0ba831f08ea081c06d80dd010602dc643915b16fe2714654401d803a008c008809b0f5605f40138071195a60ac11988d71032243c3c5871a804f007401180070022026c3d5871319660f1c24281a709523294abb88ff073e23f2011cff300210076156802306fe118c0088713315a002400988e50039008e0138cb3004605f40088713315a026c004801315a60564472834f1bae2dfc65280b91df5008e156806b069e497453583c10046325a013c0110e2601c411080fa80270044389853300260b6c0088713015e0f6c01380c30a5d009e0088713004e10b40368071034a06cc16d943b015e0f6c09882cf064e01441e083cb03a2128464b93bf283a0a7c05840c380120ab48ad8394816b18c404d40b188a214ba028c0512c864b3441188c526f601ba028c00920de44ba013c48d01560b6ca1d80af004e02e416e80110e26002415683dd07b6025c01a82a908261bbc3cc80b1071a542cb03807100a102c615683dd0f2e0dfc008871300120e844e980e301364b3c48a87f516fe32940f0817c815f00443898009055a2394298961f015e011c04b87ff007219142f08237087e0c92057c0110e26192421681d11a9901b6af280108053251c0ac4011855a00a47048029018600a40088019855a2632008c029055a01b40088005002e00045508d23021a03f4a7e82dd07d214ac20e801880db00a400b87bd07c20854156806d01f9028e1f18109083a0ea2036c009055a0b9c260869b1bf900a6a1d80170022028c014848d055a000404b802f0ffe088c43440298146005c6eb802900da002415680ae8053004409880170146375c000842d087200241568029015f1ef439a83e12226084c07e80390aa60b742e283e280db04c4008806d015e0462036c131002201b416080012c9501b6008806d015f10e4000842c8147028c53540a7823201b416091808147005c05180a7055a04343de8023008e08dc3fe848f01fa012c05881ee814f013c15680a7000e0e4c0fb40a7855a0f1c1dc83c500463052051c0a3091a29aa051c01100025e3a025c009003900a60379095057e492a00ac09714750046008810d002d004600b802901b232cc15680fd305e0b3c00383c700220004a1d8014802332cc00383c7055a03f416781fb001200149cc816900220a2c006800f26f646da014c017009e0ab40ea401d95a6056200ac009009e003400781fb22ea46dc178882f2c8500460fd809b055a05f44728cad03aa60ac46c89010d5253ac0d34009802200240148dd680230044009c2ad1c122392008c0290012004c1568dd7000a4e6407e849305be0044c1692e5068e61ac0fb85cf002a0a14b2c8e7c802b04bc83d4011855a00a40048dd701fa0b8400a85db0ba6098c132834f0f2e004412e87bd02260a1200ac00900260ab40148dd72732124c2ae800501460d3c0fb8825014e005400e804b025e02d40578bf6816b36143fe8f09026e1e4c8d440af8136115c5f88be50cea4202025cdd7000a012c1e5800f089a063c04d8b891e7606da025cdd7000a328c1df800f1ad2113200ec493009e1604915987102fd005605180a7005200246eb8005055a0d3c0fb80132732124c2ae800101fa4aec6ed8015064a1814ae3804b002202d4a75801d013602bc651818719c20efca4240af879619d43ed401d813640f40d64015855a005400e8a9904c9) (q (ReplayFast.packedGroup 6 0x2df447c8743077a1a345c14073863a2b1c471868d09ee1cfc5c0891910ea0cfc425830e80d310e427b4067b0562354407856d2842192c07c833680cb01ac0148424809b013442640618786019202ac2cb058a1b4451d40538b020d6a01ec233046206da011c02318d212cc0118c69021a00fc62f402398c62ddc14e809b04661ebc02a8bdf0ada50a446a880f11ae243c2d181470046001c0b1867718ba054c637804f2d12005c0548581084247fcbb2820b02d63194377856680470a7402a8bdf0ada026c3d781470986192c07c82332852234c2d1803d18b60e341888c5d07aa0684085816b031201ac0118424807b0a7402a8bdf0ada026c32587af028e130c07c82332852236496088d7100e01cc62f88571172237c46983d702e2150c0fe976b002e0684633804f007a014c698405581fa318c02a862318dd015607e8b771cce15ac46b88d3100e22e44608055002e24ec62d85e718ce25640d8838d18ca37247c7405596ee60bca5e800711c6316a01ec09b17be064462e80012a8a235c42b88b911a6318c0a3803d18ce014c20b800680a7622417e81bb00021ef4218809b0f5e0a741c983112a020c5c51c970f18b64f3463283d70dfa52041b281e7082900f604d87bd0f5e16ac4e4800718ca0e4c51c403b8d4e025c535400b891e002a011c03b0051002e04f84b3007a008407b802900c2002c02982c504be111c975852525d212dc23987990f3e0a0a005c09f00c2149401e89cd097612cc01080f7014610c40338029064e04f4166828905d201dcb5c827f00d2008c223800a80470154220840302564bac0114077813e12ec259803d004203dc09e80610a4a0ba41668289139a4ba4051843100ce00a4193824129625e342ec85e126e2587cb3087b7074201a4245800a80d3026c8368077036e00e45bb400b801604940349165225a4b248ac4077802e026c83683f7070a00e462d4061813e12cc01e802101ee4e0c16680290a5a1b742c792e906961b5c36f872d0e4a622412680d10eb2090201ed38300521624c17852d0976160cacf803d305e587cab5862500ed00f6014815d091660bc0f281df0b1214b425d83e10f26027c25385832b3e13e40df802103720ba41668ae515ee111c2b3803d01320cca01ec0a3013e0084218806700520c9c2a484d715ea00f41a5806104a645648bb9131229e0c2c8bc406189ae421484f90a120c63ebc030812712ad00f6bee83fd1f2621d401e8e4b20c9028e22f809f805216bc053803f009e027ca7587bd0b1e0f8436b86df042a056423b836b01461292053c09f0b5e00a4299804f29d60d2c2c798891ebd029604d81a7304d027e2d780c88097005c0be8b7f127a321a014c0290b5e027c223802902c6027c295850f1c2e128c0ac4029814a027c02580a7005203540b140a5813e0154087409f82c6012c17480a7014a03c411b8a432706027c0e380ab0a4a52f4b0280af035e27a425380f4815f52c41948114815702941ca80a701e2290c1ee9383038e581429681812ad602aca858499044a4f9c3ae94b08157012c2f397a0814f12cc04f40a5814a12ecbd7816280d345fc03495211256487a025c0a7013e0a1c0b1804b2ccd00f689c9133007a416a053c1632f5e029648e86e6813f027c953891c813f050c2994029888e00a201ec87f0fd600f4075403f811610c4c56809f007e026c267801701361eac218801107ce01c417488e5001a622c1bf80a5030e0a4414e86f70d1203943b19400814b026c3d58085171e2ddc5bd83d930121a2437b88ff040a243c52c403f802e022cc4680b5013e0c9c218943b315a0044005834f06a2412c7ee800f1f9617e401f825b105221b48219663208e1d9c0e683d2813f050c045409598ae0ba4637409181361654c138c508117005c05a843101220ba4045809b099602140ec921d05390246a1d98ad00220f9c8d0408bb15a50ec8d0408387ae1bf40594073828e08bc4b198a080b308cc18f8091011500e691a982a80470a6ca84847280270034009800e8043008c01785a30a5a0004010804f0f7a0ab404b802f0b46008c00c800908c21cd439283e10422084c2a980730b1e0164ca183b30f3600e40b183e9088e189a01cc2ad00724e646ae40598b1e0ab411c92b7043a016407e4073855a5accc44988700b225da010c021009e01ca010c02f0b46008c00c82ad0a5a3edc02280fd01060084b82856b11aa23e404d867509b6646412a8f3b1825008604a8bf718e2008204ac14d012a04a42b680bf077e0a5a010c7af0ada3ed4a42802111aa09cc0a3971a805f026c04f802f0966005c202805b03c5027e38980738966008c296405b83b202fc4e581d6805f008c00c8431005e0434c468017021a01c415680fd059e026c5af8bed02ce2fdc61e811d311619d4485891317c6141442a89012b0255dc20a402f80322fc2011c0190a42008c5f8843100321494290802316be129c0a781cb01362fa4b6188d92582234c44e88d710a20b3c27c80093232005c13b8beb2b0a297cc8782bf2e0e09b442d8007258e2f8a011c52100462e240db80bf01360c7c07092fe8047148420285250032008c017801700a225ac6444051828e15b42d488d7100e150c04d8321052100be00492c70c26001a011c5210a4a33140a38023002e0ab407e8009078a001c96383cb077e) (ReplayFast.packedGroup 6 0x325a007c0050136003c67087af0069003e0188029010a00bca1d800501361e9c01a800f072600f2007c02f01361e9c01a8bf1006200a404287bd06c250ec02582e9001e0f8401183c30426037c64e85e5101a323c3f8804502e2201c0a398a0809700c40148085005e50ec002803d9d86003a01ac029006201345664029806200bca1d80050136061c0ec8277049e1e9cad6819111ae09a445982e9004600043448379006a001c1e481530052031a01ac311052205c4022814700d20d7a017c0050062026c0178035030e07640be87a72b5a235c403808b305e52f4003829111c6011201ac02f0022001401a8c47029260bc01f4035805e00c4a1d8005000200d4007800d010a069cc1794bd02f100d601780050062026c01a82e9305e53aca5e802306fe00f402581f519c1012e06f809b0d1220343f6937905aa0a2400383bd09c632740d786d101aa361201ec02f000a05e201ac005002e00fc0528cac805f043401f8589136e026c08680170f56018c06a9071027a00a4c45804a805b0a2414a93950045007607e8237003201fc003884d14d60b6c55f80f11d910016017802d000a0dfc017803100e20d840298393071a005c00e803d03b233546628c8f006a068c0a38c510222013606f801a807b0d841c98017071a0dfc04d95bb12d6235c4f389e3191a32241488807028e0144bd8805d0036310a00ecbf112d62f8a002c02f00e200c4026804f002e0014029896b17d601e45f1802306220ba44998bdd00124b1a002c04d0062013c00b8071000a01ac02993cf245600f407d82130ada051c77984250326002c974959f0172534442297ab14ea0072002c04d00e200c404d8053011600f40028011195605f44f989f7188e017400d403d813627fc501823b006a024c625801b85d2008a002c02f006201c4029804d01361ebc00d82e9000a008401e859507aa0684033400583ee06ac256800514d603dc1fd401b8062026c3d7802307b20194188801f2ff6019c00d40658062005c1c2809b07ee015e4f389e30125013601780710062026c5f8803518a2013c0ca8017198a051c026904d00a60ba41888cd52fce008c64e86890b4a333c00fc01f258d0136038804f002e065401883610b5a10941a5960d266a323a017c071009a015c31195a508b63144a7e874f002200bc3534057806201c40268bf1006a314402780a9002e0654003814506c2026c17480230d12015cb448845193a1cf41dd960f089a07b466780290636323a02bc071009a2fc401a8c51009e022c65682e9006202a400b8195000e05143db83610b0233140b1837b2eca11341ca8ccf07760424a7f98c9193a034421081772ad501363db803100e20d84026804f2d121d4c0458017015215742c0858d08b2127403a842111ae0194487839515c61bbc06880570a664c746544057a9fe281402b82e9094e058202bc0f729fa025c044404d80e2026c02b86230b1a5694a7e804f0e9e1d34045806329a6082407684a70926013462480b932261652031c011188d015e04d87af000e01c4018806d009e022c05493dd29a23a0403180571aca5e4c5f3406380da013c038808b002e00c405487b727ba1e5c03b839529a23a041b094d30146029c03c813b00462fb4174806300122f72053c07127ba5344740809b0f5e001c1b081452c1e029c1748eab29fa11341438632814f026c01180fd08ca0ab466682a31416281c02e40a38062001c04d8029004201d42268eab05d2008c03c83bb04d227bc4f5805d193501e604d8277133e266c0494077806202a403a806480db1574027807502c6026c3d780070062005c05491ff08b23e5c103817111a611349bc8eab05d2008c3448a5705aa01b413485b904ed01b63448d992d9a0204c99862f2d160e9c419403d80e203dcb448c44806306dc0368077006201e403b803105d22dd400c803d2f5e569422d8e090e9e1a9a01ecb7500ee026c0368b89007a2e3c33a8b5680f32d7c02d850a80ef026c0db806d171225cc4b7801116ea01e40278b8f00ee2d7caa2819116fa026617487f3004501de0088b7500f2013c036982f05d2008c03b808c80db01b408682e9006201e601f8b7e80db2dd4259801080b700040518011004201b404c81b50812026401a8011017e08ac04d805b00f20fb465f40a380220084535801100da02fc01082ad03ee0d3c00383c5212d0266253801080db01ec0088431017e0024115809b0146112c04c943f0cea272c03690728133026401a8ce081470ab40df85ca80b7016c670409f837e268a04cc07b017e00d40df809b134638fa01ac01100420ab469480990022123c156802129a21edc0e48035109902660088089804229aa018c03101f9017e3d7868932662664a0a96d30ce2234c46d93790106040201cc9a30a2900c615684b30862008c0db80df01362e244b789730d1200f4018804f002e1154c1584d3063e00e440c85f10c56234c9bc886314ae017c0444031813612cc5c48023171e06dc4b9896f055a02640188b5f2a8a06443f98b7c8063026c5c4803d00461a245c781b712e625bc06f82ad07b206fcc1785e7002e2e1c6df845509a6360c01c881912b617c431580312b821c5406087e481330ab403b809b036e2e244b9896f1706023471985bf1fe101de0038b8f013606dc5c4897312de1574a0a85bf11aa))) (q (ReplayFast.packedGroup 6 0x4f441b92b7005a5fcc1d9884908121e6c4508a5f0a021e8465c850d199d003604d80230d12323c00387131426285c3d38431193a2f4c26e83bd05fe249c0068ccf0a4a05ec8fd91a70cda19c413785cc80270024014801117e2007400780050062331400b8013193a2f4c1748a13142e076404d87a706c2008c34480df0bce33542b280a10352333c0e78c8f0e1e060400a866d0ce200649d683bd000e007e1c6801e8033037c1ea8925123604e49bc816502de242437986f111d1005604d87a70ed22494491887112024624abb84c52f5632e2009c01705d20d8404d80d50bce002c51d8cd5027a028477b8ccf1e3e323a005c23701aa54e40058a3a8013004400780050012314401080131a52598401d40138032003c008800918a2008404d80050a9600a45f8801d0f4e00c4c178001000e4b141e3814b191e10340098c9d17a60cf4429876a802703f41678237035e025c00a81f1106e021c009401980223314004c01d005200642b58beb0136007400c856b001e10c40188025305e005cadd88d711b2243c4808c4b0012008433a89d523821e2c019928b15c6112c0674025803a00642b58c4b000e0074007809b0042258200cc01d005200c40088361001e10c404d802504ee165411b8019001219d407e82cf004e001cc8c90812382092420a826901e64a2c00a83110b36085c20d8182804f026c013823a804b00a4018800f00220d8400e802517ba001401a802b005e60bc0af402f807a310a015c031001e00441b0801d004a00a45ee8035188a52f400b802b071a001c1de8ae8805700a4018800f00220d8400e802517ba52f400b8035188a1d0c11b809b282a235447c80050ffa03f43c9879500560604b0f933502be0244a138c1105be164409b875f2f5655ac3518c4908120a82015c0110a5a0074018800f00220d84012802917ba00d4622874307aa026ca0a88d3113a1e9c01594bd005e005c62686f50aa202b2015c01d0062003c0088361004a00a45ee8035188a1d0c04d941511ae215c45c88db0f4e10c4621802b06fe5c7409e8037189a520404180332b0100aea7581f729d200aa01bcc4300522f740188037007b25ac00b4037b05e05ec0038e091d9100d611b809b282a234c44e81af012e00540f8813d001620dc0fb837f2dda3134017971d188500be04d8ec52ffa102452f8c48804b026c33a8576803b00a4018801106c2003c0028ce117ee009401a802f030e026ca0a88d92582237c00e9585006d00760c3801d26be00de2538cbe803b315c00c818700f603e40fb81fd07ba3254258801c806b00c4002801119c200a45fb8025005e061c04d941511a64de446f8a2b145e0d8401a8ca307aa0ba4011868901be36644cc939512125b4c04e8081011d00be04d8187145628bc0178035194606a42f38cda806b0ab42df801a805f066c0ff82010136061c3d78c571452177c00c80b900f636140fb813d06fe564a012c029000a2fdc11b855d005e328c1ea8025033607bc0f880d5008d00be11b9539012e52fa012c00500522fdc0088ce100620d84007802f006a009400b4035800a15740088ce100522fdca7581d319b6157c6654025800e026c0c38a2b145e0e1c0128093032e3254011809500f60ba400c801d03ed00be04d81870f5e28acc1780172b76234c46c889d2582129c65f80e126be297ca2c9309021602040c4816d00b100a60088005005233840c3809b00b628ac517803101260252014c1bf006200441b0800f0862001404d802903b2093c017819104d20ba401183d90d125b4ca228035013619c4336954511a60c8c18487a707921d8c00380ad0622182c148896b0df6173201ac09b00620044014802f0476051c00281bf049e0d840ec87a71f6a2354407940d04d20ba4011868911a64de418296a1040204fc021402f83b2026c06b8594805306fc008800f000a00c404d805b0052314407b90df00c2026ca0a88d511f2235c4598851100e06fc2188c45005e005c01a800703320b440a28073008900d63de8393000228e46258c4d12f24332017c09b2f5a00dc0038311188500a604d87a7037e00c40088361001e001401482e900461a2406f809f005e00d466a8741007a327401f8ec30622323c0b881cf1a96083c0208017199e0d3c3de8001147100fe04d8361142e1d0401e80df1426016c77380bb017a00fc024891b2759012606f868907b24de4460810b272a15140b6865f043d00f606f87a7078600f498c403581be0d8404d8035193a2f4c1e1803d007f37d40a38cc4807b0f0c06f83d90f4e00f4492876c807b204c09c8185281900d606f809b0d1206fc1b096b3051200b40ab884902e2204c6478cc506223b0c182402f81be00445098a17037e00c41b0800f0862026c0d1819d033e068466a8c9d31125acc016884926f21fd447d8103020a565c05e81c1038601f427687c3089a21fc41193b117023d9c03740298862026c0c8801b2a8a236448092c111a64de42b787a70d1201244cc8a5d01be4e54acb82d70be2183c944883b10621f24b458637070a1bdc08b40118966003e007810d007e00bc0028167194e622c2ac400f805e50ec00880050062026c00781d518a22f7407b859507ce1ebc96883a5017204f47d2400f805e0014014800f011500a6008809b195a05f46598be713e627dcaa281910132) (q (ReplayFast.packedGroup 4 0x56ecbde88d30e2a0592003c5e70136008c00b82ad000e02a4046855d15d212741de801300163c7c1518a07141616fa009c09b04d227bc4f58092801f0ba40044005800600c40148005001100361c894eb000b01e400d40018006002400e8029006200441b0800f0862001404d800d00321c4c3de801305d260bc1c98001004609dc5f28a390e86268c02f8bec802700640018009003a00a4018801b000e01e4a75837f002a05c40094015802a026a00cc0030062005c004801b013625ac00ac057052100360018009005200c41748023001a005c0328079046e03542f39539001628ec2ae806b027a0e548ff8319068605acb8793e7295d003600482e90046000c156809b003a1e9c014803100220d84002800d305e09dc4cd899f0071003600482e90046000c156809b003a1e9c014803100220d84002800d04ee266c4cf85150aba42c469c400d800e0024001801d001e00c400a852500190056a75837f003a00c4001970f00275bac022400d800e003436490ba801b53ac1bf81af2a1208dc1749889076664543ab89f527ce630c022816b2dd5000e004809b003a1e9c01480310022003c00281d917e208dc009982f0f7a0ba4a758001297a001c011837f191e0f643448171000600340d7805502e6157406a85e7001628ec1668cd5198a) (ReplayFast.packedGroup 1 0x4d803100220d84014801d0f4e00240018001001a005c002800f00461a242f3800706220e3400f85ad0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38428 : (runProg 6 (evenMask 217) (s38428,get4 s38428 0) p38428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h44 h76 h84 h88 h94 h96 h102 h104 h106 h118 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s38428 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,Z6815,(R u1 Z4 1)⟩,⟨(R u15 Z732 15),(R (R (R Z4226 u20 20) u84 84) u106 106),(R Z7595 u118 118),(R u15 Z732 15)⟩,⟨(R Z1737 u38 38),Z5084,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2571 113),Z6016,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z152,Z3642,Z6943,Z152⟩,⟨(R Z965 u84 84),Z4464,Z7773,(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5232 u20 20) u84 84),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2806,(R Z6192 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3829,(R Z7124 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1238,Z4754,Z1238,Z1238⟩,⟨(R Z2211 u44 44),Z5359,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3049 127),Z6463,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4084 u76 76),(R Z7255 u118 118),(R u79 Z557 79)⟩,⟨Z1397,(R (R (R Z4929 u20 20) u76 76) u84 84),Z1397,Z1397⟩,⟨(R u102 Z2382 102),Z5779,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3235 63),Z6659,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3467,(R Z6836 u94 94),(R u65 Z27 65)⟩,⟨(R u79 Z753 79),(R (R Z4244 u20 20) u84 84),Z7646,(R u79 Z753 79)⟩,⟨Z1808,Z5168,Z1808,Z1808⟩,⟨(R u113 Z2634 113),(R Z6060 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3686,Z6995,(R u1 Z211 1)⟩,⟨Z1064,Z4568,(R Z7843 u44 44),Z1064⟩,⟨(R u104 Z2009 104),(R (R Z5256 u20 20) u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2859,(R Z6228 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z3876,(R Z7163 u44 44),(R u1 Z415 1)⟩,⟨Z1285,(R (R Z4780 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2273,Z5404,Z2273,Z2273⟩,⟨(R (R Z3097 u44 44) u58 58),(R Z6511 u94 94),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4124 u20 20) u84 84),Z7295,(R u15 Z621 15)⟩,⟨Z1470,(R Z4952 u76 76),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5844 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6703 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,(R Z6874 u44 44),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4288 u106 106),(R Z7688 u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1846,(R (R Z5194 u20 20) u84 84),Z1846,Z1846⟩,⟨Z2681,Z6103,Z2681,Z2681⟩⟩,⟨⟨(R Z269 u38 38),Z3733,Z7041,(R Z269 u38 38)⟩,⟨Z1096,(R Z4656 u106 106),Z1096,Z1096⟩,⟨(R u104 Z2075 104),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u49 Z2932 49),(R Z6288 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z465,Z3978,Z7193,Z465⟩,⟨(R Z1314 u58 58),Z4823,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2313,Z5550,Z2313,Z2313⟩,⟨(R u63 Z3127 63),(R Z6551 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z676,Z4172,(R (R Z7390 u44 44) u118 118),Z676⟩,⟨Z1509,(R Z5031 u76 76),Z1509,Z1509⟩,⟨(R u49 Z2514 49),Z5890,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z6738,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3587,(R Z6906 u94 94),(R u1 Z92 1)⟩,⟨(R Z911 u84 84),Z4406,(R (R Z7728 u94 94) u118 118),(R Z911 u84 84)⟩,⟨(R u104 Z1862 104),(R (R Z5214 u20 20) u84 84),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2738 113),Z6139,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3765,(R Z7102 u44 44),(R u15 Z309 15)⟩,⟨(R u88 Z1162 88),Z4716,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2130 u106 106),(R (R Z5309 u20 20) u84 84),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u122 Z3009 122),Z6412,(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4028,Z7234,(R (R Z507 u76 76) u106 106)⟩,⟨Z1364,(R Z4905 u76 76),Z1364,Z1364⟩,⟨Z2351,(R Z5688 u106 106),Z2351,Z2351⟩,⟨Z3177,Z6591,Z3177,Z3177⟩⟩,⟨⟨Z706,(R (R Z4200 u20 20) u84 84),Z7449,Z706⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z5059 u20 20) u84 84),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2534 113),Z5983,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,Z6767,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3436,Z6821,(R u1 Z9 1)⟩,⟨(R u15 Z736 15),(R (R Z4230 u20 20) u84 84),Z7619,(R u15 Z736 15)⟩,⟨Z1765,Z5110,Z1765,Z1765⟩,⟨Z2594,(R Z6024 u118 118),Z2594,Z2594⟩⟩,⟨⟨(R Z165 u20 20),Z3649,(R Z6971 u94 94),(R Z165 u20 20)⟩,⟨Z1023,Z4492,(R Z7788 u44 44),Z1023⟩,⟨(R u102 Z1959 102),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2815 63),Z6200,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3854,Z7131,(R u88 Z382 88)⟩,⟨Z1257,Z4764,Z1257,Z1257⟩,⟨Z2218,Z5377,Z2218,Z2218⟩,⟨(R u127 Z3057 127),(R Z6476 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z573,(R (R Z4093 u76 76) u106 106),Z7262,Z573⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R (R Z4933 u20 20) u76 76) u84 84),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u102 Z2389 102),(R Z5818 u106 106),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3239 63),(R Z6667 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,Z6844,(R u65 Z31 65)⟩,⟨(R u15 Z759 15),(R (R Z4248 u20 20) u84 84),(R Z7650 u118 118),(R u15 Z759 15)⟩,⟨Z1813,(R Z5175 u106 106),Z1813,Z1813⟩,⟨Z2647,Z6068,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z225 65),Z3701,(R Z6999 u118 118),(R u65 Z225 65)⟩,⟨Z1074,Z4580,Z1074,Z1074⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5271 u20 20) u84 84),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6255,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R Z7170 u118 118),(R u65 Z434 65)⟩,⟨Z1289,Z4785,Z1289,Z1289⟩,⟨(R Z2289 u106 106),Z5417,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3107,(R Z6519 u94 94),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z634 15),Z4134,(R Z7332 u94 94),(R u15 Z634 15)⟩,⟨Z1491,(R Z4971 u76 76),Z1491,Z1491⟩,⟨(R Z2477 u44 44),(R Z5849 u106 106),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3267 63),Z6716,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3542,(R Z6879 u118 118),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4310,(R Z7694 u94 94),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z1850 104),(R (R Z5200 u20 20) u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2690,Z6111,Z2690,Z2690⟩⟩,⟨⟨(R Z273 u38 38),Z3745,(R Z7048 u44 44),(R Z273 u38 38)⟩,⟨Z1108,(R Z4668 u106 106),Z1108,Z1108⟩,⟨Z2086,(R (R (R Z5296 u20 20) u84 84) u106 106),Z2086,Z2086⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6312,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z474,(R (R Z3983 u20 20) u84 84),(R Z7200 u118 118),Z474⟩,⟨(R u122 Z1323 122),Z4877,(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨Z2327,(R Z5567 u106 106),Z2327,Z2327⟩,⟨(R u63 Z3139 63),Z6559,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z688,Z4180,Z7425,Z688⟩,⟨Z1519,(R (R Z5037 u76 76) u106 106),Z1519,Z1519⟩,⟨(R u49 Z2518 49),Z5938,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,Z6744,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3598,Z6913,(R u65 Z116 65)⟩,⟨Z915,Z4418,Z7737,Z915⟩,⟨Z1871,(R (R Z5218 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R Z6151 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,Z7108,(R u79 Z328 79)⟩,⟨(R u96 (R u88 Z1210 88) 96),Z4732,(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2135,Z5313,Z2135,Z2135⟩,⟨(R u122 (R Z3015 u106 106) 122),(R Z6431 u44 44),(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4040,(R Z7239 u94 94),(R (R Z511 u76 76) u106 106)⟩,⟨Z1370,(R Z4913 u76 76),Z1370,Z1370⟩,⟨Z2358,Z5701,Z2358,Z2358⟩,⟨(R Z3198 u58 58),Z6607,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z715,(R (R Z4204 u20 20) u84 84),(R Z7459 u118 118),Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5065 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),(R Z5988 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,Z6783,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,Z6826,(R u65 Z19 65)⟩,⟨(R u79 Z742 79),(R (R Z4236 u20 20) u84 84),(R (R Z7625 u44 44) u118 118),(R u79 Z742 79)⟩,⟨Z1786,(R Z5120 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2609 49),Z6036,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3661,Z6979,(R Z190 u84 84)⟩,⟨Z1048,Z4502,(R Z7794 u118 118),Z1048⟩,⟨(R u102 Z1968 102),(R (R Z5244 u20 20) u84 84),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2837 127),Z6212,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3861,(R Z7135 u118 118),(R u88 Z393 88)⟩,⟨Z1262,(R (R Z4770 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2229,Z5381,Z2229,Z2229⟩,⟨Z3068,Z6484,Z3068,Z3068⟩⟩,⟨⟨(R Z587 u44 44),(R Z4104 u76 76),Z7279,(R Z587 u44 44)⟩,⟨(R u96 Z1427 96),(R Z4938 u76 76),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2401,Z5824,Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z6679 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,Z6850,(R u1 Z36 1)⟩,⟨(R u15 Z765 15),(R (R Z4252 u20 20) u84 84),(R Z7662 u44 44),(R u15 Z765 15)⟩,⟨Z1818,Z5183,Z1818,Z1818⟩,⟨Z2664,(R Z6083 u44 44),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z237 65),Z3708,(R Z7027 u44 44),(R u65 Z237 65)⟩,⟨Z1082,Z4628,Z1082,Z1082⟩,⟨(R u104 Z2066 104),(R (R Z5275 u20 20) u84 84),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u88 Z2892 88),Z6264,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3884,Z7178,(R u65 Z446 65)⟩,⟨Z1294,Z4810,Z1294,Z1294⟩,⟨(R Z2293 u76 76),Z5453,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u122 Z3111 122),(R (R Z6527 u94 94) u118 118),(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4149,(R Z7345 u94 94),(R u79 Z648 79)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z4978 u76 76),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u104 Z2495 104),Z5859,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3291 127),Z6722,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,Z6889,(R u65 Z68 65)⟩,⟨Z864,Z4348,(R (R Z7703 u94 94) u118 118),Z864⟩,⟨Z1854,(R (R Z5204 u20 20) u84 84),Z1854,Z1854⟩,⟨(R Z2697 u84 84),Z6124,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u102 Z289 102),Z3756,Z7056,(R u102 Z289 102)⟩,⟨Z1141,Z4684,Z1141,Z1141⟩,⟨Z2095,(R (R Z5300 u20 20) u84 84),Z2095,Z2095⟩,⟨(R u113 Z2956 113),(R Z6332 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z481,Z3992,Z7221,Z481⟩,⟨(R u122 Z1330 122),(R Z4885 u106 106),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2340,Z5572,Z2340,Z2340⟩,⟨(R u127 Z3153 127),Z6571,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z692,(R (R Z4190 u20 20) u84 84),(R Z7434 u94 94),Z692⟩,⟨Z1525,(R Z5043 u76 76),Z1525,Z1525⟩,⟨(R u113 Z2526 113),Z5959,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R Z6753 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R Z6927 u44 44),(R u65 Z127 65)⟩,⟨(R Z938 u20 20),Z4440,(R Z7754 u44 44),(R Z938 u20 20)⟩,⟨(R Z1894 u38 38),(R (R Z5222 u20 20) u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2764,Z6159,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z343 79),Z3810,(R Z7113 u44 44),(R u79 Z343 79)⟩,⟨(R u88 Z1218 88),(R Z4737 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2154,Z5330,Z2154,Z2154⟩,⟨(R u63 Z3019 63),Z6439,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z7244 u94 94),(R u15 Z518 15)⟩,⟨Z1381,(R Z4918 u76 76),Z1381,Z1381⟩,⟨Z2367,(R Z5761 u106 106),Z2367,Z2367⟩,⟨(R Z3202 u58 58),Z6615,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4208 u20 20) u84 84),(R Z7486 u118 118),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5069 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),Z5996,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3394,Z6790,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R Z6831 u94 94),(R u65 Z23 65)⟩,⟨(R u79 Z747 79),(R (R Z4240 u20 20) u84 84),(R Z7639 u94 94),(R u79 Z747 79)⟩,⟨Z1791,Z5153,Z1791,Z1791⟩,⟨(R u113 Z2623 113),Z6051,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z194,Z3668,(R Z6988 u94 94),Z194⟩,⟨Z1053,Z4558,(R Z7834 u44 44),Z1053⟩,⟨Z1990,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1990,Z1990⟩,⟨(R u127 Z2849 127),Z6220,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z406,Z3868,(R Z7147 u44 44),Z406⟩,⟨Z1268,(R (R Z4776 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2237,(R Z5399 u106 106),Z2237,Z2237⟩,⟨(R Z3093 u58 58),(R Z6499 u94 94),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4116 u76 76),(R (R Z7285 u44 44) u118 118),(R Z591 u44 44)⟩,⟨Z1452,(R Z4947 u76 76),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z6691,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,Z6860,(R u1 Z40 1)⟩,⟨(R u79 Z788 79),Z4274,(R Z7679 u44 44),(R u79 Z788 79)⟩,⟨Z1834,Z5189,Z1834,Z1834⟩,⟨(R Z2672 u20 20),Z6091,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z247,Z3719,(R Z7032 u118 118),Z247⟩,⟨Z1086,Z4644,Z1086,Z1086⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5288 u20 20) u84 84),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6279,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3950,(R Z7186 u118 118),(R u65 Z452 65)⟩,⟨Z1302,(R Z4819 u106 106),Z1302,Z1302⟩,⟨Z2302,Z5483,Z2302,Z2302⟩,⟨Z3117,Z6539,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z659 79),(R Z4162 u106 106),Z7358,(R u79 Z659 79)⟩,⟨Z1505,(R Z5017 u76 76),Z1505,Z1505⟩,⟨(R u49 Z2509 49),Z5868,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),(R Z6729 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z87,Z3577,(R Z6899 u118 118),Z87⟩,⟨(R Z888 u20 20),Z4372,(R (R Z7723 u44 44) u94 94),(R Z888 u20 20)⟩,⟨Z1858,(R (R Z5208 u20 20) u84 84),Z1858,Z1858⟩,⟨(R u49 Z2705 49),Z6131,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z300,Z3761,(R Z7071 u94 94),Z300⟩,⟨(R u88 Z1156 88),Z4696,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2107,(R (R Z5305 u20 20) u84 84),Z2107,Z2107⟩,⟨(R u122 Z2998 122),(R Z6344 u118 118),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z485,Z4010,Z7228,Z485⟩,⟨Z1343,Z4898,Z1343,Z1343⟩,⟨Z2345,Z5594,Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R Z6583 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,(R (R Z4196 u20 20) u84 84),(R Z7441 u94 94),Z696⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5051 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z5967,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,(R Z6759 u44 44),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3635,Z6936,Z139⟩,⟨Z960,Z4454,(R (R Z7761 u44 44) u118 118),Z960⟩,⟨(R u102 Z1905 102),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2776 u38 38),Z6172,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z354,Z3823,(R Z7118 u94 94),Z354⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4747 u76 76),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2189,Z5339,Z2189,Z2189⟩,⟨(R u63 Z3030 63),Z6455,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4064 u76 76),Z7251,(R u79 Z550 79)⟩,⟨(R Z1390 u95 95),(R (R (R Z4923 u20 20) u76 76) u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2374 u38 38),(R Z5768 u106 106),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6623 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4216 u20 20) u84 84),(R Z7585 u94 94),(R u15 Z727 15)⟩,⟨(R Z1733 u38 38),Z5074,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2548 49),Z6008,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3412,Z6809,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,(R Z6818 u94 94),(R u1 Z5 1)⟩,⟨(R u15 Z733 15),(R (R (R Z4227 u20 20) u84 84) u106 106),Z7601,(R u15 Z733 15)⟩,⟨(R u102 Z1750 102),Z5087,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6019,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨Z154,Z3644,(R Z6944 u118 118),Z154⟩,⟨(R Z966 u84 84),Z4468,Z7783,(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5233 u20 20) u84 84),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2808 63),Z6195,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3830,(R Z7125 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1239,Z4755,Z1239,Z1239⟩,⟨(R Z2212 u44 44),Z5374,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),Z6472,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4089 u76 76),Z7259,(R Z562 u76 76)⟩,⟨Z1398,(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),Z1398,Z1398⟩,⟨(R u102 Z2383 102),Z5784,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3236 63),Z6660,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,(R (R Z6837 u94 94) u118 118),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),(R (R Z4245 u20 20) u84 84),(R Z7647 u44 44),(R u79 Z755 79)⟩,⟨Z1809,(R Z5172 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2635 113),Z6063,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3688,(R Z6996 u44 44),(R u1 Z212 1)⟩,⟨Z1070,Z4572,(R (R Z7844 u44 44) u118 118),Z1070⟩,⟨(R u104 Z2010 104),(R (R Z5257 u20 20) u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2860,Z6244,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z421 1),Z3877,(R (R Z7165 u44 44) u118 118),(R u1 Z421 1)⟩,⟨Z1286,(R (R Z4781 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2274,Z5408,Z2274,Z2274⟩,⟨(R u122 Z3099 122),(R Z6512 u94 94),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4126,(R Z7296 u94 94),(R u15 Z622 15)⟩,⟨Z1471,(R Z4956 u76 76),Z1471,Z1471⟩,⟨Z2454,(R Z5846 u106 106),Z2454,Z2454⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6704 u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,(R Z6875 u44 44),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4298,(R Z7691 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1847,(R (R Z5195 u20 20) u84 84),Z1847,Z1847⟩,⟨Z2684,Z6104,Z2684,Z2684⟩⟩,⟨⟨(R Z270 u38 38),Z3735,(R Z7042 u94 94),(R Z270 u38 38)⟩,⟨(R Z1098 u24 24),(R Z4658 u106 106),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u104 Z2081 104),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6300,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z466,Z3980,(R Z7197 u44 44),Z466⟩,⟨Z1317,Z4825,Z1317,Z1317⟩,⟨Z2318,(R Z5559 u106 106),Z2318,Z2318⟩,⟨(R u63 Z3128 63),(R Z6552 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z679,Z4174,(R Z7412 u94 94),Z679⟩,⟨Z1510,(R Z5032 u76 76),Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z5914,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,Z6739,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,Z6907,(R u1 Z103 1)⟩,⟨(R Z912 u84 84),Z4408,(R (R Z7730 u94 94) u118 118),(R Z912 u84 84)⟩,⟨(R u104 Z1863 104),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2739 113),Z6140,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3767,Z7103,(R u15 Z315 15)⟩,⟨Z1168,Z4722,Z1168,Z1168⟩,⟨(R Z2131 u106 106),(R (R Z5310 u20 20) u84 84),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6415,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4032,Z7235,(R (R Z508 u76 76) u106 106)⟩,⟨Z1366,(R Z4906 u76 76),Z1366,Z1366⟩,⟨Z2352,(R Z5689 u106 106),Z2352,Z2352⟩,⟨Z3186,Z6592,Z3186,Z3186⟩⟩,⟨⟨Z708,(R (R Z4201 u20 20) u84 84),Z7450,Z708⟩,⟨Z1659,(R (R Z5060 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2535 113),Z5984,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,(R Z6768 u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3437,Z6823,(R u1 Z10 1)⟩,⟨(R u15 Z737 15),(R (R Z4231 u20 20) u84 84),Z7620,(R u15 Z737 15)⟩,⟨Z1770,Z5111,Z1770,Z1770⟩,⟨(R u49 Z2596 49),Z6031,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z174,Z3651,Z6973,Z174⟩,⟨Z1025,Z4496,(R (R Z7789 u44 44) u118 118),Z1025⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5241 u20 20) u84 84),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z2824 63),Z6203,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3858,(R Z7132 u44 44),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1259,Z4765,Z1259,Z1259⟩,⟨Z2219,Z5378,Z2219,Z2219⟩,⟨(R u127 Z3061 127),Z6479,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z576,(R (R Z4096 u76 76) u106 106),(R Z7263 u118 118),Z576⟩,⟨(R Z1418 u20 20),(R (R (R Z4934 u20 20) u76 76) u84 84),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2390,(R Z5819 u106 106),Z2390,Z2390⟩,⟨(R u63 Z3241 63),(R Z6668 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,Z6845,(R u65 Z32 65)⟩,⟨(R u15 Z760 15),(R (R Z4249 u20 20) u84 84),Z7654,(R u15 Z760 15)⟩,⟨Z1814,(R Z5176 u106 106),Z1814,Z1814⟩,⟨Z2652,Z6071,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z226 65),Z3703,Z7006,(R u65 Z226 65)⟩,⟨Z1075,Z4584,Z1075,Z1075⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5272 u20 20) u84 84),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6256,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,Z7173,(R u65 Z437 65)⟩,⟨Z1290,Z4789,Z1290,Z1290⟩,⟨(R (R Z2290 u76 76) u106 106),Z5435,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u122 Z3108 122),(R Z6520 u94 94),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4140,(R Z7338 u44 44),(R u79 Z645 79)⟩,⟨Z1492,(R Z4974 u76 76),Z1492,Z1492⟩,⟨(R Z2478 u40 40),(R Z5852 u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3269 63),Z6719,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,(R Z6881 u118 118),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4320,(R (R Z7695 u94 94) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1851 104),(R (R (R Z5201 u20 20) u84 84) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2694,Z6112,Z2694,Z2694⟩⟩,⟨⟨(R u102 Z282 102),Z3746,Z7049,(R u102 Z282 102)⟩,⟨(R u88 Z1114 88),(R Z4672 u106 106),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2087,(R (R (R Z5297 u20 20) u84 84) u106 106),Z2087,Z2087⟩,⟨(R u113 Z2952 113),Z6316,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z475,(R (R Z3984 u20 20) u84 84),Z7215,Z475⟩,⟨(R u122 Z1324 122),Z4878,(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2328,(R Z5568 u106 106),Z2328,Z2328⟩,⟨(R u63 Z3140 63),Z6560,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,Z4184,(R Z7429 u44 44),Z689⟩,⟨Z1520,(R (R Z5038 u76 76) u106 106),Z1520,Z1520⟩,⟨(R u49 Z2519 49),Z5942,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3321,Z6745,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3601,Z6914,(R u65 Z117 65)⟩,⟨Z917,Z4420,Z7738,Z917⟩,⟨Z1886,(R (R Z5219 u20 20) u84 84),Z1886,Z1886⟩,⟨(R Z2750 u118 118),(R Z6152 u44 44),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,Z7109,(R u79 Z331 79)⟩,⟨(R u88 Z1212 88),(R Z4733 u76 76),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2141,Z5317,Z2141,Z2141⟩,⟨(R u122 (R Z3016 u106 106) 122),(R Z6432 u44 44),(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨Z512,Z4044,(R Z7240 u94 94),Z512⟩,⟨Z1371,(R (R Z4914 u76 76) u106 106),Z1371,Z1371⟩,⟨Z2360,Z5702,Z2360,Z2360⟩,⟨(R Z3199 u58 58),Z6608,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4205 u20 20) u84 84),(R (R Z7481 u44 44) u118 118),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2539 113),Z5991,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3380,Z6784,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R Z6827 u118 118),(R u65 Z20 65)⟩,⟨(R u79 Z743 79),(R (R Z4237 u20 20) u84 84),Z7627,(R u79 Z743 79)⟩,⟨Z1787,Z5130,Z1787,Z1787⟩,⟨(R u49 Z2610 49),Z6039,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3663,(R Z6980 u118 118),(R (R Z191 u76 76) u84 84)⟩,⟨Z1049,Z4504,(R Z7809 u44 44),Z1049⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5245 u20 20) u84 84),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z2840 127),(R Z6215 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3862,Z7139,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1264,(R (R Z4771 u20 20) u84 84),Z1264,Z1264⟩,⟨Z2230,(R Z5390 u106 106),Z2230,Z2230⟩,⟨Z3071,(R Z6488 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z588 u44 44),(R Z4108 u76 76),Z7280,(R Z588 u44 44)⟩,⟨(R u96 Z1433 96),(R Z4942 u76 76),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5828,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6680 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R Z6851 u44 44),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),Z4258,(R Z7673 u44 44),(R u15 Z767 15)⟩,⟨Z1821,Z5186,Z1821,Z1821⟩,⟨(R Z2669 u20 20),(R Z6084 u44 44),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z238 65),Z3710,(R Z7028 u44 44),(R u65 Z238 65)⟩,⟨Z1083,Z4632,Z1083,Z1083⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R Z5276 u20 20) u84 84),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6272,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,Z7180,(R u65 Z447 65)⟩,⟨Z1296,Z4814,Z1296,Z1296⟩,⟨(R (R Z2294 u76 76) u106 106),Z5471,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u122 Z3112 122),(R (R Z6528 u94 94) u118 118),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4152,(R (R Z7348 u44 44) u94 94),(R u79 Z656 79)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z4985 u76 76),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u104 Z2497 104),Z5863,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3292 127),(R Z6726 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,(R Z6890 u94 94),(R u65 Z69 65)⟩,⟨(R Z885 u20 20),Z4352,(R Z7709 u94 94),(R Z885 u20 20)⟩,⟨(R u104 Z1855 104),(R (R Z5205 u20 20) u84 84),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2698 u84 84),(R Z6125 u94 94),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u102 Z291 102),Z3758,(R Z7057 u94 94),(R u102 Z291 102)⟩,⟨Z1142,Z4688,Z1142,Z1142⟩,⟨Z2099,(R (R Z5301 u20 20) u84 84),Z2099,Z2099⟩,⟨(R u113 Z2958 113),Z6335,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z482,Z4000,(R Z7222 u44 44),Z482⟩,⟨(R u122 Z1334 122),(R Z4888 u106 106),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2342,Z5577,Z2342,Z2342⟩,⟨(R u127 Z3154 127),Z6572,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,(R (R Z4191 u20 20) u84 84),(R Z7435 u94 94),Z693⟩,⟨(R Z1526 u32 32),(R Z5044 u76 76),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2527 113),Z5960,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,Z6754,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R Z6930 u118 118),(R u65 Z128 65)⟩,⟨(R Z939 u20 20),(R Z4444 u106 106),Z7756,(R Z939 u20 20)⟩,⟨(R Z1896 u38 38),(R (R Z5223 u20 20) u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2766,Z6160,Z2766,Z2766⟩⟩,⟨⟨(R u79 Z346 79),Z3813,Z7114,(R u79 Z346 79)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z4743 u76 76),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R Z2158 u44 44),(R Z5333 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3023 63),Z6440,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4055 u20 20) u76 76) u84 84),(R Z7245 u94 94),(R u15 Z519 15)⟩,⟨Z1382,(R Z4920 u76 76),Z1382,Z1382⟩,⟨(R Z2369 u38 38),Z5762,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3203 u58 58),Z6616,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4213 u20 20) u84 84),(R Z7567 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5070 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),Z5999,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,(R Z6791 u118 118),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R Z6833 u94 94),(R u65 Z24 65)⟩,⟨(R u79 Z748 79),(R (R Z4241 u20 20) u84 84),(R Z7640 u94 94),(R u79 Z748 79)⟩,⟨Z1796,Z5155,Z1796,Z1796⟩,⟨(R u113 Z2624 113),Z6052,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3670,(R Z6989 u94 94),(R u1 Z199 1)⟩,⟨Z1057,Z4560,(R (R Z7835 u44 44) u118 118),Z1057⟩,⟨(R Z2001 u40 40),(R (R Z5253 u20 20) u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),Z6223,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3873,(R Z7158 u44 44),(R u1 Z408 1)⟩,⟨Z1280,(R (R (R Z4777 u20 20) u84 84) u106 106),Z1280,Z1280⟩,⟨Z2238,(R Z5400 u106 106),Z2238,Z2238⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z6500 u94 94),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨Z618,(R (R Z4121 u20 20) u84 84),Z7287,Z618⟩,⟨Z1455,(R Z4948 u76 76),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5839 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),Z6692,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R Z6869 u44 44),(R u1 Z41 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4276,(R (R Z7680 u44 44) u118 118),(R u96 (R u79 Z792 79) 96)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5191,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2673 u20 20),Z6092,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z249,Z3721,(R Z7034 u118 118),Z249⟩,⟨Z1093,(R Z4652 u106 106),Z1093,Z1093⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z5289 u20 20) u84 84),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2912,Z6280,Z2912,Z2912⟩⟩,⟨⟨Z455,Z3954,Z7190,Z455⟩,⟨Z1305,Z4820,Z1305,Z1305⟩,⟨Z2303,Z5486,Z2303,Z2303⟩,⟨Z3122,Z6540,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z660 79),(R Z4164 u106 106),(R Z7365 u44 44),(R u79 Z660 79)⟩,⟨Z1506,(R Z5019 u76 76),Z1506,Z1506⟩,⟨(R u49 Z2510 49),Z5870,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3296 127),Z6731,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z88,Z3578,Z6901,Z88⟩,⟨Z889,Z4374,(R (R Z7724 u44 44) u94 94),Z889⟩,⟨Z1859,(R (R Z5209 u20 20) u84 84),Z1859,Z1859⟩,⟨(R u49 Z2706 49),Z6132,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3762,Z7072,(R u15 Z302 15)⟩,⟨(R u88 Z1158 88),Z4700,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2108,(R (R Z5306 u20 20) u84 84),Z2108,Z2108⟩,⟨(R u122 Z3002 122),Z6404,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z491,Z4012,Z7229,Z491⟩,⟨Z1355,Z4900,Z1355,Z1355⟩,⟨Z2347,Z5628,Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R Z6584 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,(R (R Z4197 u20 20) u84 84),(R (R Z7442 u94 94) u118 118),Z697⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5053 u76 76),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2531 113),Z5968,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,Z6760,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z6937,Z141⟩,⟨Z961,Z4456,Z7763,Z961⟩,⟨Z1911,(R (R Z5229 u20 20) u84 84),Z1911,Z1911⟩,⟨(R Z2777 u38 38),Z6176,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z364,Z3826,(R Z7119 u94 94),Z364⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z4748 u76 76),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2203,(R Z5345 u106 106),Z2203,Z2203⟩,⟨(R u63 Z3031 63),Z6456,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4067 u76 76),(R Z7252 u44 44),(R u79 Z551 79)⟩,⟨(R Z1392 u95 95),(R (R (R Z4924 u20 20) u76 76) u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u102 Z2376 102),(R Z5769 u106 106),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3232 63),(R Z6624 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4222 u20 20) u84 84),(R (R Z7586 u94 94) u118 118),(R u15 Z728 15)⟩,⟨(R Z1734 u38 38),Z5076,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2551 49),(R Z6011 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3415,Z6812,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3433,Z6819,(R u1 Z7 1)⟩,⟨(R u15 Z734 15),(R (R (R Z4228 u20 20) u84 84) u106 106),Z7602,(R u15 Z734 15)⟩,⟨(R u102 Z1751 102),Z5105,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6020,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨Z159,Z3645,Z6961,Z159⟩,⟨(R Z967 u84 84),Z4476,Z7784,(R Z967 u84 84)⟩,⟨(R u102 Z1955 102),(R (R Z5234 u20 20) u84 84),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2811 63),Z6196,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3831,(R (R Z7126 u94 94) u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1248,(R Z4761 u106 106),Z1248,Z1248⟩,⟨(R Z2214 u44 44),(R Z5375 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),(R Z6473 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z567,(R Z4091 u76 76),(R Z7260 u44 44),Z567⟩,⟨Z1404,(R (R (R Z4931 u20 20) u76 76) u84 84),Z1404,Z1404⟩,⟨Z2384,Z5786,Z2384,Z2384⟩,⟨(R u63 Z3237 63),Z6663,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,Z6842,(R u65 Z29 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4246 u20 20) u84 84),Z7648,(R (R u79 Z757 79) u95 95)⟩,⟨Z1811,(R Z5173 u106 106),Z1811,Z1811⟩,⟨(R u113 Z2636 113),Z6064,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3697,Z6997,(R u1 Z213 1)⟩,⟨Z1071,Z4574,(R (R Z7846 u44 44) u118 118),Z1071⟩,⟨Z2029,(R (R Z5269 u20 20) u84 84),Z2029,Z2029⟩,⟨Z2870,Z6248,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z424 1),Z3878,Z7167,(R u1 Z424 1)⟩,⟨Z1287,(R (R Z4782 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2276,Z5411,Z2276,Z2276⟩,⟨(R u122 Z3100 122),(R (R Z6515 u44 44) u94 94),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u15 Z630 15),Z4128,(R Z7305 u118 118),(R u15 Z630 15)⟩,⟨Z1473,(R Z4958 u76 76),Z1473,Z1473⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5847 u106 106),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),Z6713,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,(R (R Z6876 u44 44) u118 118),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4300,(R (R Z7692 u44 44) u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1848,(R (R Z5196 u20 20) u84 84),Z1848,Z1848⟩,⟨Z2685,Z6107,Z2685,Z2685⟩⟩,⟨⟨(R Z271 u38 38),Z3739,Z7043,(R Z271 u38 38)⟩,⟨(R u88 Z1103 88),(R Z4660 u106 106),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2083,(R (R (R Z5294 u20 20) u84 84) u106 106),Z2083,Z2083⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6308 u94 94),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z471,(R (R Z3981 u20 20) u84 84),Z7198,Z471⟩,⟨(R u122 Z1318 122),Z4841,(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2319,Z5560,Z2319,Z2319⟩,⟨(R u63 Z3136 63),Z6555,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z680,Z4176,(R Z7423 u94 94),Z680⟩,⟨Z1517,(R Z5033 u76 76),Z1517,Z1517⟩,⟨(R u49 Z2516 49),Z5918,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3318,Z6742,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,Z6908,(R u1 Z104 1)⟩,⟨(R Z913 u84 84),Z4410,Z7733,(R Z913 u84 84)⟩,⟨Z1864,(R (R Z5216 u20 20) u84 84),Z1864,Z1864⟩,⟨(R u113 Z2743 113),Z6147,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3769,Z7104,(R u15 Z318 15)⟩,⟨Z1171,Z4724,Z1171,Z1171⟩,⟨(R Z2133 u106 106),(R (R Z5311 u20 20) u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u122 Z3013 122),Z6416,(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4036,(R Z7236 u118 118),(R (R Z509 u76 76) u106 106)⟩,⟨Z1367,(R Z4907 u76 76),Z1367,Z1367⟩,⟨Z2354,(R Z5692 u106 106),Z2354,Z2354⟩,⟨Z3191,(R Z6595 u118 118),Z3191,Z3191⟩⟩,⟨⟨Z710,(R (R Z4202 u20 20) u84 84),(R Z7451 u118 118),Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5061 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R Z5985 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3372,Z6781,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R Z6824 u44 44),(R u1 Z12 1)⟩,⟨(R u15 Z739 15),(R (R Z4232 u20 20) u84 84),(R Z7623 u44 44),(R u15 Z739 15)⟩,⟨Z1782,Z5112,Z1782,Z1782⟩,⟨(R u49 Z2597 49),Z6032,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3652,(R Z6977 u44 44),(R (R Z188 u76 76) u84 84)⟩,⟨Z1038,Z4498,Z7791,Z1038⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5242 u20 20) u84 84),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z2826 63),Z6204,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3859,Z7133,(R u88 Z391 88)⟩,⟨Z1260,(R (R Z4768 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2223,Z5379,Z2223,Z2223⟩,⟨(R u127 Z3062 127),Z6480,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z577,(R Z4098 u76 76),(R Z7267 u44 44),Z577⟩,⟨(R u96 Z1421 96),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u102 Z2394 102),(R Z5822 u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3244 63),(R Z6675 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R Z6846 u118 118),(R u65 Z34 65)⟩,⟨(R u15 Z762 15),(R (R Z4250 u20 20) u84 84),(R Z7655 u44 44),(R u15 Z762 15)⟩,⟨Z1815,(R Z5177 u106 106),Z1815,Z1815⟩,⟨Z2653,Z6079,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z227 65),Z3704,(R Z7007 u118 118),(R u65 Z227 65)⟩,⟨Z1076,Z4588,Z1076,Z1076⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z5273 u20 20) u84 84),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6260,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3882,Z7176,(R u65 Z440 65)⟩,⟨Z1291,(R Z4792 u106 106),Z1291,Z1291⟩,⟨(R (R Z2291 u76 76) u106 106),Z5446,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u122 Z3109 122),(R Z6521 u94 94),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4142,(R Z7341 u118 118),(R u79 Z646 79)⟩,⟨Z1493,(R Z4975 u76 76),Z1493,Z1493⟩,⟨(R (R Z2479 u40 40) u44 44),Z5853,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3270 63),(R Z6720 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3555,Z6884,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4340,(R (R Z7700 u44 44) u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1852,(R (R Z5202 u20 20) u84 84),Z1852,Z1852⟩,⟨(R Z2695 u84 84),Z6119,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z287,Z3747,Z7050,Z287⟩,⟨(R (R Z1127 u94 94) u118 118),Z4676,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2089,(R (R Z5298 u20 20) u84 84),Z2089,Z2089⟩,⟨(R u113 Z2953 113),Z6319,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z478,Z3986,(R Z7216 u94 94),Z478⟩,⟨Z1328,Z4879,Z1328,Z1328⟩,⟨Z2338,(R Z5569 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R Z6563 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z690,Z4188,Z7431,Z690⟩,⟨(R Z1521 u32 32),(R (R Z5041 u76 76) u106 106),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u49 Z2524 49),Z5955,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,Z6749,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3602,(R Z6915 u118 118),(R u65 Z118 65)⟩,⟨Z934,Z4424,(R Z7739 u118 118),Z934⟩,⟨(R Z1892 u38 38),(R (R Z5220 u20 20) u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2755,Z6155,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z340 79),Z3794,Z7110,(R u79 Z340 79)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2143,Z5319,Z2143,Z2143⟩,⟨(R u122 (R Z3017 u106 106) 122),Z6435,(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4052 u76 76),(R Z7242 u94 94),(R u15 Z513 15)⟩,⟨Z1375,(R Z4916 u76 76),Z1375,Z1375⟩,⟨Z2361,Z5704,Z2361,Z2361⟩,⟨(R Z3200 u58 58),(R Z6611 u44 44),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z719,(R (R Z4206 u20 20) u84 84),Z7483,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5067 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z5992,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,(R Z6788 u44 44),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R Z6829 u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z744 79),(R (R Z4238 u20 20) u84 84),(R Z7633 u94 94),(R u79 Z744 79)⟩,⟨Z1788,Z5137,Z1788,Z1788⟩,⟨(R u113 Z2621 113),Z6040,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3665,(R Z6982 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1051,Z4508,(R Z7813 u118 118),Z1051⟩,⟨Z1977,(R (R Z5246 u20 20) u84 84),Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R Z6216 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u104 Z397 104),Z3863,Z7141,(R u104 Z397 104)⟩,⟨Z1265,(R (R Z4772 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2231,(R Z5397 u106 106),Z2231,Z2231⟩,⟨Z3080,(R Z6495 u94 94),Z3080,Z3080⟩⟩,⟨⟨(R Z589 u44 44),(R Z4110 u76 76),(R Z7283 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z4944 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5831,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z6683 u44 44) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,Z6852,(R u1 Z38 1)⟩,⟨(R u79 Z786 79),Z4260,Z7674,(R u79 Z786 79)⟩,⟨Z1822,Z5187,Z1822,Z1822⟩,⟨(R Z2670 u20 20),Z6087,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,(R (R Z7029 u44 44) u118 118),(R u65 Z239 65)⟩,⟨Z1084,Z4636,Z1084,Z1084⟩,⟨(R u104 (R u102 Z2068 102) 104),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u88 Z2903 88),(R Z6275 u44 44),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3886,Z7182,(R u65 Z449 65)⟩,⟨Z1299,Z4816,Z1299,Z1299⟩,⟨Z2295,(R Z5481 u106 106),Z2295,Z2295⟩,⟨(R u122 Z3113 122),Z6535,(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4160,(R Z7350 u94 94),(R u79 Z657 79)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z4994 u76 76),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u104 Z2498 104),Z5864,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3293 127),Z6727,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,Z6891,(R u65 Z70 65)⟩,⟨(R Z886 u20 20),Z4356,(R (R Z7718 u44 44) u94 94),(R Z886 u20 20)⟩,⟨(R u104 Z1856 104),(R (R Z5206 u20 20) u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2699 u84 84),(R Z6127 u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u102 Z293 102),Z3759,Z7064,(R u102 Z293 102)⟩,⟨(R Z1153 u24 24),Z4692,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2104,(R (R Z5303 u20 20) u84 84),Z2104,Z2104⟩,⟨(R u122 Z2992 122),Z6336,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z483,Z4002,Z7224,Z483⟩,⟨(R Z1335 u94 94),Z4894,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2343,Z5580,Z2343,Z2343⟩,⟨(R u127 Z3162 127),Z6579,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,(R (R Z4192 u20 20) u84 84),(R (R Z7439 u44 44) u94 94),Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5047 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),Z5963,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,Z6755,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,Z6934,(R u65 Z129 65)⟩,⟨(R Z940 u20 20),Z4448,(R Z7759 u44 44),(R Z940 u20 20)⟩,⟨Z1897,(R (R Z5225 u20 20) u84 84),Z1897,Z1897⟩,⟨Z2768,(R Z6163 u118 118),Z2768,Z2768⟩⟩,⟨⟨Z349,Z3814,Z7115,Z349⟩,⟨(R u96 (R u88 Z1223 88) 96),(R (R Z4744 u76 76) u106 106),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨(R (R Z2159 u44 44) u58 58),Z5335,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u63 Z3024 63),(R Z6444 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4056 u20 20) u76 76) u84 84),(R (R Z7246 u94 94) u118 118),(R u15 Z524 15)⟩,⟨(R Z1388 u95 95),(R (R (R Z4921 u20 20) u76 76) u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2370 u38 38),Z5763,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u122 Z3209 122),Z6619,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4214 u20 20) u84 84),(R Z7573 u44 44),(R Z723 u94 94)⟩,⟨Z1712,(R (R Z5071 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2545 49),Z6000,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,Z6806,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R (R Z6834 u44 44) u94 94),(R u65 Z25 65)⟩,⟨(R u79 Z750 79),(R (R Z4242 u20 20) u84 84),(R (R Z7641 u94 94) u118 118),(R u79 Z750 79)⟩,⟨Z1797,(R Z5165 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2632 113),Z6056,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3680,(R (R Z6990 u94 94) u118 118),(R u1 Z200 1)⟩,⟨Z1058,(R Z4562 u106 106),Z7837,Z1058⟩,⟨(R Z2002 u40 40),(R (R Z5254 u20 20) u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),Z6224,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3874,Z7159,(R u1 Z411 1)⟩,⟨Z1282,(R (R Z4778 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2240,(R Z5401 u106 106),Z2240,Z2240⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z6503 u94 94),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4122 u20 20) u84 84),(R Z7288 u118 118),(R u15 Z619 15)⟩,⟨Z1464,(R Z4949 u76 76),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5842 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6695 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,Z6870,(R u1 Z42 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4284,(R Z7683 u118 118),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5192,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2678,(R Z6095 u118 118),Z2678,Z2678⟩⟩,⟨⟨Z258,Z3722,Z7038,Z258⟩,⟨Z1094,(R Z4653 u106 106),Z1094,Z1094⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5290 u20 20) u84 84),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u49 Z2927 49),Z6283,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z459,Z3966,(R Z7191 u94 94),Z459⟩,⟨(R Z1311 u58 58),Z4821,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2304,Z5546,Z2304,Z2304⟩,⟨Z3124,Z6547,Z3124,Z3124⟩⟩,⟨⟨Z669,Z4168,(R Z7388 u44 44),Z669⟩,⟨Z1507,(R (R Z5029 u76 76) u106 106),Z1507,Z1507⟩,⟨(R u49 Z2511 49),Z5871,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z6736,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3579,Z6902,(R u1 Z90 1)⟩,⟨Z907,Z4392,(R (R (R Z7725 u44 44) u94 94) u118 118),Z907⟩,⟨Z1860,(R (R Z5210 u20 20) u84 84),Z1860,Z1860⟩,⟨(R u49 Z2707 49),Z6135,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3763,(R Z7080 u118 118),(R u15 Z305 15)⟩,⟨(R u88 Z1159 88),Z4704,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2109,(R (R Z5307 u20 20) u84 84),Z2109,Z2109⟩,⟨(R u122 Z3004 122),(R Z6408 u94 94),(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨Z502,Z4020,Z7232,Z502⟩,⟨Z1356,Z4902,Z1356,Z1356⟩,⟨Z2348,Z5670,Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z6587,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,(R (R Z4198 u20 20) u84 84),Z7444,Z702⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5057 u20 20) u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2532 113),Z5979,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3353,Z6761,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z146,Z3639,(R Z6941 u44 44),Z146⟩,⟨Z962,Z4458,(R Z7764 u118 118),Z962⟩,⟨Z1923,(R (R Z5230 u20 20) u84 84),Z1923,Z1923⟩,⟨(R Z2778 u38 38),Z6184,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z374 u24 24),Z3827,(R Z7120 u94 94),(R Z374 u24 24)⟩,⟨Z1235,(R (R Z4751 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2204,Z5346,Z2204,Z2204⟩,⟨(R u63 Z3037 63),Z6459,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4072 u76 76),Z7253,(R u79 Z555 79)⟩,⟨(R Z1393 u95 95),(R (R (R Z4925 u20 20) u76 76) u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2377,(R Z5770 u106 106),Z2377,Z2377⟩,⟨(R u63 Z3233 63),(R Z6655 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4224 u20 20) u84 84),Z7591,(R u15 Z730 15)⟩,⟨(R Z1735 u38 38),(R Z5081 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z6012 u44 44),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3417,(R Z6813 u44 44),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3434,Z6820,(R u1 Z8 1)⟩,⟨(R u15 Z735 15),(R (R Z4229 u20 20) u84 84),(R Z7618 u44 44),(R u15 Z735 15)⟩,⟨(R Z1762 u106 106),(R Z5108 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2577 113),(R Z6023 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3647,(R Z6966 u44 44),(R Z164 u20 20)⟩,⟨Z969,(R Z4488 u106 106),(R Z7785 u118 118),Z969⟩,⟨(R u102 Z1957 102),(R (R Z5237 u20 20) u84 84),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2814 63),Z6199,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3832,Z7128,(R (R Z379 u24 24) u40 40)⟩,⟨Z1254,Z4762,Z1254,Z1254⟩,⟨Z2217,Z5376,Z2217,Z2217⟩,⟨(R u127 Z3056 127),(R Z6475 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z568,(R Z4092 u76 76),Z7261,Z568⟩,⟨Z1410,(R (R (R Z4932 u20 20) u76 76) u84 84),Z1410,Z1410⟩,⟨(R u102 Z2388 102),Z5788,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3238 63),Z6664,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R Z6843 u44 44),(R u65 Z30 65)⟩,⟨Z758,(R (R Z4247 u20 20) u84 84),Z7649,Z758⟩,⟨Z1812,(R Z5174 u106 106),Z1812,Z1812⟩,⟨Z2645,Z6067,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z221 65),Z3699,Z6998,(R u65 Z221 65)⟩,⟨Z1072,Z4576,(R Z7849 u118 118),Z1072⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R (R Z5270 u20 20) u84 84) u106 106),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R Z2880 u40 40),(R Z6252 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z426 1),Z3879,(R Z7168 u118 118),(R u1 Z426 1)⟩,⟨Z1288,(R (R Z4783 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2285,Z5414,Z2285,Z2285⟩,⟨(R u122 Z3101 122),(R (R Z6516 u44 44) u94 94),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u15 Z633 15),Z4132,(R Z7321 u94 94),(R u15 Z633 15)⟩,⟨Z1490,(R Z4963 u76 76),Z1490,Z1490⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5848 u106 106),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3266 63),Z6714,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,Z6878,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4304,(R Z7693 u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1849 104),(R (R Z5198 u20 20) u84 84),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2687,Z6108,Z2687,Z2687⟩⟩,⟨⟨(R Z272 u38 38),Z3742,Z7047,(R Z272 u38 38)⟩,⟨(R u88 Z1105 88),(R Z4664 u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2084,(R (R (R Z5295 u20 20) u84 84) u106 106),Z2084,Z2084⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6311,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z472,(R (R Z3982 u20 20) u84 84),Z7199,Z472⟩,⟨Z1322,Z4848,Z1322,Z1322⟩,⟨Z2326,Z5562,Z2326,Z2326⟩,⟨(R u63 Z3137 63),Z6556,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z682,Z4178,Z7424,Z682⟩,⟨Z1518,(R (R Z5036 u76 76) u106 106),Z1518,Z1518⟩,⟨(R u49 Z2517 49),(R Z5934 u44 44),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3319,(R Z6743 u44 44),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R Z6912 u44 44),(R u65 Z115 65)⟩,⟨(R Z914 u84 84),Z4412,(R Z7736 u44 44),(R Z914 u84 84)⟩,⟨Z1868,(R (R Z5217 u20 20) u84 84),Z1868,Z1868⟩,⟨(R u113 Z2744 113),Z6148,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,(R Z7107 u94 94),(R u15 Z320 15)⟩,⟨(R Z1181 u95 95),Z4728,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2134 u106 106),(R (R Z5312 u20 20) u84 84),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u122 (R Z3014 u106 106) 122),Z6428,(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩⟩,⟨⟨(R Z510 u106 106),Z4038,(R Z7238 u94 94),(R Z510 u106 106)⟩,⟨Z1369,(R Z4911 u76 76),Z1369,Z1369⟩,⟨Z2355,Z5698,Z2355,Z2355⟩,⟨Z3197,(R Z6596 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z712,(R (R Z4203 u20 20) u84 84),Z7458,Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5063 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R Z5987 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,(R Z6782 u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,Z6825,(R u1 Z18 1)⟩,⟨(R u15 Z741 15),(R (R Z4234 u20 20) u84 84),(R Z7624 u44 44),(R u15 Z741 15)⟩,⟨Z1783,Z5114,Z1783,Z1783⟩,⟨(R u49 Z2598 49),Z6035,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3654,Z6978,(R Z189 u76 76)⟩,⟨Z1046,Z4500,(R Z7792 u118 118),Z1046⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5243 u20 20) u84 84),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2834 127),Z6211,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u104 Z392 104),Z3860,Z7134,(R u104 Z392 104)⟩,⟨Z1261,(R (R Z4769 u20 20) u84 84),Z1261,Z1261⟩,⟨Z2224,Z5380,Z2224,Z2224⟩,⟨(R u127 Z3063 127),Z6483,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z579,(R Z4100 u76 76),(R Z7278 u44 44),Z579⟩,⟨Z1424,(R (R (R Z4936 u20 20) u76 76) u84 84),Z1424,Z1424⟩,⟨(R Z2397 u106 106),Z5823,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3247 63),(R Z6676 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z35,Z3498,Z6848,Z35⟩,⟨(R u15 Z763 15),(R (R Z4251 u20 20) u84 84),Z7657,(R u15 Z763 15)⟩,⟨Z1817,Z5179,Z1817,Z1817⟩,⟨Z2658,Z6080,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z232 65),Z3706,(R Z7022 u44 44),(R u65 Z232 65)⟩,⟨Z1081,(R Z4624 u106 106),Z1081,Z1081⟩,⟨(R u104 Z2062 104),(R (R Z5274 u20 20) u84 84),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6263,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3883,(R Z7177 u94 94),(R u65 Z441 65)⟩,⟨Z1293,Z4799,Z1293,Z1293⟩,⟨(R (R Z2292 u76 76) u106 106),Z5451,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u122 Z3110 122),(R Z6524 u94 94),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4144,(R Z7343 u94 94),(R u79 Z647 79)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z4976 u76 76),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u104 Z2491 104),Z5856,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3272 63),Z6721,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3557,Z6886,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4344 u106 106),(R Z7702 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1853,(R (R Z5203 u20 20) u84 84),Z1853,Z1853⟩,⟨(R Z2696 u84 84),Z6120,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u102 Z288 102),Z3749,(R Z7051 u118 118),(R u102 Z288 102)⟩,⟨Z1129,Z4680,Z1129,Z1129⟩,⟨Z2090,(R (R Z5299 u20 20) u84 84),Z2090,Z2090⟩,⟨(R u113 Z2955 113),Z6328,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z480,Z3988,Z7217,Z480⟩,⟨(R u122 Z1329 122),(R Z4884 u106 106),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2339,(R Z5571 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3152 127),(R Z6564 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z691,(R (R Z4189 u20 20) u84 84),(R Z7432 u118 118),Z691⟩,⟨(R Z1524 u32 32),(R Z5042 u76 76),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R u113 Z2525 113),Z5956,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,Z6752,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3604,(R Z6921 u94 94),(R u65 Z126 65)⟩,⟨Z935,Z4432,(R Z7743 u44 44),Z935⟩,⟨(R Z1893 u38 38),(R (R Z5221 u20 20) u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2757,Z6156,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z341 79),Z3799,Z7112,(R u79 Z341 79)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z4736 u76 76),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2145,Z5327,Z2145,Z2145⟩,⟨Z3018,Z6436,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4053 u20 20) u76 76) u84 84),(R (R Z7243 u44 44) u94 94),(R u15 Z517 15)⟩,⟨Z1376,(R Z4917 u76 76),Z1376,Z1376⟩,⟨Z2364,Z5706,Z2364,Z2364⟩,⟨Z3201,(R Z6612 u44 44),Z3201,Z3201⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4207 u20 20) u84 84),(R Z7484 u118 118),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5068 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z5995,Z2541,Z2541⟩,⟨Z3393,Z6789,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R Z6830 u94 94),(R u65 Z22 65)⟩,⟨(R u79 Z746 79),(R (R Z4239 u20 20) u84 84),(R (R Z7638 u44 44) u94 94),(R u79 Z746 79)⟩,⟨Z1789,Z5149,Z1789,Z1789⟩,⟨(R u113 Z2622 113),Z6044,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3666,(R (R Z6987 u44 44) u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1052,Z4510,(R Z7833 u44 44),Z1052⟩,⟨Z1989,(R (R Z5248 u20 20) u84 84),Z1989,Z1989⟩,⟨(R u127 Z2847 127),Z6219,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3866,Z7142,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1267,(R (R Z4774 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2236,(R Z5398 u106 106),Z2236,Z2236⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z6496 u94 94),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4112 u76 76),(R Z7284 u44 44),(R Z590 u44 44)⟩,⟨Z1447,(R (R Z4945 u76 76) u106 106),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5834,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z6684 u44 44) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R Z6854 u118 118),(R u1 Z39 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4266,(R Z7678 u44 44),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1828,Z5188,Z1828,Z1828⟩,⟨(R Z2671 u20 20),Z6088,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z244,Z3718,Z7031,Z244⟩,⟨Z1085,Z4640,Z1085,Z1085⟩,⟨(R u104 (R u102 Z2069 102) 104),(R (R Z5287 u20 20) u84 84),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6276 u44 44),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3907 u20 20) u84 84),(R Z7183 u44 44),(R u65 Z450 65)⟩,⟨Z1300,Z4818,Z1300,Z1300⟩,⟨Z2300,Z5482,Z2300,Z2300⟩,⟨Z3116,Z6536,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z658 79),(R Z4161 u106 106),(R (R Z7351 u94 94) u118 118),(R u79 Z658 79)⟩,⟨(R Z1499 u95 95),(R (R Z5014 u76 76) u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2503,Z5865,Z2503,Z2503⟩,⟨(R u127 (R u96 Z3294 96) 127),Z6728,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R Z6896 u44 44),(R u65 Z71 65)⟩,⟨(R Z887 u20 20),Z4364,(R Z7720 u94 94),(R Z887 u20 20)⟩,⟨(R u104 Z1857 104),(R (R Z5207 u20 20) u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2700,(R Z6128 u94 94),Z2700,Z2700⟩⟩,⟨⟨Z294,Z3760,Z7070,Z294⟩,⟨(R Z1154 u24 24),Z4694,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2105,(R (R Z5304 u20 20) u84 84),Z2105,Z2105⟩,⟨(R u122 Z2995 122),Z6340,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨Z484,Z4004,(R Z7227 u94 94),Z484⟩,⟨Z1341,Z4897,Z1341,Z1341⟩,⟨Z2344,Z5583,Z2344,Z2344⟩,⟨(R u127 Z3163 127),Z6580,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,(R (R Z4194 u20 20) u84 84),(R Z7440 u94 94),Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5050 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),Z5964,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,Z6758,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R Z6935 u94 94),(R u65 Z130 65)⟩,⟨(R Z941 u20 20),Z4452,(R Z7760 u44 44),(R Z941 u20 20)⟩,⟨(R u102 Z1899 102),(R (R Z5227 u20 20) u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2774 u38 38),(R Z6164 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z353,Z3817,(R Z7116 u118 118),Z353⟩,⟨(R u88 Z1224 88),(R Z4745 u76 76),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R (R Z2162 u44 44) u58 58),Z5336,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u63 Z3025 63),(R Z6452 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4060 u76 76),Z7248,(R u15 Z531 15)⟩,⟨(R Z1389 u95 95),(R (R (R Z4922 u20 20) u76 76) u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2372 u38 38),Z5764,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u122 Z3215 122),Z6620,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4215 u20 20) u84 84),(R (R Z7583 u44 44) u94 94),(R u15 Z726 15)⟩,⟨Z1726,(R (R Z5072 u20 20) u84 84),Z1726,Z1726⟩,⟨(R u49 Z2547 49),Z6007,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3399,(R Z6807 u94 94),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R Z6835 u94 94),(R u65 Z26 65)⟩,⟨(R u79 Z751 79),(R (R Z4243 u20 20) u84 84),Z7643,(R u79 Z751 79)⟩,⟨Z1799,Z5167,Z1799,Z1799⟩,⟨(R u113 Z2633 113),(R Z6059 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3684,Z6992,(R u1 Z201 1)⟩,⟨Z1063,(R Z4564 u106 106),(R Z7840 u118 118),Z1063⟩,⟨(R u104 Z2004 104),(R (R Z5255 u20 20) u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2855,(R Z6227 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z3875,Z7160,(R u1 Z414 1)⟩,⟨Z1283,(R (R Z4779 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2241,(R Z5402 u106 106),Z2241,Z2241⟩,⟨(R Z3096 u44 44),(R Z6504 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4123 u20 20) u84 84),(R Z7290 u118 118),(R u15 Z620 15)⟩,⟨Z1465,(R Z4951 u76 76),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5843 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6696 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,Z6871,(R u1 Z43 1)⟩,⟨Z811,(R Z4285 u106 106),(R Z7685 u118 118),Z811⟩,⟨(R u104 Z1845 104),(R (R Z5193 u20 20) u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2679,(R Z6096 u118 118),Z2679,Z2679⟩⟩,⟨⟨Z261,Z3724,Z7040,Z261⟩,⟨Z1095,(R Z4654 u106 106),Z1095,Z1095⟩,⟨(R u104 Z2074 104),(R (R Z5291 u20 20) u84 84),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u49 Z2929 49),(R Z6287 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z460,(R Z3976 u76 76),Z7192,Z460⟩,⟨(R Z1313 u58 58),Z4822,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2312,Z5547,Z2312,Z2312⟩,⟨(R u63 Z3125 63),Z6548,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z671,Z4170,(R Z7389 u44 44),Z671⟩,⟨Z1508,(R Z5030 u76 76),Z1508,Z1508⟩,⟨(R u49 Z2512 49),Z5872,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z6737 u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3585,Z6905,(R u1 Z91 1)⟩,⟨Z908,Z4401,(R Z7727 u94 94),Z908⟩,⟨(R u104 Z1861 104),(R (R Z5212 u20 20) u84 84),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2719 49),Z6136,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3764,Z7097,(R u15 Z308 15)⟩,⟨(R u88 Z1161 88),Z4712,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2122,(R (R Z5308 u20 20) u84 84),Z2122,Z2122⟩,⟨(R u122 Z3006 122),Z6411,(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4024 u106 106),(R Z7233 u44 44),(R Z506 u76 76)⟩,⟨Z1357,(R (R (R Z4904 u20 20) u76 76) u84 84),Z1357,Z1357⟩,⟨Z2349,Z5683,Z2349,Z2349⟩,⟨Z3175,Z6588,Z3175,Z3175⟩⟩,⟨⟨Z704,(R (R Z4199 u20 20) u84 84),(R Z7448 u44 44),Z704⟩,⟨(R u96 (R u88 Z1652 88) 96),(R (R Z5058 u20 20) u84 84),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u113 Z2533 113),Z5980,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3355,(R Z6762 u118 118),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z148,Z3641,Z6942,Z148⟩,⟨(R Z964 u84 84),Z4460,(R Z7766 u118 118),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5231 u20 20) u84 84),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2779 u38 38),Z6188,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z375 u40 40),Z3828,(R (R Z7123 u44 44) u94 94),(R Z375 u40 40)⟩,⟨Z1236,Z4753,Z1236,Z1236⟩,⟨Z2205,Z5353,Z2205,Z2205⟩,⟨(R u127 Z3045 127),Z6460,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4076 u76 76),Z7254,(R u79 Z556 79)⟩,⟨Z1394,(R (R (R Z4927 u20 20) u76 76) u84 84),Z1394,Z1394⟩,⟨Z2378,Z5775,Z2378,Z2378⟩,⟨(R u63 Z3234 63),(R Z6656 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4225 u20 20) u84 84) u106 106),(R Z7592 u44 44),(R u15 Z731 15)⟩,⟨Z1736,Z5083,Z1736,Z1736⟩,⟨(R u113 Z2570 113),Z6015,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3418,Z6814,Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38428 ok38428)
