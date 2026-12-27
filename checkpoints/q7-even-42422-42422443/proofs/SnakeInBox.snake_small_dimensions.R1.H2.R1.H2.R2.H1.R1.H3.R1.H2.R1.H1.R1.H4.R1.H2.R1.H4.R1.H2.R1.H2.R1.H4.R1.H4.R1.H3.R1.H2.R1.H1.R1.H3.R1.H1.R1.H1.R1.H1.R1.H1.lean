import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s32008 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117657408552976) (lf 155653) (lf 155653)) (node (lf 57727649128487) (lf 12818186276) (lf 57727649128487) (lf 57727649128487)) (node (lf 1089990970954113170) (lf 6936642381429482881036) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905641205973) (lf 1044943972181000240) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10403029131) (lf 9298113868637915480104) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 120959097602096) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029675162) (lf 9003001976861882023948) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 1044942872669454404) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161207443) (lf 116562057658446) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475176) (lf 1099000917913403462) (lf 136351858475176) (lf 136351858475176)) (node (lf 7315693605) (lf 97859890708516) (lf 7315693605) (lf 7315693605)) (lf 3285391)) (node (node (lf 103914654638221) (lf 945860934235734024) (lf 103914654638221) (lf 103914654638221)) (node (lf 117661570228358) (lf 747672308155727880) (lf 117661570228358) (lf 117661570228358)) (node (lf 139104396091621) (lf 846770192460939306) (lf 139104396091621) (lf 139104396091621)) (lf 3342675))) (node (node (node (lf 1409392645) (lf 6715398554930970476572) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402121) (lf 127558314950692) (lf 128104447402121) (lf 128104447402121)) (node (lf 134705007206611) (lf 6936723446222775697420) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880279) (lf 1099008059235991600) (lf 16577880279) (lf 16577880279))) (node (node (lf 79174300680324) (lf 123156980039726) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288670225) (lf 1098983324385181746) (lf 3288670225) (lf 3288670225)) (node (lf 139103053766869) (lf 828743699055116308) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664527069) (lf 8707854105766852788298) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 116558702747780) (lf 131956025983066) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001260109995) (lf 1062964973599031378) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040927463) (lf 891813885987192868) (lf 16040927463) (lf 16040927463)) (lf 3522841)) (node (node (lf 1288081172219478030) (lf 860290892316508172) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 1477237857751433224) (lf 801715503818473480) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16040943791) (lf 8707709972986590625834) (lf 16040943791) (lf 16040943791)) (lf 3162467))) (node (node (node (lf 2617368583) (lf 136349911810076) (lf 2617368583) (lf 2617368583)) (node (lf 102266259726474) (lf 1062954526560845862) (lf 102266259726474) (lf 102266259726474)) (node (lf 12618104422856248573974) (lf 990868890009862156) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130793) (lf 9002893914660080746552) (lf 16712130793) (lf 16712130793))) (node (node (lf 13892706443) (lf 1785946) (lf 13892706443) (lf 13892706443)) (node (lf 133053390676114) (lf 1004413780195098684) (lf 133053390676114) (lf 133053390676114)) (node (lf 1843423) (lf 7748515297854340235284) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 9003074072938827055186) (lf 2105567) (lf 2105567))) (node (node (lf 153935386148872) (lf 9150666042126304673878) (lf 153935386148872) (lf 153935386148872)) (node (lf 8389107741) (lf 6272523563778688778248) (lf 8389107741) (lf 8389107741)) (node (lf 108807751488355205487820840) (lf 1044942872669356068) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3457325)) (node (node (lf 15100813469) (lf 860278798225293332) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717255) (lf 8560117987306438590472) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837160) (lf 945853783786012720) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3252619))) (node (node (node (lf 335881) (lf 119858042454056) (lf 335881) (lf 335881)) (node (lf 3288637453) (lf 1004423674591936554) (lf 3288637453) (lf 3288637453)) (node (lf 136354475983060) (lf 8560136003903971360780) (lf 136354475983060) (lf 136354475983060)) (node (lf 8389615675) (lf 8707755018878469062716) (lf 8389615675) (lf 8389615675))) (node (node (lf 720655664502898824) (lf 138553498501216) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7010591510958326464662) (lf 1004423676336767044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942187) (lf 91262686642212) (lf 942187) (lf 942187)) (lf 8658034801)) (node (node (lf 51129237069845) (lf 1004393985495842824) (lf 51129237069845) (lf 51129237069845)) (node (lf 175930450837552) (lf 8707529810309797806088) (lf 175930450837552) (lf 175930450837552)) (node (lf 7315742763) (lf 1044956066809085988) (lf 7315742763) (lf 7315742763)) (lf 3408193)) (node (node (lf 100616656707719) (lf 105013293219860) (lf 100616656707719) (lf 100616656707719)) (node (lf 7583965201) (lf 945830694042075144) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 909830483788398640) (lf 16846315731) (lf 16846315731)) (lf 92368640737296)))) (node (node (node (node (lf 1106053) (lf 136349106503696) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 107764957872164) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132995624981) (lf 8707529812508821061644) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863572) (lf 127550328799280) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 13624270987) (lf 1425454) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 129755190755376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332555817045) (lf 765693303332306964) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245805) (lf 9002956971651933814852) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7748434236364146507923) (lf 131955220676686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67624059232307) (lf 1062960575552520266) (lf 67624059232307) (lf 67624059232307)) (node (lf 15906709733) (lf 108856349163556) (lf 15906709733) (lf 15906709733)) (lf 3293453)) (node (node (lf 121506572181645) (lf 1044957718224109576) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436399685) (lf 8117315064743311228936) (lf 5436399685) (lf 5436399685)) (node (lf 138554573168874) (lf 945849385739485226) (lf 138554573168874) (lf 138554573168874)) (lf 3539287))) (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (node (lf 127554691580040) (lf 134155384815652) (lf 127554691580040) (lf 127554691580040)) (node (lf 14832803989) (lf 6936741460621285212172) (lf 14832803989) (lf 14832803989)) (node (lf 16577650871) (lf 990889780731052082) (lf 16577650871) (lf 16577650871))) (node (node (lf 1171471) (lf 1490998) (lf 1171471) (lf 1171471)) (node (lf 63225878470707) (lf 891817741928415288) (lf 63225878470707) (lf 63225878470707)) (node (lf 123709890928797) (lf 81369229557780) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513900345131228) (lf 1098993765584617552) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5838659603) (lf 138553498501216) (lf 5838659603) (lf 5838659603)) (node (lf 9224227824150620029098) (lf 1044957723861254236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911047) (lf 1098979471933243428) (lf 16040911047) (lf 16040911047)) (lf 3440927)) (node (node (lf 1564833) (lf 909832137485139980) (lf 1564833) (lf 1564833)) (node (lf 1486246156383641610) (lf 891787497708060680) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 8855513644349823500462) (lf 8707746001783609655338) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211625))) (node (node (node (lf 11208302727) (lf 8855392004271011168284) (lf 11208302727) (lf 11208302727)) (node (lf 1053944579064422538) (lf 860285396771553322) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16577650887) (lf 6936804511016068513804) (lf 16577650887) (lf 16577650887)) (node (lf 17249018101) (lf 945857082321141816) (lf 17249018101) (lf 17249018101))) (node (node (lf 7600842263877932630150) (lf 2064508) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 1004423675799896124) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843297) (lf 945837291111841812) (lf 1843297) (lf 1843297)) (lf 2056415)) (node (node (lf 6107127819) (lf 9298276037806919712880) (lf 6107127819) (lf 6107127819)) (node (lf 138551150198940) (lf 630578719991365640) (lf 138551150198940) (lf 138551150198940)) (node (lf 136905372803301) (lf 945864778902454308) (lf 136905372803301) (lf 136905372803301)) (lf 3195187)) (node (node (lf 1368103) (lf 105013292957716) (lf 1368103) (lf 1368103)) (node (lf 999912930287337614) (lf 8117414143935113560072) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663525096) (lf 846777889042399280) (lf 140753663525096) (lf 140753663525096)) (lf 3506553))) (node (node (node (lf 79174032212100) (lf 8264961092519480180776) (lf 79174032212100) (lf 79174032212100)) (node (lf 7315267597) (lf 1098983323848310826) (lf 7315267597) (lf 7315267597)) (node (lf 1794139) (lf 7748524300655548481548) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 1044938474622943292) (lf 16980599019) (lf 16980599019))) (node (node (lf 87970662170760) (lf 131953610063926) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653868811560468630) (lf 1062972120760156228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 990883183660941348) (lf 1990885) (lf 1990885)) (lf 1056881)) (node (node (lf 51131384569869) (lf 122604673695752) (lf 51131384569869) (lf 51131384569869)) (node (lf 15302557893) (lf 74770012209160) (lf 15302557893) (lf 15302557893)) (node (lf 15906726091) (lf 828753594659766310) (lf 15906726091) (lf 15906726091)) (lf 3522881)) (node (node (lf 819750800968704134) (lf 990896931314827284) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12470512451469814947858) (lf 1098953083654373384) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 2007157) (lf 1044938474622779440) (lf 2007157) (lf 2007157)) (lf 8855193839290336739344)))) (node (node (node (node (lf 1204359) (lf 8855401004873196158992) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 111063492804644) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327672045637) (lf 846753699786424332) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 1044950569250865200) (lf 2023543) (lf 2023543))) (node (node (lf 7453250302387237781643) (lf 138550143057966) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719401) (lf 1004410480989077554) (lf 3288719401) (lf 3288719401)) (node (lf 68725718605853) (lf 882786895388770324) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 9003056050843736145988) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10182981046450943836164) (lf 119860995244116) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104750433446215706) (lf 122610311200848) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15906676933) (lf 120952453464100) (lf 15906676933) (lf 15906676933)) (lf 3490065)) (node (node (lf 8117288054694580748428) (lf 860268902083624972) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5436399625) (lf 6936741458422261956616) (lf 5436399625) (lf 5436399625)) (node (lf 7584211023) (lf 1098971775351783466) (lf 7584211023) (lf 7584211023)) (lf 3277149))) (node (node (node (lf 13221568645) (lf 102265050841116) (lf 13221568645) (lf 13221568645)) (node (lf 3959808043) (lf 860288695038050342) (lf 3959808043) (lf 3959808043)) (node (lf 134705007206597) (lf 8560054939110678544396) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077753) (lf 846777890384609336) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301723147) (lf 138550679928886) (lf 5301723147) (lf 5301723147)) (node (lf 1378164162030886930) (lf 990896933730746424) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1008927827197329564) (lf 1062930883168043028) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9335178535360133824700) (lf 1062977062656868432) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282159239) (lf 9298122896727891165262) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 1062977068226936936) (lf 1548349) (lf 1548349)) (node (lf 15503777959) (lf 103359462211620) (lf 15503777959) (lf 15503777959)) (lf 3195173)) (node (node (lf 1564827) (lf 1004423672578670604) (lf 1564827) (lf 1564827)) (node (lf 129206509461643) (lf 1044909887320358920) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722499121) (lf 990885382684540970) (lf 62129722499121) (lf 62129722499121)) (lf 3457393))) (node (node (node (lf 11208417415) (lf 95668786282536) (lf 11208417415) (lf 11208417415)) (node (lf 7315267627) (lf 1004410480452206634) (lf 7315267627) (lf 7315267627)) (node (lf 135804116066455) (lf 8117396131735627300876) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114361) (lf 1098979471933440056) (lf 16712114361) (lf 16712114361))) (node (node (lf 44533509398541) (lf 131955220676686) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107957911) (lf 891820491177246788) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585337444088922192) (lf 8117513229723985657876) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 2023615)) (node (node (lf 12550643867) (lf 127556167467103) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 9002641686692668473352) (lf 1564859) (lf 1564859)) (node (lf 1117024664621465828) (lf 1062960569982205988) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359031)) (node (node (lf 30239724199943) (lf 860288693830090772) (lf 30239724199943) (lf 30239724199943)) (node (lf 6510223439) (lf 7305793433487435923464) (lf 6510223439) (lf 6510223439)) (node (lf 8255332403) (lf 101160438923312) (lf 8255332403) (lf 8255332403)) (lf 3391869))) (node (node (node (lf 92368641532036) (lf 119858042454056) (lf 92368641532036) (lf 92368641532036)) (node (lf 7315365901) (lf 105015977410608) (lf 7315365901) (lf 7315365901)) (node (lf 121510733439179) (lf 990868890010124300) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 8560280145480326545468) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 8855446061760190873654) (lf 5570207763) (lf 5570207763)) (node (lf 8120639543) (lf 122608834707526) (lf 8120639543) (lf 8120639543)) (node (lf 133056612319460) (lf 828755793682972708) (lf 133056612319460) (lf 133056612319460)) (lf 17249050849)) (node (node (lf 103914386186389) (lf 1004403881100640264) (lf 103914386186389) (lf 103914386186389)) (node (lf 125358554259588) (lf 891787497707962376) (lf 125358554259588) (lf 125358554259588)) (node (lf 16846250187) (lf 8560118003799113007142) (lf 16846250187) (lf 16846250187)) (lf 3293509)) (node (node (lf 1035927981531652230) (lf 1062954525352886292) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118211795902611) (lf 8707854069482969071624) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724918087124272316500) (lf 107757508788272) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 1179664)))) (node (node (node (node (lf 872488965) (lf 92369446043676) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 122609640030244) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832804051) (lf 990868890009763852) (lf 14832804051) (lf 14832804051)) (node (lf 16712130803) (lf 1062970465587003440) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321394720907) (lf 9150404811357684154414) (lf 86321394720907) (lf 86321394720907)) (node (lf 401449) (lf 1004423675128807474) (lf 401449) (lf 401449)) (node (lf 68725718556701) (lf 1062930883167944724) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719037) (lf 1062958370958999622) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 954848892909928580) (lf 119861129461846) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 990907379560972370) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047274567) (lf 828760191729549348) (lf 7047274567) (lf 7047274567)) (lf 3326229)) (node (node (lf 8117414157133615890572) (lf 860280996711710732) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7046995977) (lf 8117333079141820743688) (lf 7046995977) (lf 7046995977)) (node (lf 16175194343) (lf 7231970447087142141994) (lf 16175194343) (lf 16175194343)) (lf 3473761))) (node (node (node (lf 882786900221427845) (lf 117658213859356) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 58827831894059) (lf 1004413778718703654) (lf 58827831894059) (lf 58827831894059)) (node (lf 9003002017000365523092) (lf 846753699786522636) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710125199416) (lf 7305793459875714990136) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9731956871) (lf 138550948364346) (lf 9731956871) (lf 9731956871)) (node (lf 133603213598867) (lf 1098983324787834936) (lf 133603213598867) (lf 133603213598867)) (node (lf 1826911) (lf 7748461254658811691028) (lf 1826911) (lf 1826911)) (node (lf 14093889000144529899614) (lf 8707854110164899299410) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 3825377289) (lf 9298276019115222040654) (lf 3825377289) (lf 3825377289)) (node (lf 68723570860061) (lf 1099008064269221996) (lf 68723570860061) (lf 68723570860061)) (node (lf 8121098345) (lf 891820483057057828) (lf 8121098345) (lf 8121098345)) (lf 3162407)) (node (node (lf 1564815) (lf 1098983321835044876) (lf 1564815) (lf 1564815)) (node (lf 128657491845258) (lf 9002812823478508863496) (lf 128657491845258) (lf 128657491845258)) (node (lf 111225898279995991730552880) (lf 8707908131370195288106) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3178869))) (node (node (node (lf 1122313) (lf 102265856147496) (lf 1122313) (lf 1122313)) (node (lf 4093992973) (lf 105014769614890) (lf 4093992973) (lf 4093992973)) (node (lf 16711950551) (lf 7305757406889440149516) (lf 16711950551) (lf 16711950551)) (node (lf 16712016057) (lf 8560172059089269456956) (lf 16712016057) (lf 16712016057))) (node (node (lf 10035389090457605750796) (lf 131955623329876) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 135802102669463) (lf 122608700489796) (lf 135802102669463) (lf 135802102669463)) (node (lf 843877) (lf 8707854076080038838292) (lf 843877) (lf 843877)) (lf 9445859000902036996286)) (node (node (lf 12550627467) (lf 1004384089891045384) (lf 12550627467) (lf 12550627467)) (node (lf 8657543217) (lf 6567707497755597504520) (lf 8657543217) (lf 8657543217)) (node (lf 1117024664621465768) (lf 129749620490276) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3391803)) (node (node (lf 10847144912192706764806) (lf 891817739512496148) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 53331750412305) (lf 8560181037701221892104) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 1062950674377408560) (lf 16443662547) (lf 16443662547)) (lf 85771570872336))) (node (node (node (lf 2885804043) (lf 138549740404776) (lf 2885804043) (lf 2885804043)) (node (lf 26941189349415) (lf 122608834625584) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003407855819) (lf 8560235083095773691916) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 9003074060844199149628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403094675) (lf 119859250413626) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297257) (lf 1044943978019749958) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047258181) (lf 909820588183601188) (lf 7047258181) (lf 7047258181)) (lf 1157563659344281824)) (node (node (lf 121508719730843) (lf 891817738707189768) (lf 121508719730843) (lf 121508719730843)) (node (lf 5839052807) (lf 990866690986508296) (lf 5839052807) (lf 5839052807)) (node (lf 1941613) (lf 8707854085975643488294) (lf 1941613) (lf 1941613)) (lf 3162443)) (node (node (lf 22542605918217) (lf 105014500835364) (lf 22542605918217) (lf 22542605918217)) (node (lf 1089990970954121427) (lf 9003074032256896827400) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905641320661) (lf 1062957271447273520) (lf 136905641320661) (lf 136905641320661)) (lf 131951059927056))))) (node (node (node (node (node (lf 155655) (lf 119856431841296) (lf 155655) (lf 155655)) (node (lf 31338833174537) (lf 105015306240036) (lf 31338833174537) (lf 31338833174537)) (node (lf 1744981) (lf 666609716033650700) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 1062958370958917680) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11476770955) (lf 8855446054063609479208) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 122610311200816) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029609626) (lf 8707908114877520871436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 1062957271447371844) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013756563) (lf 117661569302606) (lf 12013756563) (lf 12013756563)) (node (lf 16644513960) (lf 122609103142986) (lf 16644513960) (lf 16644513960)) (node (lf 7852564549) (lf 101158828245028) (lf 7852564549) (lf 7852564549)) (lf 3293443)) (node (node (lf 121506840682637) (lf 1004418174752014344) (lf 121506840682637) (lf 121506840682637)) (node (lf 126457663250566) (lf 6789149491433807593480) (lf 126457663250566) (lf 126457663250566)) (node (lf 1135039063399416036) (lf 882798990016774186) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 95667980976156) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160329) (lf 129755190755364) (lf 128105521160329) (lf 128105521160329)) (node (lf 134704470319301) (lf 8707610877302113878028) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 828760193340211250) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771571798154) (lf 138550143057966) (lf 85771571798154) (lf 85771571798154)) (node (lf 7583703081) (lf 1099000916571226162) (lf 7583703081) (lf 7583703081)) (node (lf 121510733455517) (lf 846758097833033748) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664527037) (lf 990907372917112912) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1237015) (lf 138553095848026) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 1062972121699680338) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577798375) (lf 101160438923300) (lf 16577798375) (lf 16577798375)) (lf 3440925)) (node (node (lf 1319067) (lf 882810539720867852) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 828737101985349640) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7305793452179133595690) (lf 16040911055) (lf 16040911055)) (lf 3228003))) (node (node (node (lf 4765048839) (lf 138548935098396) (lf 4765048839) (lf 4765048839)) (node (lf 128655344124075) (lf 1098983323579875366) (lf 128655344124075) (lf 128655344124075)) (node (lf 14430134471) (lf 1044912086343614476) (lf 14430134471) (lf 14430134471)) (node (lf 136905775456441) (lf 891813886658396216) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11745222791) (lf 1835104) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376620322962) (lf 945860937725395004) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1827035) (lf 8117450179329202356244) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 8707908158857985982556) (lf 2105535) (lf 2105535))) (node (node (lf 3959660571) (lf 9298239994716249522262) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 630578717843881992) (lf 139100906021021) (lf 139100906021021)) (node (lf 136905372803303) (lf 1062957271447273508) (lf 136905372803303) (lf 136905372803303)) (lf 3359023)) (node (node (lf 15100813457) (lf 1004393986301149204) (lf 15100813457) (lf 15100813457)) (node (lf 113813078204559) (lf 7231970428395444469768) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507124990184) (lf 990889780730806320) (lf 132507124990184) (lf 132507124990184)) (lf 3375481))) (node (node (node (lf 92918464454791) (lf 123156577386536) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315267621) (lf 1044940128319766570) (lf 7315267621) (lf 7315267621)) (node (lf 16644751572) (lf 8707709956493916209164) (lf 16644751572) (lf 16644751572)) (node (lf 8255332411) (lf 8707773033276978577468) (lf 8255332411) (lf 8255332411))) (node (node (lf 720655664502898824) (lf 7822257256844736544822) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 1044942878508122180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1594336947366314084) (lf 828753594659684388) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 8658034785)) (node (node (lf 33537050976269) (lf 860280996443275272) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 9002677715489687502856) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 1062970465587003428) (lf 7181262891) (lf 7181262891)) (lf 3440961)) (node (node (lf 127005875314855) (lf 122605479264276) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192721) (lf 990866690986868744) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 103359462211632) (lf 16846315699) (lf 16846315699)) (lf 7600815242275805528080)))) (node (node (node (node (lf 1138821) (lf 138548129792016) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 122608700391460) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327135158341) (lf 765688905285795852) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117027414004498644) (lf 129749620490288) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 11476885643) (lf 116559910174766) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664227982) (lf 134153237332016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057755) (lf 81367081975828) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 8560280149878373056580) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1220629) (lf 136353267253326) (lf 1220629) (lf 1220629)) (node (lf 67624059232299) (lf 1098989372571549770) (lf 67624059232299) (lf 67624059232299)) (node (lf 16443580645) (lf 111055640854564) (lf 16443580645) (lf 16443580645)) (lf 3326221)) (node (node (lf 121508719730837) (lf 1062954524547579912) (lf 121508719730837) (lf 121508719730837)) (node (lf 7047012421) (lf 8560036922513145774088) (lf 7047012421) (lf 7047012421)) (node (lf 138554371817700) (lf 990885382684278826) (lf 138554371817700) (lf 138554371817700)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 131951865233436) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468488) (lf 105014500917286) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16443416773) (lf 7231889365801174908940) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 1098976173398556722) (lf 2039929) (lf 2039929))) (node (node (lf 3154255887) (lf 116560447045686) (lf 3154255887) (lf 3154255887)) (node (lf 63225878437907) (lf 1004411580903374904) (lf 63225878437907) (lf 63225878437907)) (node (lf 139103322218653) (lf 945837291111579668) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131196) (lf 1044956066809086032) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5838921751) (lf 136355548954736) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 1062972122370768988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911015) (lf 882808885621522468) (lf 16040911015) (lf 16040911015)) (lf 3490079)) (node (node (lf 1826977) (lf 945860934504169484) (lf 1826977) (lf 1826977)) (node (lf 1486246157188947978) (lf 74772159791112) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1974385) (lf 8560181056392919564330) (lf 1974385) (lf 1974385)) (lf 3244397))) (node (node (node (lf 13355786375) (lf 8043744272225569259548) (lf 13355786375) (lf 13355786375)) (node (lf 3288686629) (lf 860290894329774122) (lf 3288686629) (lf 3288686629)) (node (lf 14430036119) (lf 7231952416195958210572) (lf 14430036119) (lf 14430036119)) (node (lf 141303956283577) (lf 990893079265935416) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1187857) (lf 117661569302606) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968695318) (lf 1044940129527726140) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12987084341976450695248) (lf 990873288056635412) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 2056383)) (node (node (lf 6107389979) (lf 12818571312) (lf 6107389979) (lf 6107389979)) (node (lf 138551150198940) (lf 7748263089678137262088) (lf 138551150198940) (lf 138551150198940)) (node (lf 132506789388457) (lf 990900775847247908) (lf 132506789388457) (lf 132506789388457)) (lf 3277107)) (node (node (lf 30239724216359) (lf 122605479002132) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998050958) (lf 8560136001704948105224) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990771) (lf 882806686598234160) (lf 1990771) (lf 1990771)) (lf 3539321))) (node (node (node (lf 756683911430455428) (lf 9150404808059149271080) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4093943821) (lf 1099000916034355242) (lf 4093943821) (lf 4093943821)) (node (lf 51133398278219) (lf 8117459182130410602508) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 1062952873400860732) (lf 16980599003) (lf 16980599003))) (node (node (lf 87970662154376) (lf 8855364996966898057270) (lf 87970662154376) (lf 87970662154376)) (node (lf 1515577) (lf 1098986074036666436) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 1044926379994693668) (lf 1925351) (lf 1925351)) (lf 1056865)) (node (node (lf 10478164998020038606868) (lf 860285394489851912) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 14228693124) (lf 828737101985251336) (lf 14228693124) (lf 14228693124)) (node (lf 15906726059) (lf 91264834207782) (lf 15906726059) (lf 15906726059)) (lf 3547567)) (node (node (lf 1035927981531660455) (lf 1004423673115541524) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12470512453668838203410) (lf 8117513223126915891208) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 68727597867093) (lf 1062952873400696880) (lf 68727597867093) (lf 68727597867093)) (lf 9150341744470226436112)))) (node (node (node (node (lf 1204363) (lf 9150593946049359642640) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 12818448420) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132995510293) (lf 882782497342259212) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 1062964968028782640) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 7822239238048180518958) (lf 1155085) (lf 1155085)) (node (lf 3288719377) (lf 1004411580500721714) (lf 3288719377) (lf 3288719377)) (node (lf 68725987057749) (lf 945837291111481364) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067049149) (lf 9003074065242245660740) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 117108525670547) (lf 123159530176596) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399648939) (lf 127556167467088) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443547845) (lf 127550328537124) (lf 16443547845) (lf 16443547845)) (lf 3178773)) (node (node (lf 8117414157133615939732) (lf 1004384090159480844) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047012361) (lf 7231889363602151653384) (lf 7047012361) (lf 7047012361)) (node (lf 7584210991) (lf 6936804527508742930474) (lf 7584210991) (lf 7584210991)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 8855274910680699322396) (lf 10000375941) (lf 10000375941)) (node (lf 3959775243) (lf 1004403883113906214) (lf 3959775243) (lf 3959775243)) (node (lf 121510330671253) (lf 8707628891700623392780) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710259515448) (lf 8117414170323392626744) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5301723143) (lf 1523770) (lf 5301723143) (lf 5301723143)) (node (lf 102816619585683) (lf 1044940129259290680) (lf 102816619585683) (lf 102816619585683)) (node (lf 9298167940976811344028) (lf 1098959680723877908) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872510601273245884) (lf 1099005860212703312) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14429642887) (lf 8265123242996786741326) (lf 14429642887) (lf 14429642887)) (node (lf 499771) (lf 1062977070374420584) (lf 499771) (lf 499771)) (node (lf 9076870068535266164902) (lf 990895278289027108) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260709)) (node (node (lf 1826971) (lf 1044940126306500620) (lf 1826971) (lf 1826971)) (node (lf 128657491869899) (lf 1062924286098276360) (lf 128657491869899) (lf 128657491869899)) (node (lf 62129454063665) (lf 1044928579018293290) (lf 62129454063665) (lf 62129454063665)) (lf 3482023))) (node (node (node (lf 13355901063) (lf 7600842277067709333544) (lf 13355901063) (lf 13355901063)) (node (lf 4093992997) (lf 891817740988891178) (lf 4093992997) (lf 4093992997)) (node (lf 9076798001593970114710) (lf 8560117989505461846028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018089) (lf 9002956965054864048184) (lf 17249018089) (lf 17249018089))) (node (node (lf 44533509398537) (lf 117661971955796) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669491) (lf 1004411581708681284) (lf 135802102669491) (lf 135802102669491)) (node (lf 17248821469) (lf 8707809040083765051412) (lf 17248821469) (lf 17248821469)) (lf 1958111)) (node (node (lf 14698127515) (lf 860264503768612872) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 666607514057605128) (lf 1564855) (lf 1564855)) (node (lf 9150666052579048063144) (lf 115454224498724) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424567)) (node (node (lf 56628540203047) (lf 860290892853379092) (lf 56628540203047) (lf 56628540203047)) (node (lf 7583965263) (lf 882780299124572168) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 945857082320945200) (lf 7718199347) (lf 7718199347)) (lf 3416479))) (node (node (node (lf 1138699) (lf 123156577386536) (lf 1138699) (lf 1138699)) (node (lf 11068316686594471133196) (lf 107764957872176) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 138003542139091) (lf 1044912086343876620) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 8707854098070271393852) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570256915) (lf 9150666024534118629430) (lf 5570256915) (lf 5570256915)) (node (lf 466985) (lf 945864786217418822) (lf 466985) (lf 466985)) (node (lf 1876069) (lf 846770192460890148) (lf 1876069) (lf 1876069)) (lf 17249018097)) (node (node (lf 121506572230805) (lf 1004406080123928584) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 909801896485879816) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 8560136018197622521894) (lf 16846250155) (lf 16846250155)) (lf 3342661)) (node (node (lf 1384489) (lf 1062972117538930708) (lf 1384489) (lf 1384489)) (node (lf 133605361361107) (lf 9003001974662858768392) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936101522781798484) (lf 945863679390810160) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 113259361976336)))) (node (node (node (node (lf 1409359877) (lf 7822176177757792567324) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 120959097602084) (lf 57728185999369) (lf 57728185999369)) (node (lf 14295916741) (lf 1044912086343516172) (lf 14295916741) (lf 14295916741)) (node (lf 16712130791) (lf 1098999263142838320) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321394720901) (lf 7822257252446690033710) (lf 86321394720901) (lf 86321394720901)) (node (lf 401425) (lf 1044940128856637490) (lf 401425) (lf 401425)) (node (lf 12839366271999406669852) (lf 765693303735009300) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653533) (lf 8707809067571555745862) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 116558702747794) (lf 123159664394326) (lf 116558702747794) (lf 116558702747794)) (node (lf 138001394393259) (lf 1004423677276291154) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047274535) (lf 846774590507466788) (lf 7047274535) (lf 7047274535)) (lf 3375385)) (node (node (lf 221207) (lf 105012756086796) (lf 221207) (lf 221207)) (node (lf 7047094281) (lf 8560054936911655288840) (lf 7047094281) (lf 7047094281)) (node (lf 16175194319) (lf 7305757423382114566186) (lf 16175194319) (lf 16175194319)) (lf 3490145))) (node (node (node (lf 1105927) (lf 119857237147676) (lf 1105927) (lf 1105927)) (node (lf 102816082649227) (lf 945860936248999974) (lf 102816082649227) (lf 102816082649227)) (node (lf 1761367) (lf 882782497342357516) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 882806687403638840) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745239183) (lf 1687630) (lf 11745239183) (lf 11745239183)) (node (lf 102266796662930) (lf 882810542942093372) (lf 102266796662930) (lf 102266796662930)) (node (lf 794719) (lf 8117396136133673811988) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 9003002015344788996178) (lf 2105595) (lf 2105595))) (node (node (lf 153935386165268) (lf 8855446078252865290324) (lf 153935386165268) (lf 153935386165268)) (node (lf 499741) (lf 1099008066416705644) (lf 499741) (lf 499741)) (node (lf 66528037642281) (lf 107757508788260) (lf 66528037642281) (lf 66528037642281)) (lf 3211559)) (node (node (lf 1826959) (lf 1099000914021089292) (lf 1826959) (lf 1826959)) (node (lf 1053962173398212746) (lf 6936804508817045258248) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507192107241) (lf 828760191729549360) (lf 132507192107241) (lf 132507192107241)) (lf 3277173))) (node (node (node (lf 73735) (lf 1376296) (lf 73735) (lf 73735)) (node (lf 7315365931) (lf 945860936517435434) (lf 7315365931) (lf 7315365931)) (node (lf 16711950549) (lf 7453331359479384997900) (lf 16711950549) (lf 16711950549)) (node (lf 9445854497302812360888) (lf 8707746011679214305340) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10035389090457605750792) (lf 123159664394326) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 100617327796375) (lf 945863686705791044) (lf 100617327796375) (lf 100617327796375)) (node (lf 942181) (lf 9003001981259928535060) (lf 942181) (lf 942181)) (lf 2105473)) (node (node (lf 14698111115) (lf 105012487553032) (lf 14698111115) (lf 14698111115)) (node (lf 175925887434800) (lf 6936642379230459625480) (lf 175925887434800) (lf 175925887434800)) (node (lf 1117024664621449384) (lf 990907372917112868) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3522875)) (node (node (lf 100617059377319) (lf 1004411578487455764) (lf 100617059377319) (lf 100617059377319)) (node (lf 62127843434513) (lf 8707754990291166740488) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 1098979471933243440) (lf 16443662515) (lf 16443662515)) (lf 6420223621556246741008))) (node (node (node (lf 5033287691) (lf 8265069178910537269288) (lf 5033287691) (lf 5033287691)) (node (lf 11142328842871013457934) (lf 12818448432) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 120410684874907) (lf 8707809035685718540300) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 891820483728162884) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 123157785346106) (lf 12013707411) (lf 12013707411)) (node (lf 12416630952) (lf 1044957722384859206) (lf 12416630952) (lf 12416630952)) (node (lf 7047258149) (lf 93463857414180) (lf 7047258149) (lf 7047258149)) (lf 3162371)) (node (node (lf 88521223348365) (lf 1004411577682149384) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023109831) (lf 1044909887320260616) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389533805) (lf 8707908129171172032550) (lf 8389533805) (lf 8389533805)) (lf 3162451)) (node (node (lf 57727112241189) (lf 122606686879780) (lf 57727112241189) (lf 57727112241189)) (node (lf 981902380739747986) (lf 666609713080860684) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139104664576213) (lf 1098986069003108400) (lf 139104664576213) (lf 139104664576213)) (lf 8855256889685120040976))))) (node (node (node (node (node (lf 155659) (lf 123154966773776) (lf 155659) (lf 155659)) (node (lf 57728185999399) (lf 105015708942372) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132995625029) (lf 8117234002149041668108) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040563618513108) (lf 115454224498736) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13624254603) (lf 100067235512366) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 127556167467056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956382669815962) (lf 9003056020057410568204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 8117513256112264724548) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161240211) (lf 119860592590926) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1004418179181199434) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 103358119936036) (lf 7852564517) (lf 7852564517)) (lf 3326211)) (node (node (lf 121508719763613) (lf 990896930509520904) (lf 121508719763613) (lf 121508719763613)) (node (lf 126458200121478) (lf 6936723444023752441864) (lf 126458200121478) (lf 126458200121478)) (node (lf 1135039063399416036) (lf 891806189405732906) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3408215))) (node (node (node (lf 4630618117) (lf 102265050841116) (lf 4630618117) (lf 4630618117)) (node (lf 101166412513416) (lf 129757338239012) (lf 101166412513416) (lf 101166412513416)) (node (lf 14832804037) (lf 765688905688498188) (lf 14832804037) (lf 14832804037)) (node (lf 16577781975) (lf 7748515314347014651954) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771370446980) (lf 8043735274921919152174) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583703057) (lf 882810542673657912) (lf 7583703057) (lf 7583703057)) (node (lf 139103053766813) (lf 882786895388868628) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664395965) (lf 1044950569250865232) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 450583) (lf 131956428636256) (lf 450583) (lf 450583)) (node (lf 138001260044443) (lf 1098993770618060882) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638257863) (lf 1044936275599491108) (lf 15638257863) (lf 15638257863)) (lf 3490077)) (node (node (lf 1319063) (lf 1004410478438940684) (lf 1319063) (lf 1319063)) (node (lf 58829979607051) (lf 846751500763267080) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040911023) (lf 882798990822244394) (lf 16040911023) (lf 16040911023)) (lf 3309923))) (node (node (node (lf 9597689991) (lf 8043708243428550230044) (lf 9597689991) (lf 9597689991)) (node (lf 128654538793098) (lf 1099000915765919782) (lf 128654538793098) (lf 128654538793098)) (node (lf 16577650899) (lf 1062926485121531916) (lf 16577650899) (lf 16577650899)) (node (lf 16712130745) (lf 8560181064089500958776) (lf 16712130745) (lf 16712130745))) (node (node (lf 13892706439) (lf 1966192) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 1004418178241675324) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 8560172037099036901396) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 9003074078436385194076) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 9150666047623862812768) (lf 6107144219) (lf 6107144219)) (node (lf 12685099164) (lf 6789032397843495747592) (lf 12685099164) (lf 12685099164)) (node (lf 132506789404841) (lf 1098986069003108388) (lf 132506789404841) (lf 132506789404841)) (lf 3408175)) (node (node (lf 123156108116112) (lf 860280997248581652) (lf 123156108116112) (lf 123156108116112)) (node (lf 131405532717199) (lf 7305757404690416893960) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541484) (lf 1044932977064558640) (lf 140753663541484) (lf 140753663541484)) (lf 3424633))) (node (node (node (lf 92918464454789) (lf 131952670539816) (lf 92918464454789) (lf 92918464454789)) (node (lf 4094042125) (lf 1062954526829281322) (lf 4094042125) (lf 4094042125)) (node (lf 16644833494) (lf 9002857861673805905932) (lf 16644833494) (lf 16644833494)) (node (lf 8255135803) (lf 945859281344397372) (lf 8255135803) (lf 8255135803))) (node (node (lf 79724123619464) (lf 8855274924974350483510) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925142) (lf 1044957722250641476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892581) (lf 846767993437601828) (lf 1892581) (lf 1892581)) (lf 1056889)) (node (node (lf 51129237020685) (lf 1004396184519131144) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221260487139332) (lf 747672307484622856) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16040960235) (lf 1062977062656868388) (lf 16040960235) (lf 16040960235)) (lf 3473729)) (node (node (lf 100617059360903) (lf 945860935041040404) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 1044909887320621064) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 945859281344233520) (lf 16309182643) (lf 16309182643)) (lf 7822176171160722800656)))) (node (node (node (node (lf 1204357) (lf 8855364976076177129488) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 108864469516324) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734814781461) (lf 76969035464716) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980628) (lf 134148203872304) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13624369291) (lf 123156980039726) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 860290894866645042) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332555816989) (lf 828743699055018004) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245757) (lf 9003002007648207601732) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5704425491) (lf 138552290541646) (lf 5704425491) (lf 5704425491)) (node (lf 67623924949035) (lf 1099000918181838922) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638241477) (lf 5369102372) (lf 15638241477) (lf 15638241477)) (lf 3375377)) (node (node (lf 121508719730829) (lf 1098983321566609416) (lf 121508719730829) (lf 121508719730829)) (node (lf 4765294601) (lf 8707610875103090622472) (lf 4765294601) (lf 4765294601)) (node (lf 138554573168868) (lf 1044928579018031146) (lf 138554573168868) (lf 138554573168868)) (lf 3490139))) (node (node (node (lf 9463472261) (lf 138548935098396) (lf 9463472261) (lf 9463472261)) (node (lf 127555698237576) (lf 860285396503117862) (lf 127555698237576) (lf 127555698237576)) (node (lf 14295802005) (lf 7305676342096147333132) (lf 14295802005) (lf 14295802005)) (node (lf 66528440393833) (lf 7231970454783723536440) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5301739535) (lf 131953610063926) (lf 5301739535) (lf 5301739535)) (node (lf 1378133375436873746) (lf 122607895183416) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 139103053717661) (lf 990873288056373268) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345000124) (lf 1062970465587003472) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282159251) (lf 138554572243056) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 1098999268176199772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781959) (lf 891816085010481188) (lf 16577781959) (lf 16577781959)) (lf 3522847)) (node (node (lf 1269911) (lf 1004418175020449804) (lf 1269911) (lf 1269911)) (node (lf 12175328519692063694858) (lf 945830694041813000) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 62129722695761) (lf 8707755008982864412714) (lf 62129722695761) (lf 62129722695761)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 8855446047466539712540) (lf 11208351879) (lf 11208351879)) (node (lf 4094042155) (lf 1004406082405629994) (lf 4094042155) (lf 4094042155)) (node (lf 16577650839) (lf 7305739392490930634764) (lf 16577650839) (lf 16577650839)) (node (lf 16712114409) (lf 1044936275599687736) (lf 16712114409) (lf 16712114409))) (node (node (lf 26939175837705) (lf 119860592590926) (lf 26939175837705) (lf 26939175837705)) (node (lf 11437512781245968597014) (lf 1062954528037240892) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1585337444088922204) (lf 1044916484390387732) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 2023663)) (node (node (lf 10537361555) (lf 105015709261880) (lf 10537361555) (lf 10537361555)) (node (lf 138551150198940) (lf 8117197971152999383048) (lf 138551150198940) (lf 138551150198940)) (node (lf 136904835899561) (lf 1044943972181000228) (lf 136904835899561) (lf 136904835899561)) (lf 3309875)) (node (node (lf 30239321546759) (lf 860285395295158292) (lf 30239321546759) (lf 30239321546759)) (node (lf 1071978770998018190) (lf 8707709954294892953608) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 891813885987192880) (lf 7852679251) (lf 7852679251)) (lf 3187075))) (node (node (node (lf 92368171745412) (lf 9297978760649094119464) (lf 92368171745412) (lf 92368171745412)) (node (lf 7315365925) (lf 105015306240048) (lf 7315365925) (lf 7315365925)) (node (lf 104576584825608357357961242) (lf 8707754992490189996044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 1098981670956695612) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 8265096208204882935862) (lf 1204243) (lf 1204243)) (node (lf 466999) (lf 1099000917779185732) (lf 466999) (lf 466999)) (node (lf 1990887) (lf 1062940778772611108) (lf 1990887) (lf 1990887)) (lf 17249050873)) (node (node (lf 10478164998020038606860) (lf 1004400582565707784) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15302434948) (lf 846751500763168776) (lf 15302434948) (lf 15302434948)) (node (lf 16040943819) (lf 1044926379994775590) (lf 16040943819) (lf 16040943819)) (lf 3178821)) (node (node (lf 1035923583082487942) (lf 1044940126843371540) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120410953392339) (lf 8707809033486695284744) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 1098981670956531760) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 8855220860888101011472)))) (node (node (node (node (lf 80273610948740) (lf 9150666003643397701648) (lf 80273610948740) (lf 80273610948740)) (node (lf 31339370061833) (lf 14965932068) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327672045589) (lf 891789696731217932) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 1098993765584617520) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946296333) (lf 8264961095818015064110) (lf 1946296333) (lf 1946296333)) (node (lf 7583703087) (lf 105015306485810) (lf 7583703087) (lf 7583703087)) (node (lf 53332555767837) (lf 990873288056274964) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719085) (lf 990900775847329862) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 117108525670533) (lf 131955623329876) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399648923) (lf 127558314950736) (lf 103916399648923) (lf 103916399648923)) (node (lf 1099008067021611204) (lf 129749620228132) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3277077)) (node (node (lf 8117414157133615939724) (lf 105012755988492) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7047094341) (lf 7305676339897124077576) (lf 7047094341) (lf 7047094341)) (node (lf 7449731119) (lf 828755795293700138) (lf 7449731119) (lf 7449731119)) (lf 3375457))) (node (node (node (lf 13221601413) (lf 113260167282716) (lf 13221601413) (lf 13221601413)) (node (lf 7181131819) (lf 882810541465698342) (lf 7181131819) (lf 7181131819)) (node (lf 134705007206549) (lf 801717702841729036) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872496543863466164280) (lf 8560136028093227171896) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5301985295) (lf 116560715481146) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 1044957721445335096) (lf 133603213631667) (lf 133603213631667)) (node (lf 1135030266232520860) (lf 6936804515414115024916) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056887) (lf 1099008059235991632) (lf 1056887) (lf 1056887))) (node (node (lf 14429905047) (lf 9150666037728258162766) (lf 14429905047) (lf 14429905047)) (node (lf 4094124061) (lf 1099005865245966440) (lf 4094124061) (lf 4094124061)) (node (lf 1908841) (lf 1044938474622779428) (lf 1908841) (lf 1908841)) (lf 3309861)) (node (node (lf 1237135) (lf 1044957718492545036) (lf 1237135) (lf 1237135)) (node (lf 119860593516682) (lf 1098953083654111240) (lf 119860593516682) (lf 119860593516682)) (node (lf 111225898279995991999184976) (lf 1062942977796210730) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3506545))) (node (node (node (lf 13356032135) (lf 8855220874082240544808) (lf 13356032135) (lf 13356032135)) (node (lf 2885984269) (lf 909832139498405930) (lf 2885984269) (lf 2885984269)) (node (lf 15101255893) (lf 8707691942095406694412) (lf 15101255893) (lf 15101255893)) (node (lf 141303956185273) (lf 7305793462074738245692) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10035244958226898321416) (lf 119860995244116) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 101717107859607) (lf 909834889686761540) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304993) (lf 9002956945263654748180) (lf 15101304993) (lf 15101304993)) (lf 1958079)) (node (node (lf 12550627475) (lf 1004379691844468744) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 6272559592575707807752) (lf 1564847) (lf 1564847)) (node (lf 1080992019110461608) (lf 120952453726244) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3522871)) (node (node (lf 10847144912193109426215) (lf 882810540257738772) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 5436465169) (lf 8560172030501967134728) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 990893079265738800) (lf 16577896691) (lf 16577896691)) (lf 3359103))) (node (node (node (lf 2885787659) (lf 131952670539816) (lf 2885787659) (lf 2885787659)) (node (lf 11068532865974057336844) (lf 122608700391472) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 138003542139083) (lf 1062926485121794060) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 9003002003250161090620) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 113262180548666) (lf 5570453523) (lf 5570453523)) (node (lf 991289) (lf 1004418178912763974) (lf 991289) (lf 991289)) (node (lf 7315726437) (lf 882798990016725028) (lf 7315726437) (lf 7315726437)) (lf 17249018081)) (node (node (lf 103914386186381) (lf 882810539452432392) (lf 103914386186381) (lf 103914386186381)) (node (lf 5839118407) (lf 74772159692808) (lf 5839118407) (lf 5839118407)) (node (lf 15772246187) (lf 945847186716491814) (lf 15772246187) (lf 15772246187)) (lf 3424585)) (node (node (lf 26940786663461) (lf 1098983322371915796) (lf 26940786663461) (lf 26940786663461)) (node (lf 133604958691475) (lf 8707908112678497615880) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724936103172250566740) (lf 990899676335603760) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 116557896908816)))) (node (node (node (node (lf 2483101701) (lf 9297915703657241051164) (lf 2483101701) (lf 2483101701)) (node (lf 101716168335497) (lf 122610311200804) (lf 101716168335497) (lf 101716168335497)) (node (lf 16443416787) (lf 1062926485121433612) (lf 16443416787) (lf 16443416787)) (node (lf 16712130775) (lf 1062977062656868400) (lf 16712130775) (lf 16712130775))) (node (node (lf 702640716170477700) (lf 116559910174766) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 925745) (lf 1044957721042681906) (lf 925745) (lf 925745)) (node (lf 139103322218715) (lf 8707628896098669903892) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653501) (lf 8707908146763358076998) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 116558232961156) (lf 131955757547606) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001394393243) (lf 1044950575089516626) (lf 138001394393243) (lf 138001394393243)) (node (lf 7449927719) (lf 846777889042399268) (lf 7449927719) (lf 7449927719)) (lf 3424537)) (node (node (lf 221199) (lf 860285394758287372) (lf 221199) (lf 221199)) (node (lf 1477224662940811272) (lf 8707628889501600137224) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16175194287) (lf 846770193803214890) (lf 16175194287) (lf 16175194287)) (lf 3514795))) (node (node (node (lf 2617319431) (lf 123155772080156) (lf 2617319431) (lf 2617319431)) (node (lf 129205167055019) (lf 1004418176765280294) (lf 129205167055019) (lf 129205167055019)) (node (lf 65426781003847) (lf 76971183046668) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130805) (lf 7748515317645549535288) (lf 16712130805) (lf 16712130805))) (node (node (lf 13892722831) (lf 1736788) (lf 13892722831) (lf 13892722831)) (node (lf 133053390700723) (lf 891817742196850748) (lf 133053390700723) (lf 133053390700723)) (node (lf 778331) (lf 9002839851673342902292) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 8707908153360427843666) (lf 2105591) (lf 2105591))) (node (node (lf 1261038683465875464) (lf 9298239993616737894484) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1024061) (lf 5460866824533992112136) (lf 1024061) (lf 1024061)) (node (lf 7584161833) (lf 945863679390810148) (lf 7584161833) (lf 7584161833)) (lf 3260711)) (node (node (lf 8191210140627507527822) (lf 105013292859412) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 7231952413996934955016) (lf 1695823) (lf 1695823)) (node (lf 141303419347177) (lf 846774590507466800) (lf 141303419347177) (lf 141303419347177)) (lf 3309941))) (node (node (node (lf 2751602697) (lf 113260972589096) (lf 2751602697) (lf 2751602697)) (node (lf 7315218445) (lf 1004418177033715754) (lf 7315218445) (lf 7315218445)) (node (lf 136354475983060) (lf 846753701128798220) (lf 136354475983060) (lf 136354475983060)) (node (lf 2056315) (lf 891816085681651772) (lf 2056315) (lf 2056315))) (node (node (lf 79724190736521) (lf 123159932829786) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968418983) (lf 1004418178778546244) (lf 135801968418983) (lf 135801968418983)) (node (lf 876647) (lf 8707908119275567382548) (lf 876647) (lf 876647)) (lf 8658067577)) (node (node (lf 14698373275) (lf 122604673597448) (lf 14698373275) (lf 14698373275)) (node (lf 175930450870328) (lf 666607517010395144) (lf 175930450870328) (lf 175930450870328)) (node (lf 1925227) (lf 1044950569250865188) (lf 1925227) (lf 1925227)) (lf 3350935)) (node (node (lf 96218610196615) (lf 909832138022010900) (lf 96218610196615) (lf 96218610196615)) (node (lf 7584096337) (lf 8707773004689676255240) (lf 7584096337) (lf 7584096337)) (node (lf 16577880275) (lf 882808885621522480) (lf 16577880275) (lf 16577880275)) (lf 92368640737296))) (node (node (node (lf 5033517067) (lf 8855364989270316662824) (lf 5033517067) (lf 5033517067)) (node (lf 96218744414351) (lf 14965932080) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675210) (lf 8560280119092047478796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558109) (lf 8560181070686570725444) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14161191059) (lf 138550948364346) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475176) (lf 1062958376529264710) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852630117) (lf 1044928579017981988) (lf 7852630117) (lf 7852630117)) (lf 3219847)) (node (node (lf 103914654638229) (lf 1004413776705437704) (lf 103914654638229) (lf 103914654638229)) (node (lf 118211393151111) (lf 1062924286098178056) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 801734195516145706) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277139)) (node (node (lf 31339370061863) (lf 105014769303588) (lf 31339370061863) (lf 31339370061863)) (node (lf 1089988771796639890) (lf 666609713886167052) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104933028069) (lf 108857020432432) (lf 139104933028069) (lf 139104933028069)) (lf 113259361976336))))) (node (node (node (node (node (lf 1161938600137375748) (lf 131951059927056) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57727112241161) (lf 105015977410596) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327672045651) (lf 8559955859918876213260) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863588) (lf 120952453726256) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11476787339) (lf 102266258800686) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 127558314950704) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810525) (lf 9003074034455920082956) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 8560235113882099269700) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161436819) (lf 123159127523406) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 1044957722653294666) (lf 33539064487979) (lf 33539064487979)) (node (lf 6778560549) (lf 107756703318052) (lf 6778560549) (lf 6778560549)) (lf 3178765)) (node (node (lf 103914386137229) (lf 1044940126038065160) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575865442438) (lf 747672310303211528) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131957302051044) (lf 93463857463338) (lf 131957302051044) (lf 131957302051044)) (lf 3424599))) (node (node (node (lf 2483200005) (lf 1277980) (lf 2483200005) (lf 2483200005)) (node (lf 127555698237606) (lf 134153237332004) (lf 127555698237606) (lf 127555698237606)) (node (lf 16443482325) (lf 6789167508031340363788) (lf 16443482325) (lf 16443482325)) (node (lf 16577781943) (lf 945853783786258482) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771571798148) (lf 8855446057362144362542) (lf 85771571798148) (lf 85771571798148)) (node (lf 1466419) (lf 1004410481391730744) (lf 1466419) (lf 1466419)) (node (lf 139103322218709) (lf 909808493555744788) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104127525053) (lf 1062964968028782672) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 712727) (lf 136354475212896) (lf 712727) (lf 712727)) (node (lf 7010609527555859234970) (lf 1044956072647655516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638257831) (lf 1062950674377408548) (lf 15638257831) (lf 15638257831)) (lf 3359007)) (node (node (lf 1319055) (lf 891817738975625228) (lf 1319055) (lf 1319055)) (node (lf 1486237360290619402) (lf 882780298319101960) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16040714415) (lf 8560172049193664806954) (lf 16040714415) (lf 16040714415)) (lf 3342691))) (node (node (node (lf 10134560903) (lf 8855364982673246896156) (lf 10134560903) (lf 10134560903)) (node (lf 128655344099466) (lf 105014769352746) (lf 128655344099466) (lf 128655344099466)) (node (lf 14430134423) (lf 1098955282677366796) (lf 14430134423) (lf 14430134423)) (node (lf 141303956283625) (lf 909828285167910968) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892968591) (lf 2031736) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 990896933999181884) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 9002893894868871446548) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 9003074085033454960744) (lf 2056431) (lf 2056431))) (node (node (lf 3959644179) (lf 9298240000213807661152) (lf 3959644179) (lf 3959644179)) (node (lf 16912982202) (lf 6936606350433440595976) (lf 16912982202) (lf 16912982202)) (node (lf 136904835915945) (lf 108857020432420) (lf 136904835915945) (lf 136904835915945)) (lf 3162419)) (node (node (lf 1315106069458231300) (lf 1004396185324437524) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 1071978770998051014) (lf 846751502105542664) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663541480) (lf 1098976173398310960) (lf 140753663541480) (lf 140753663541480)) (lf 3449251))) (node (node (node (lf 756683911430455428) (lf 7600878305864728363048) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315365937) (lf 1062972119015325738) (lf 7315365937) (lf 7315365937)) (node (lf 16644833492) (lf 8707745985290935238668) (lf 16644833492) (lf 16644833492)) (node (lf 16980599027) (lf 990895278289190972) (lf 16980599027) (lf 16980599027))) (node (node (lf 87970662170764) (lf 116560447045686) (lf 87970662170764) (lf 87970662170764)) (node (lf 9076653869361651826838) (lf 1062957277017636932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925349) (lf 91264834125860) (lf 1925349) (lf 1925349)) (lf 8657969249)) (node (node (lf 51131384569877) (lf 105012487651336) (lf 51131384569877) (lf 51131384569877)) (node (lf 125908377182341) (lf 765686706262540296) (lf 125908377182341) (lf 125908377182341)) (node (lf 16846266603) (lf 1099008059235991588) (lf 16846266603) (lf 16846266603)) (lf 3506497)) (node (node (lf 127005875364007) (lf 1004418175557320724) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512453668972429395) (lf 1062924286098538504) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 9224480056519836713138) (lf 990895278289027120) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 8264898028930557345808)))) (node (node (node (node (lf 1138823) (lf 8855391997673941401616) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 122608834625572) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327135158293) (lf 828739301008506892) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982748884) (lf 990907372917112880) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 13624500363) (lf 131953073193006) (lf 13624500363) (lf 13624500363)) (node (lf 401455) (lf 882810542271004722) (lf 401455) (lf 401455)) (node (lf 51133398294557) (lf 846758097832935444) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 8707908145663846449220) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5704491029) (lf 117661971955796) (lf 5704491029) (lf 5704491029)) (node (lf 11585104750433446281242) (lf 122609640030288) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16443613413) (lf 115454224236580) (lf 16443613413) (lf 16443613413)) (lf 3457297)) (node (node (lf 6936696433977169445004) (lf 1099000913752653832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7047094343) (lf 765686706665242632) (lf 7047094343) (lf 7047094343)) (node (lf 1957999) (lf 1062942977795948586) (lf 1957999) (lf 1957999)) (lf 3539291))) (node (node (node (lf 10000343173) (lf 8855256896282189807644) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1004400584578973734) (lf 1400875) (lf 1400875)) (node (lf 16443416725) (lf 765688907835981836) (lf 16443416725) (lf 16443416725)) (node (lf 70926621122665) (lf 7305757431078695960632) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3154239499) (lf 136351656640566) (lf 3154239499) (lf 3154239499)) (node (lf 1378164161762451474) (lf 945860937456959544) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1135030266232520916) (lf 1044916484390125588) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872513899808129212) (lf 1098999263142838352) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429642899) (lf 138555109113976) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 1099000919389798492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 909830483788398628) (lf 16577781927) (lf 16577781927)) (lf 3178789)) (node (node (lf 1269903) (lf 990896930777956364) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 990866690986606600) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722695729) (lf 945849385739747370) (lf 62129722695729) (lf 62129722695729)) (lf 3375473))) (node (node (node (lf 13355835527) (lf 95668786282536) (lf 13355835527) (lf 13355835527)) (node (lf 3288686605) (lf 882810541734133802) (lf 3288686605) (lf 3288686605)) (node (lf 135804116164807) (lf 828739302619283468) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238713) (lf 1062950674377605176) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 44531361882121) (lf 123159127523406) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957927) (lf 1098983325056270396) (lf 101717107957927) (lf 101717107957927)) (node (lf 12987084341976450695248) (lf 1062930883168305172) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 2023647)) (node (node (lf 10537361547) (lf 107764958093380) (lf 10537361547) (lf 10537361547)) (node (lf 16912982172) (lf 8707493781512778776584) (lf 16912982172) (lf 16912982172)) (node (lf 136905372803241) (lf 1062958370958917668) (lf 136905372803241) (lf 136905372803241)) (lf 3326259)) (node (node (lf 56628540153895) (lf 1004400583371014164) (lf 56628540153895) (lf 56628540153895)) (node (lf 8781650092016033906830) (lf 9002857859474782650376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 909828284765110320) (lf 7852679219) (lf 7852679219)) (lf 3219847))) (node (node (node (lf 92368641532038) (lf 113260972589096) (lf 92368641532038) (lf 92368641532038)) (node (lf 7315169293) (lf 105015708942384) (lf 7315169293) (lf 7315169293)) (node (lf 104576584825608357357895706) (lf 945832893065330700) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 8707809062073997606972) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 8855401025763917086774) (lf 3422724115) (lf 3422724115)) (node (lf 8120639543) (lf 1004413780866187334) (lf 8120639543) (lf 8120639543)) (node (lf 1990891) (lf 93461709930532) (lf 1990891) (lf 1990891)) (lf 17249050865)) (node (node (lf 86322065875085) (lf 860288693024784392) (lf 86322065875085) (lf 86322065875085)) (node (lf 125358554259588) (lf 882780298319003656) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040943787) (lf 828753596270444582) (lf 16040943787) (lf 16040943787)) (lf 3260741)) (node (node (lf 1035927981128999046) (lf 1044957719029415956) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133605092925651) (lf 8560280116893024223240) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250681428) (lf 891820483057057840) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 100065222246416)))) (node (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (node (lf 57728186064937) (lf 115461539381284) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327135043605) (lf 76971182948364) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 1044956066809086000) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887580933094851559428) (lf 8855256906177794457646) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62125695688721) (lf 990896933328093234) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725987057693) (lf 1044916484390027284) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 1044943972181082182) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85771907383428) (lf 138552693194836) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001394393267) (lf 134155384815696) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892455) (lf 134148203610148) (lf 1892455) (lf 1892455)) (lf 3293461)) (node (node (lf 8117414155484147122316) (lf 122604942032908) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5436383241) (lf 765686708812726280) (lf 5436383241) (lf 5436383241)) (node (lf 16175194347) (lf 8707691958588081111082) (lf 16175194347) (lf 16175194347)) (lf 3440993))) (node (node (node (lf 13221666949) (lf 116558702215196) (lf 13221666949) (lf 13221666949)) (node (lf 32438747488267) (lf 1004410480183771174) (lf 32438747488267) (lf 32438747488267)) (node (lf 134704470204565) (lf 828739301008605196) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710259417144) (lf 8707709980683172020280) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731956875) (lf 123157785346106) (lf 9731956875) (lf 9731956875)) (node (lf 133602945163411) (lf 1062954527768805432) (lf 133602945163411) (lf 133602945163411)) (node (lf 1135028616763703452) (lf 7231952420594004721684) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 974959) (lf 8560280157574954451026) (lf 974959) (lf 974959))) (node (node (lf 963870385950048390) (lf 9298239990318203011150) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107771) (lf 1099005867393450088) (lf 8389107771) (lf 8389107771)) (node (lf 8121032805) (lf 1062952873400696868) (lf 8121032805) (lf 8121032805)) (lf 3326245)) (node (node (lf 1564823) (lf 1062954524816015372) (lf 1564823) (lf 1564823)) (node (lf 128656686538890) (lf 8117369107938839773192) (lf 128656686538890) (lf 128656686538890)) (node (lf 111225898279995991998988336) (lf 8707854088174666743850) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3539313))) (node (node (node (lf 7305658333200028598407) (lf 100066832859176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315218469) (lf 1004413778987139114) (lf 7315218469) (lf 7315218469)) (node (lf 16711868629) (lf 7231970430594467725324) (lf 16711868629) (lf 16711868629)) (node (lf 17249018041) (lf 882808886426894396) (lf 17249018041) (lf 17249018041))) (node (node (lf 10035389073414974177288) (lf 123159530176596) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802102669479) (lf 1004413780731969604) (lf 135802102669479) (lf 135802102669479)) (node (lf 1153045214564941984) (lf 8560280123490093989908) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1827007)) (node (node (lf 14698111123) (lf 860268901815189512) (lf 14698111123) (lf 14698111123)) (node (lf 4094107697) (lf 666607514862911496) (lf 4094107697) (lf 4094107697)) (node (lf 1117020816129425576) (lf 127550328799268) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359035)) (node (node (lf 10847144907794660253702) (lf 1004410478975811604) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 62128917192783) (lf 891787498379329544) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 1044936275599491120) (lf 16846332147) (lf 16846332147)) (lf 3383707))) (node (node (node (lf 5033271307) (lf 136350717116456) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 108864469516336) (lf 1433647) (lf 1433647)) (node (lf 121510733373595) (lf 1098955282677628940) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 8707908141265799938108) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 116560715481146) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 990900782491205702) (lf 8120639529) (lf 8120639529)) (node (lf 7852597349) (lf 891806189405683748) (lf 7852597349) (lf 7852597349)) (lf 17248952545)) (node (node (lf 121506572230797) (lf 1004410478170505224) (lf 121506572230797) (lf 121506572230797)) (node (lf 6912925767) (lf 945830694041714696) (lf 6912925767) (lf 6912925767)) (node (lf 9224444023324234301610) (lf 8560280133385698639910) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457353)) (node (node (lf 31338833174565) (lf 1099000914557960212) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605092909203) (lf 9003056017858387312648) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028083) (lf 1044942872669356080) (lf 139104933028083) (lf 139104933028083)) (lf 123154966773776)))) (node (node (node (node (lf 4630585349) (lf 95667980976156) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160359) (lf 127556167467044) (lf 128105521160359) (lf 128105521160359)) (node (lf 14295916693) (lf 1098955282677268492) (lf 14295916693) (lf 14295916693)) (node (lf 16712130743) (lf 1099005860212703280) (lf 16712130743) (lf 16712130743))) (node (node (lf 702640716170477700) (lf 119858445107246) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583703057) (lf 1062954527366152242) (lf 7583703057) (lf 7583703057)) (node (lf 123709890977949) (lf 801722100888240148) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224522429) (lf 1098989367538090058) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 954848892909928580) (lf 123159932829786) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 1044957723190165586) (lf 102816351084699) (lf 102816351084699)) (node (lf 6912794663) (lf 882806686598234148) (lf 6912794663) (lf 6912794663)) (lf 3490073)) (node (node (lf 188431) (lf 860288693293219852) (lf 188431) (lf 188431)) (node (lf 1477237857751449608) (lf 9002776794681489833992) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16040943823) (lf 8560136020396645777450) (lf 16040943823) (lf 16040943823)) (lf 3539297))) (node (node (node (lf 4764803079) (lf 131951865233436) (lf 4764803079) (lf 4764803079)) (node (lf 129205167022219) (lf 1044940128051331110) (lf 129205167022219) (lf 129205167022219)) (node (lf 12618104422856248672278) (lf 945832893065068556) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775554745) (lf 8560172056890246201400) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745222795) (lf 1753174) (lf 11745222795) (lf 11745222795)) (node (lf 133053122240658) (lf 1004411581171810364) (lf 133053122240658) (lf 133053122240658)) (node (lf 778327) (lf 8707709960891962720276) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 9003056058540317540434) (lf 2105583) (lf 2105583))) (node (node (lf 153935386165256) (lf 8265123247394833252438) (lf 153935386165256) (lf 153935386165256)) (node (lf 8389107741) (lf 630578717038575624) (lf 8389107741) (lf 8389107741)) (node (lf 8121032745) (lf 990899676335603748) (lf 8121032745) (lf 8121032745)) (lf 3375405)) (node (node (lf 10805813393) (lf 122605478903828) (lf 10805813393) (lf 10805813393)) (node (lf 44535523139655) (lf 828737103596027912) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731837160) (lf 97861903990832) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3342709))) (node (node (node (lf 139273) (lf 116559507521576) (lf 139273) (lf 139273)) (node (lf 4094042149) (lf 990896932791222314) (lf 4094042149) (lf 4094042149)) (node (lf 15034138836) (lf 7748479264659274694668) (lf 15034138836) (lf 15034138836)) (node (lf 8389615707) (lf 8560181066288524214332) (lf 8389615707) (lf 8389615707))) (node (node (lf 88520417976457) (lf 131956428636256) (lf 88520417976457) (lf 88520417976457)) (node (lf 135801968320663) (lf 990899682979577924) (lf 135801968320663) (lf 135801968320663)) (node (lf 942183) (lf 9003056024455457079316) (lf 942183) (lf 942183)) (lf 1056893)) (node (node (lf 1286173) (lf 860278797419986952) (lf 1286173) (lf 1286173)) (node (lf 175930450870320) (lf 8117233999950018412552) (lf 175930450870320) (lf 175930450870320)) (node (lf 7315742795) (lf 1062964968028782628) (lf 7315742795) (lf 7315742795)) (lf 3375425)) (node (node (lf 127005338443943) (lf 1004413777510744084) (lf 127005338443943) (lf 127005338443943)) (node (lf 6510223377) (lf 9002920909869565952008) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 891816085010481200) (lf 16577880243) (lf 16577880243)) (lf 6715371526736136437776))) (node (node (node (lf 9597722763) (lf 8265096200508301541416) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 115461539381296) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191345281055680184474) (lf 8707854071681992327180) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 8707755023276515573828) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 8043735281518988918842) (lf 12013723795) (lf 12013723795)) (node (lf 16644513974) (lf 1098987173548294214) (lf 16644513974) (lf 16644513974)) (node (lf 7315693637) (lf 1062942977795899428) (lf 7315693637) (lf 7315693637)) (lf 3260675)) (node (node (lf 121506840682645) (lf 122604673957896) (lf 121506840682645) (lf 121506840682645)) (node (lf 126458200178887) (lf 1098953083654012936) (lf 126458200178887) (lf 126458200178887)) (node (lf 139104396091627) (lf 828755793683021866) (lf 139104396091627) (lf 139104396091627)) (lf 3293523)) (node (node (lf 26940786663433) (lf 122606955348004) (lf 26940786663433) (lf 26940786663433)) (node (lf 1089990970819895442) (lf 6789068428839538032652) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 139104933028053) (lf 990900775847247920) (lf 139104933028053) (lf 139104933028053)) (lf 116557896908816))))))
set_option maxRecDepth 524288 in
private def p32008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12fc21f4441897e1102265c4bb0995324e1a88c928243130c0904d5b86a2356a7c5c50d1f153e0e2988f829fff1bac1b04f858bca3e127b6c4c31ed93c9e1aa8f269ffb00d41b64f078a1a3c1a78dc3511e353bfe2528efe8f9f00dc3e7428786aa0a1a146c35505190f3e26383ce88fb130c23e43c9898e0f221e3c4c7078d0f3626383cc85c70d4c17142e786a60b9a174c35305d10cbe1a8832e86530d44194432786a20c9a229c4c508a50b861a982e085cb0d4c172448589861212240c4c3090111fe261847e8907130c24144d78982135a79ec3531e793fee01a8f08886f00dc21b4ff98a16181a7fbc59d0b8d3e2607782af1f1204427fac0e9009a07b27f9c7970e3b1f1c38e4ff189263f123a9c7c70ea53fbe02681bc9fd73fac2f84fed8b3a17027f5c7710f793fa6214811a9fcf1c5c3de4fe58a5e149c32d43718a220dc27f1c57f0b0213c2141c6d9050606f27f0c0550a620e1a7efc0c3017e0052266c4bb0dd613327eec66b094a1ab27edc33b092a3f127ecc35501763c9a742c40f1d093a1e20b840f1d0d34fe0ad80b7037934f62848556992719b41944c91992634f464884091a7d134625d84d09faf00c41b74fd58a4e155a7e9c5990b2e13c27e8c7970f8b1f1c3e24fcd897612542664b5f9f9a2d7c0b3816916792d7e5af816316993f3e29385529f9b2d6c5a3816517913aee01780669d1b336c746840d1d753f2e35e86c50d513f1e2f28fc69f9337ec659840d1c293f1e08383fc9f8b12ec37584cd1ece0d7a7e1c57509e10cae1a8832a90d70bcc176886a9f8303f41ff4fbf9f6a3ee27dec4c5098211827ddc2c3002a08ec0ac832c9f7301240f74fb7898613141fc4fb58a5e14ac36c4fb384ce09c46064fb181fa0ff26adc66d0655324e6ad8c93080a32526adc413081a356a7b0c6ef1ec13ebe017806c9f5b14941c147af8a4e07aa3a1c7af0e850cb61a8832c9f570d44336832c9f5305440ca4fa78aea023c123428b86aa0a2a7d2cfa5186630a41288c6298673b2c1268c329f4b309461c825b18893e8e1438fa18b4a16842784b45968a2e8c0678c36968b03440698b44915f0bb417a88ae9f3f2484496848b12493e7627f83648ee31e4c3b847178f261c5a7cdc65106053e6635284270c113e5e0b28f3b1eae1dcc38cc75d0e3119e627584ed0cf13e5627384e90cf13be62988ef89f2714242938f788797130405e83ca9f23164c14b80ab04f53e3e05d80e69f1b1b7c1ae44cf89761b9c1f184ce9f1714246a14f898e8e1c4a7c3cf790dda1b62749c4c7098a0e1a32ac1c31ee9190e32186550db11d1e3e6874681d715ec49440e581d6069c0724d459a8a14142808e929a8b350c27e8d449f0b041c2004f83859e3be27c0c08507693dfe0a9814f07693df6262858d002a05340de4f7b8fae1d0a7bcc6691eef199c2784f75817603a27b9cd0d1ad607e45d540a78ada16a2051c0a30016029a7b8c085076d3c5e26380c71e2d3dbe04283b89edb19bc1f984809ed714242b485869ed312ec1b084cf1ecf1d9c3cdc79d0f353d9601980f700293d8e332814b061d3d862cb86d89ebf130c1a886770db13d7601b836c9eb717fc3564f598bca041c15f41998baa13c430d860a832f065c0d181989eaf105c07781109eab13ec0e34f5382aa00527a8c59d0b893d3e33686d89e9b06340524f4b8dde1aa27a4c4e507053d1e33f84150be53d160c584b69e87011c02280091e821f0618c81bc8f571f043d54f418302037c04e4f3f8d0217ca380c7010f7617ca79ec629026a0b923bcc7790f9a1db279dc5030052105c1b24f398b7a16ec36c4f37881e03c40884f3582223cce39987158f5a1c52798c63b0c8e1b62797c1270c2604fc31b8f2d8e3e1e743e44f2b8b361712794c1a7034a0a2c36682e69e4f16741454f258ea21f5c3e141218cd6120208dc121001a046a038c083013901be038800900dd3c8e2a88f218c82194c36c4f1f8a4e087c2e4c2d500a207ba2e1c5c30d7e172278ec575011e0eda78dc675065100060008f1281ef03e407b81bc9e3314342888d649e2f169c1e5428986aa0a22359c4c70b4e0f3a358c6b10d761aca78ac05300293c4e2e782ae9e23131c1e54f0f8d7216e43ea87af8fae1eba786c7cd0ef11ea628d81d68efb1c043be46fd8dfa1ea23a5c7010e951f3e216836a8e93157c1d4473b8e761f3c3a44f0b8f9e1cea21bc513086d3c26286836c886f10dc1b7428586aa0a12783c42d06dd1ce63e687389e0b03f420f811e9e071e64387c7b30e1d16360978133002916262c684e70b113c06098812d00293bfe335815309013bf6055829301b53bee2e285090b8d3be602a81ee9def03ec15f460f80c6019400a46098c1e13a43044ef59de630941378d8e9de7098c130824b18653bc66068d1504ba33ba60fcd671a2e09a460f4eef84de098c6234eed81f63bae2ed82be9dd306940d681949dcf053c0a983b89dcb069c0d781949dc70b3c17f4ee189da0ad40f84edf8d861aec0a8832a9dbb03ec00a4edb9db616c42d68de89db737ac2d98e769daf3b5c76cc3dd07a6241a76bc92507be201a76ac6c30d823b4e026805103793b4601a83709d9f00cc08f4ecd9d9a3b3c00c801d17f53b3e7668b5300462cf2766c01b0042009c59f4ecb84e2099c12d8c249d93096c133826d19dd) (ReplayFast.packedGroup 6 0x102c07e8a3aa22f0894881511586a622bc881854d221628b42e785050c5607cc01381c70e661e8c2f88403082e0da451a510ba20607cc1a88353057a3d6484f85db14762704521840f004e14140e387330f46442c31582ff115e28c2889c5f122131e8c399510386a6442442b835522062212888c03106d9443e2e785f0a21b1a8c1a3510b86a20d4c15e85cb0bb617c4521510986a60bec1768a30a20f14347eb510585f6196a881c291145544061a98355009207a287fc4ed070643f61fb8452a1f71bcc2a785c08bbf178c2ef50f98a263ff287bc6f721eb070c26b50f38bf6180c7d050f18c26049c2204f15837a040478a50ef82ba19dc24050ed816e02e400a501ba0360d82875c62705d143a637590e89dab1afc76a828aa0fb0f6483e50e987be134221fc1270c2610fa873ce01071a37da872ce1d17ea082c6b250e3841e344a870d0e121c634941058dd6a1c708641098d02a1c32e8c5e0820d16d51d5626890dd0eaa1e7a7b2c0831ec9437e04180a4908f0f741e88846820b0bc408250dd85e2049430a82cca1b7436c13782691a25436e62182631835436686c8c3704c6303a86cc26f04d2340a62acc5504c2349a86bcd651c3a098464140eb81d6249286ac13508a5434e3098632820b04948634101820a04040de50d18a7a0e7a867c03100d943361348d62a19706547d4814f048d05063738140a193002c007806ca18f1b8c82750c58012003c05250c386a205440de50c182a20cb285fc6bb0ce219d477d84f0a17b017c836506b9dc241aa7e6c2450b3e3f3285dc5a7018e0f323b0c25514011d666828c3904aa36021afc17d01ed0c46188835f0eb21d8285cc083216f15ac122505f8686417a85ac3dd125542ce0a88d5a8e8b176c30546659f221ba47bd875f06c1156e33287448ab31564272855a81b33c0c06c5045a08a036a854d0a902ae0aea858c50f0c0d42be01e81d8a137169c84d50ad80be04fa854cf5921520af2855c573048d21064938497108142a62f18480a14f00bc03442e1825a0b82852c28504763c02851cf6100d142861598fde829b05340898190a13f03ec15d509d880210e284dc0c705151d161188f910e8a0c4284ccf171f4e400a84bc6bd0d7e42423a2c7590e894256019809ca127076c14382850d9a0c3a848c1db05160c3e0da82e6828f051c1875003818e400a82bc1c120ad423e01a8370a11b03dc08e506186a24182845c02f1ec20052844c1af01d1421e018836aa10b1c743b183609f9b15d47884141821e05047e6508381f60472840c4e709de182a83fc669048d41f605680d8a0f7382c1368d0ca0571bc4815507983ca0acc00a5077829a053c3075075813241ce04d8f7ca0e305340a78014a0df05540de506d824a04fa835c2db057d417e0a88faa9fe70534089819282833fcc0a0470f8b2602ac3ca87991ef61c3c3d38f9120be0362834c42f0239419e07e841f023941961188d80a0c7188436c50618ce20cac2efc5df0db116562ca827aa0bf09742db505d809601a282dc5730491416633a832c8287050c3308310a0af1bdc26b50558ad6090a829c51306dd30be1308c2ea0a31bac268504f89a23fcc09f504d85ce22ba825c03506d54126142828b0b42091a823c7370ee5411678184d08e1b0a7c055823101b23e447bd870ca0870d74805813ea08319dc242503f982e30bc1258c3ca07b0d7c80d80d8a07702e40745039838640de05e80e8a06b048c0de5033809207b2818c52703d940be2888368a05b049c09f502b838212ac26b502982a6120a813c531070940960d780e2a0470514248865f08dd40860ae86770905407e80c879b8ece1e6c268501d8dd20d7a80dc7110ecd1d0605d828884eb0d7c13a87410ec94066375835ea02f02ec80250158dd60d7c7b384caa027142c2ab50118f4e16e2807c0850149403633584828f6f1da43db500b8e3e1d9a804c58b1fd9401e7b0806a8f6b1e6c3da50058b3a0a22801c5a705113f3e29285569f6714341b44fa38efa1dba3d2c2071a251a1e3d286869f2f1d9c3cd84cc9ec3011402381bc8e571c0c3954f5b8a12154a7abc59b0799019e00780669e8f14247e74f438b3616fa7a0c59b0b8d3ca668385031a2d34fe2058ca498672d4c2078b7e90d7167414347d7820e179416047d58012004408f428386aa0a0a3e9c00f1e851f461aa8fa28f9b099461947c789fa3d1a3ddc4c31a7d1ece3348f608f6309b47d947ad85ea21aa3cec0291f2d1e4e0d48f288f1b00b47a0476b80523d5a25ec6ed1eb511be25e846e8e531dac39447698ed61da23adc76b0eb51d563b587548e431dac39041a18f3a0682392c79d0e491d763ce878c8e231e74388471f8f3a1c7a003c75d000d1cde3ae87368e171d74385474f8eba1d3a381c7930e051c263c987088eff1e4c3bf47a78f661ec23bbc7b30eed1d063d987408f0f1f1c3c347758f8e1dd23d2c7d30fa11d663e987588d731f5c35c47058fae1c123c1c7d70f051d5e3eb87568ea31f5c3a847a38f5a1eea3c8c7ad0f211e863e687a08df71f3437d477b8f9a1dea35cc7d50d71138e3d184e28f431e84271472d8f4e138a395c7a509c5068639581a08e531cb40d047278e520682382c7270341001e38280068e071c0c00346ff8dfe001a37dc6fb000d400601b843306dd11b625e846c887f)) (q (ReplayFast.packedGroup 6 0x293c397877b0f420fac2b0856308d22b9c89f8ad4a293293c8a2c27914e545061a883550ad6294a834c46b07552b2e1318257148d25e602490a692c7259c125896292bf17641fe49578a161ebe215836e807f03c479b85f309220faa00fc95f007e25e400f89570f5e2b2a57fc18701491ebe1a983550a4e07c400880090f5e088457f906913192bfe8a29141071a2bfa8a0c35306aa149c0f88011001241a2565c957003e0d4c1aa852703e20044004906915d5255e00f8957228125d6326855092af0d4c1aa87af044225d44ab89f492eb04e41a9898d12af1934457401fa2820d4c1aa87af03e608848a2801f12ea255c09c838d13b1283631585f092af255c20b915292eb25d409c89d4803f45041a983550a4e07c43d781f30442007c504850512ea00740e387330f4629cc0088009141a14148a481871595452608c84030232107c56d85cd13f1283653982611345007e1a983550a4e07c400880090f5e07cc11091452292454c00f8503071a453c50651538a06256c8a8c02b229f071c8a6c7350ee20d928a4c403023945061a983550f5e087c552835306aa1ebc10f822112de45141c68aa89e5b0d4c4574ae389d6162a50fc35106a60d541219141048125e601f8979143e13ec27c8a08943f2b8c2838a1e92f300fc4bc895e95fb13ac2c14af981ea1bea57bcf2d02752b4621d8462931715a47b849878a1e1a8430249858f4617c24bcc979130a282242bc2ed10ad261650f9145131525e68a286c30da226144c38af915a22bfc57b865b15fa0e644bc4af7a28a0d4c463863105fe2aa24c3caf70716261c1a988af05fe2aca4c3c38b0d861b4432d8afd071a261a8a3c35305f52bde36186d115c62bac1c9897515fa2a9455ec65b14c718c44634985930a45141a9835515ee009c5318ad115c60e4c28c89752202012457e81f314e607c455281c709d613b439886fd157a1a8c565c35715752af6287914694c72bdc4c2914515962be41cc80270a1e45141a9835512f2298c880804915fa07cc53b81f11552071c27584ed0e621bf455e91478b06181c2d5862b0a812b2e013850f06a60d541c5838d130e44040248afd03e62a140f88ab3038e13b439a877115961834201836495ef261457b9147071a45141cc8af8a28f143c8a2914d229227644bc8afd228e29dc5548abd8d460d5c55e514d8a1e27b44c38afd228e2a145598acb8d460d5c565514987162bde8a28ad115c6275457b86a315760e4c4ba8afd14e60d5c5524af795c64514568850f15ee451e1a98355009207c4276842f0c192cc6277860696270024008811c95fb08748804af7872625d2579c2bd057613b400881f093670d441a98aeb147e2a3a4c2c98513662b8a529c083049126ce8a28af907122c4a4c2c9851366294c573826314e5294e8a28a5307162bf2529d14515e60d4c1aa804903e213ac5294af3871625e2531d14506a60d5428b851903e201244bc4a5386a20d5413182570486291a4d9d1451412262e1c58a0c930b45141c9839915a126062ba808f0491254e00e8f54807f257c8a2803f0a1a14441aa835309ca07c4024835109ce003c124895313020e4c5068afd04ae294a4c0ca1f1662095c53149539316256c12b8962807f257c1a98355007e149c0f8870380120db201fc95f007e0d4c1aa8f5d1ffa0db41b48009002e00c4201841b084a07a44c3895712a6256c4c0898503e63d5407881651e690ea62b183a8858700341b741b78df61cbc0e3403f836e01644af914506a21b540dc835306aa3d747fe836d06d20024005800d002e106c212914703d207c40f984eb09da149c12483b9058600fc1e78703229206a40d8819115ee2bcc4d9914b88d620ea8a4c3750726241458e846b164d06de0db836894ab0efc3fe41b780b2257c8a281b7037206a4368841b08a63ff402f80e1100126ce4d389d902ca2bda381ca5504aa284201fc9b31322269c4ce89a912a626544cc80ef007e01f47aa87030e69451e36581b108361094240514586a60d548a1c53100aa07c28a0c4eb001e07c289fc5691edd44f6007809ea277110c1c251398a1a400289bc4711edd44d6221913380960e12898c51306d144be353818d069544b60af867b069510c62898430a25710941b85119806a4462894c5d90c0910c62188ed0a24f0d441a981070bca0b0a892c5690b05448e2869110a24314347684f07806e3c1a88cc50906d9444e1a883551481442e1a8835520a927e617a85f092bf257c4fc5103830e0d12521c5af0ff128fe2ed82bc91730cd445c4435886a28ee0c4811a946b004c08e4a31a226071a4afca3112be28b61a98a2b8cb20bfa4e0c50b0c15257e518910b145a440c0f98353147e13ec5158a3500563d5439987a30732257c17f862b0ca2290c2e785f1082e100c20589c1147600bc88c511f86a6447632882fe905b1764350860c904b209419b882c9457440c51582289483020c1204a2b80620db4515851104c629027d8c4431f61446e22191178a4a0e12883c5d301ea0fa2518ca3106a622bc883864d222d446607e811ca22f089c88151158a2610ac7eb510786a628c445786c30da2290c32d91151382441c00b802b1e0e28d2883ca3114860d4c45786c30da2196c88a89c12206442c51685cf0a0a18ac0f981c70e661e8c2f88403222e441c0178a35023a) (ReplayFast.packedGroup 6 0xec02189a708860e041fc83bd08d211c41d689a8839b073411989cd0826105c54b89d3154108ce0e68233105a145c2098411080a27b44fa889b13c9145e0e68233105a145c2068417110a2cb45938b191137142c2ec864d0c15221620b840d01de08cc283802b003e1b540dc889b038e1cbc4e98b35164a221456d898d007a1bec03e8b0b08e244dc7c084ef07f2110c1e64885803e0d4c1aa8ab9058e221413c8a8a9137007c0fa89d31515145e00f89e913a627d428b81f51391145e20589e50a0e00ac00f81c711c61cbc26e85170a3e3c344ec844306fe0e141de801107f611a423889dd00fa0eb2416c01f03f6146c416889b13d2238c4e989f491c7141c01585cf0816071c4f2872f0f4215742b1913713b9226e00f851b03f6141c015841113ea447c4e882c7038e1cbc39c899503a920b600f81fb0a0e00ac1a98413082e071c39787390e560634596911d003e146c55882c7105a0752395c351068908ce88989c50826105c52f89d314d107360e69113046508d61a887350e661c5c3d18111225a17ca119c35511160a3c52341cd839a007c1aa8a6d04f2222a0e8c395152907364f881cd03a2073e1258a8a839b03bc283802b003e0d441aa85cf229a071c47181cd039e072c44d8233046a1caa4f8c24b139106de11b81b683a30d4450181d104ae0d1c35189f083a301f400f835504ae285c07788e3111606de283802b039607440db48e386a20d4c1aa88e30462224a50bc351221a2a7a501ca031426095c5844a1386a24432501c257140628461258a8894071a8c501472d81ea1cb24e9c351031a1a941a4482d84f22a02396c5d307d508e603c807b0e5a2aec4d082392226292a11cc23904ae2b3211cc02b0a0e2a344e988a90e5e45045258239081a104c20b8ac3158e20b45674239803e0d441a98355115622d444582a9047122a600f81c703ea29c2396c079115226da0e9c01f06a20d540e981d10e5a1bec2ae8073049126de129826d1332442c4db48a980f201ec45482532226293a501c50f13fb15a42c549b3803e071c0fa82532226291a4cac279139122a645e88a904a6444c52448a9803e0d4c4ca89b3081a105c20989fd058e22a24feca0304da27f2501d14114d2296c52f882d8a1e20b24fecb39156e2c8453285d90ca2294c273860a93c3194430449bd8cb215424d9d1131389265618383511165207e372863306c20cde3b487ca80f30d4403c8a0700f6280c4ca911313fa0c1c00f8355103e221a03cc07b1406282419b8079140923fe23588d480f326541a88079220626f203cc99511fe03bc4d987bd13c2289c2e7807893c30d44889834713fa1a8c5118251140126ce01483510e2e1dc44d98a27068e1a8c7ce8a2293670d443b5815f068901e6281802906a217cc33d834b02be010608887150ede0d92003c0790082001a47fc9b3142e100c1a888ff143606341a486a5144e105c4de80fd1d9d26ce205911f144d23fe20989bd0066061c78248a588d60faa19bc3371329224629291348daf075426f82ae866f28045098a03003e0b1c36a86c306a60cdc51185c50b6223a219bca03003e0b1c1a98355228227f413c888480f701ec4ca912706a20d4c1aa82bb213e0af400984ef0bb609244fe8337068e285c50489bd081a1b2c1a886d70d860d541a2818d1dfe286c21c86a9227e284423588ff0462229219bc35109de0d5412489fd142e28244de840d003e281c19b881f84f2280219bc35106aa222c4438439066e0cd444884ad103d01ee153807b0a0e14144d9495183ea266a237c02b08de071a3e4c00f014112fe0068013013d11be8ab801e80f711bc0159159224e007c03d81f7097e27944fc89f5081617340e387330f461f224a6c351068d12fe00f807b03ee11bc015912706a20d4c0e387330f4612fc4a6840d22a9253600f802b03ee453a25fc417097e172c3e4c5f10c563cb225fc35106a60af203dc46f22b227843e4802b224e0d4c5168951129a2aa420b807b14562c7203dc1c70e5e1dec078807b0b9a12fc1f44aa993f20d4c5158b34929b00ac00f81c915662534557896f00f62ae41c6850b15521934292915292a328b4015912706a20d4c4a8894d155e01ec51f8ab892a300ac89389f915b6254458e8b3500f701ec0e34a2d93da28b44e84adb84460d4c32c830093f30d441a98a3e8f93007c0fa81f306a60bec537446fa2b22784893801f129e2b6c4ea802722b627e403d81c7034307d4539407b8b9a103c078801f0e5e1cd4399877b0e2e1e8c1f483eb1e6e17c42f98613024e197c24881450dba18dc79787c9007a1d740d086fb00f611ba4fcc5cd081e009c00f81f7038e1ccc3d189f89e7f103c2e68f3ea2b70a9c4d9515986a20d4c84f423983a608e43d0515783ea07dc5374a5386a20d545295153844a155a4f0c35106a6427c4f04ad5881617c252cc6310be1278656a8a59072a278252ccad50056007c0fd8f550e6a1dc479d835106a6296451f89b894b3454c52c835106a60d54041824909de0af252cc39514b1454e015801f03f63d54893835106a6454c8aaca3f1649454e00f851b06a20d4c078840d057a172c2ed872f0ef61e841f585610ac611a459c913f16152b568938adb1346007c28d81fb054e0d441a983550576427c15e89b301da004c4ea85cb09de009c20782491eaa))) (q (q (ReplayFast.packedGroup 6 0x269c58f40b38986131c1da83b30016139c1b740b1816202cc37d49e988d627967c08b0693bb13142618f8493b3131426184c706fe0e04275800f0775275617482fe93a700dc216811c93a313042628464939b098454345959fce17ca05ac0b50b29132e3da84ca938b3ff407047b58f6a16e24dcd0110ec926de1c0837f001213941b649af8d4212ba4d3c4c50986269a4d5c5d91f6d269e07e83fa933f1304262899d8c5611924cac4c3098e26462b483b2931b130426186a7095d25ae02583808f7b184c09386e505ea0d843b1871d0f0e1f1409f866188820e4c31b45d18ba2198415846d780aa409a1d5c6ef1e9d08e60d19024802f25444c68995047200c401b8b5301e21734201801700160eac5b983b908d20fac3c087190dad0eae018803716a6100c00b83aa8daf3cdc0b28990847309bc12a89af002e269c4c68951080626ac13589950b9a08e401a8031006e002c36b87bd0e2e3cdc4cf8247062610945af47bd8a0a1ef42f9867b0b1626744b58bcc935f005c4d3898d0a0a254420189ab132a173411c8031001609bc12a89af0daf09bc28285cd02ca1b5c088858b0e2e19ec3de85f2935f100c4d7899f048e0c1415887470f7217cc33d858b084a2fc24d9c04303ad26be2128bb6935700c401b826116ad269e4ca800b006e00c407880f5134e2d624d4d0ef0902054c1a449a784d609545ad896b16a926560188037132a2d4c1378b6104aa15ac5aa499592a226542018031002e269c1d58b72934f09bc018825504c22ecc018856b171d268603b906887570eac4c84995932a00c42b485751339267e2128b98933b09bc12a8b9c932b00c42ba856916fa09745b34991884a2de24c6c03116fe26341378bf8931b00c44c88bdf16fe2544201800b0ad20ee423489950ef61cb45dc826b131a2f3a4cac951006200dc5b180f1002e1c4c201899502212646018803716c62544201801713220eae03b80f102ca11ac08887131e1a1dec1d5899989c20faa4cac165132310945f9498d84de09545fc8b9f0ad625aa3bfc3131f4d1d363bf874c92d70c4c12349638d4e253a4a8c23906d1253e2b5858a91ff15ac2c348e38c4a13c2454c569076d221e122888589d607b236bc40f0b9a03c40b28f370e261dec1f5846908d609545ee8b9d06cf15d41dc4239806a00c401b85130a220d9c28688bd0dae103c11c8bf9186609bc5a842398dae103c4428887081e08e2443c6d7081e22140ea86d7081e2214207839b110e03942e18a431c19221e06680cf1c1922167638885110d226e32b86d8910f32145fb8e1f019a03942e18806910b387c2d88eb28daf1b5c66e8c9704de301a3a8c467105a1bcc36c46d78dae2d845a9826f16791b5e36b8750905b119c30e845e8daf1b5c137826919151d461cd8c028e93084c4a946d78736333a28ec3130581145e1a182c089bf3d5429f85f089b301dc3a444718ea21d7c1ae446f8726353a186c5f10c560c321d6cf3f02c61ef438b8f36861b17340788ad107d10bf61c98c148593146c8574239873631da0eac39b1d69074e16782be83a318a486a41cf802602920e6cfa306c9072e7858730836f101447f41a180f206dc0d081cb039a141c0158403039e453445441cf8a0e00ac201914d136507364db89a0839706840db80790396141c0158403229a141c23741cb80f20684283802b036e100c03d81cf133a264407781cb1372073479981d28397173c077801f12a2072a0e7c0790342141c01581b7080601ec00f81d50472073c0e88a9b15b625ac0fc914e839f284c88982c9039e29a2164c0ef2226007c2e781cb03ea07ec0fc8a8515b6258a156c351225d08e688989f1138908ce3e1863683ab07548898a1114c907568898aca83a70d441a981c703e60d1c2ff82fc839b100c1a883530222057c0e941a1836e100c03c807b151e268c4ea81cd2226293c0d0825715cd074e1a485ff05fd0686077801f14262bac2e781a103950736547801f13aa07341638aa5004e2aec0e989b30a022b9c8a08253149d074e55d8a8f13aa03bc013840306a61cd439987170f4604440b38adf084e2bac17f85050b9e28320e6c01f0342009c077801f03a607520dbc07900f6007c11c81b7151e268c4ea9113004e03bc52781cd046645140ea42a98026028211ac5050b9e071c15787470e5d08ce0d0801e83ab08cc39781c709b61364157873b03a908ce39c87470dad073603c81cd1346444c527807b151e009c4a7801f06a20d4c1aa82c705922a94119823515d61944443860905fa231c18682a90d4607cc3728ae70c6614042b087c3038e1ae4397851d0f4108d620a8adf031a1caa119c01f1346074e8899148839b268c0e68355111507368898a4f228a007a0e5c0270a0a08d40e341b7847201e403d801f0056141c0e6899d132203bc0db89990396267c16381f7038e1cbc39c8747055e137c2e585d303b226ac01d8043134e0d441aa8443070a0ff427580130491072e0e58413082e26bc4dc86a513c1072e03d899d036e266407785070056007c1a8835306aa22ac45a888b0552072c0e3872f0e6e074a0dbc0ef0466007c1a8835306aa22ac45a81b7111508ce0778507005610342098417135626bc4dc85d90466267c11bc6511f3108ce00f82c703ee071c39787390e8e3c3415782ad09c2137c0ea81d9046e) (ReplayFast.packedGroup 6 0x273a382c1890982130c381c429096119f60dd81ab01d118b60c5811a8bdb0afc1974563883a26aa001c003132a158a210c4211355158e2f685630006283412e89fe8bdb158c512413d827a0e2c4ed4563800628342b1826f04aa299a2b1c995000504a607d81168007000c0948519885202c2270c0f50561075e28d803d040e075a26ec56b048d11b64fd8fe1141d0e9e3758f9706c104a61d3812887cf10944c643a7800e0e3c4f1412993b604a44eb878b13e6144426284c70e060e02094c9db027a001a012c4250961000e003800313d6277c01289d70252276c09eca4907322562094c38b13ad03ce26284c70a3614644e18fe113b5009626284c3098e294c4f3846b0032276c3ad89188033131426389b68007000c21680b0800724fc3c7800714ca006427c8025000603cc5828b0d080a17341b2876d0f421314263851b0a3228e47f08aee81e7001c27c8129073203ca094c025080a26843bc836481e7001c53280f2800724fc3c78019000e2994001839901e7260c524838b15e9000e49f878f0032001c00180f3073225f2079c78f000624fc00c800714920e2c5774003927e1e3c00c8025000e13e420283650eda1dec39c84e109ba024c36084c1098a06ac0d986cf0ac611ac39683eb000603b40798a6b154628a41cc898f005e119432d89b5022e29140ca81fb03b20c4c16282ba81e713843c7893f00321014012800709f20d943b6877b08d60fac1f3812901da3c3403b83a70e5a158c3b787910f461dcc385855d01e604f44cf85ed0d060e644b6897312ca11b4189800b048d04f603b84c109860164017846d0c5a18c448f90c7027a0efc38d849b8f061102236c5ed0cfa045c0af8097093609841ec80ad208903ce270878f127e00642028025000e13e41b2876d0ef611ac1f580f307ce04a40768f0d00ee0e9c3b787910f461dcc38584b908da00bc4cf85ed0cfa045c0af809709360f6405684d10e0a1e52236c78f127e0064003839912b9006600c8ad6807728dc7f08ad280332bb45328add080e001c03b86c10d9e274432d801915a60e4c28c8977136a28dc021803b15221c1c236403b936a28dc0178077012606ac0d980fb022e057c0ca89cb057600ec383c023141500ee16282f900de032c505809703f61c1c39c81d88033299456e8077012613140d581b3098e0dfc1c084ed001200ec008804b12ee00642368a910582045c0ca89cb8626282c12a8a5088db1cb407a846c936b00bc10e89a7809201b24c4c4c5098e29147f08b00927f02c4003842d15c20e545884371806e0dc2499c26115051e3e3c780b09097098453a48458ad616123c7c42f137e09844e5472d88d61cb23c5c26f137d1df62ed86ff81f60b0221fc6a3129d001e00389cd1369001e05880070986131c20e8427163e2ca421f89e90dfd10fe262843f15ca131c1c08afb07122c5237fc007016210bc4f784c1098a11943288ab50272262437f84c3098e012c57d875b86ea2332393c4c3098e3e0237fc4c3098e279400380b1084e2ca420e8b1f098a130c2358918887f02c42158006816717342ca8f36800f001c57280b30ba22ca4058841b163e2c5426184c71f022c1c235843e8ba300d4212837114bd10fe26184c7120a13041e8891e8167001c57280b314922bec4da84c1098a06ac0d984c3098e117c212841b085a2ca458f89ef0322059421f8b0708d621141ba884a887f130c26383b309ce4442059c00715ca10fc58380b3084a2ca44da81ab036610b44f7819102ca13142638835107227641ba8afa887f26d44c48019000e2b940a18b3700ee10fc59480b1083610b458f89ef0b9a11ac07883eb00b611b63be86fe887f001c57283e58982131419cc42508bd050e20180b18982131422f4007966e001c20189ec800f001c0158a20800f2cdc28183650ede1e8c00385cd0be22cdc00380b102160f941b1862b1f7a050c21c41619fa218da0a1c4c10b9a140c1b2876f0f461dcc38c84c31e6e17cc095c15f13e102c659b80070b9a02c428183650ede1e8c4f781430c5617cc0958a8d1651050e59b80070b9a02c428183650ede1e8c2f6812b13de19ec59484c1098610a4257412b88d619fc4fa8b06800f02c459b850306ca1dbc3d1876d0e8e1dcc26284b909862c7c7c28a9d000e29944f740078b9e1c64281876b01de17cc2f881450ba20ac4157849108da0ce4092878b0f1e1d4c3ad872921ba001c0a140b1966e140c1b2876f0f461dcc38c876d0e8e13142618a87163e3e1454e85cf134e2ca453289ef0ed603bc2f88161055e02c424b85f28163130426284b90986131c49f8933025610fc05887870e4d269e59b876f0f461dcc38c8503152a19ec20c84c509863e1454e84c1134e12cc4f7815f0ed52a5659b84c509863e1454e8a8f8b9e17ca546c4291f792a1e59b850306ca17343b787a314d31304262899d933a17c2532c41f134d27b620b840b13da27ba52fc6c90d82130426184af0962296e0c686aa94a7106c26184c507f63edc161c4e90585292626284c712d5290e380876e945b13945714a2b8a223ff2513c8c3104e123446049af8982130c4d74a1b8a2240024c6c4c1035606cc26184b1131a063a50bc511142710941b449cd939a2882508c41b1fad283626184c7011e15d41dd4a038bb60b024fac995166527c633d84b493db)) (q (ReplayFast.packedGroup 6 0x16bc6664a6587fe114a4ecc9d914c93c1622d836a9dff0f445b14ed58dc61342767cc9713313a5e19783449cfb039407483c9037e299a5eecd1f17ba2daa04ec175013939ee1118b2696a73e2c5a98b7c9a8f002464b4c3380da1b54369800f1ec230cc5994bf38ca2145259bcb371f152c565f98b1499af10948254c97810205d40524c338632412258acb151ac92fde22a837e97e716c45f9446f9aca11bc5be4bf38b5e355a588c00b16212f7e1c68d4688e311c486e4bdd871a34820f2cfad06fe112c0f282e69773070c27384e50caa2ee25ecc319011641225ebc319048d0586371816097ab020c1424bd38c2e0dd42204bd1895a028a5e7c1b501c12ee60748bb7817a16a25cfc0bb166603a44c68313034a2752266c4cd1ece2a825b1c6eb0f362a825aac4a70d512c260c680a2948b29145848b6304ce34d468e8b55173e15345924b9f84ce094467984e715c6020c122827f19ca07f443a4b5584ce2d520b0c16109a12e66328846696c7099c5b14b7f8c2a18da5b1cd350a1a34ac5b18af1853a2bc25b9c04b1f592d8e1118b5b96da2d661cb8d3096ab16c46984b2982a20caa584cd3716522c225a9c38d1a9d2ca65228b291e32350c6b28b3984462cde5be8b35872e3562599c0bb05092ca65228b271ac916d63cc87a70b692c9e32c8558964b0bd44634b0986ae349a565c27f0b51291629a84e70daa2c2456585af04ce09445718cf3010609142d3827f1e3a08a46978a451a6225946964b2181762c7e0df80e895972c2429a84e70daa2b2c2898d3715c6093467f8083048a169c13f8229148a29e46ac4acb961214d427386c70da634dc5718515049a00d467f898d01062b2c05080a50452037430780df02a2430c07f832a963b020c0504b158b663562588c00f00d12b2e363803515962c2a586c0ff057d2c2e19690c102b20292584cb090b5e2bc2584cb091ab216cc43a4b099a6e08046768ac7049a33fa583c02d01412bee0df818e95e30a6443a4aeb80960e0a572c74705612b8e571826704ca3072571cc1104d234da563c4e709ca2b1a56fc0bb15a306fc0704acf81de3c4a565c27f0af92b1e13f81ed1587003c1224abb84fe090a059c40f0165296636390be8e1f0a7c387491989ee296227ec40912310eb627e83ac957301448354ab7a1b6435a55ad1011f7d27be29089ee955f009c0e348a5881222921d5c3510755199615286649553030c76a4a2f844228ba267c629099d174621885d08593081c1644aa58c4243f2551c41f1f612a86375835c953f02f47ab4a9d89863bfa54dc25f0496367a54ac1a3035e039a543c25f0496367253cc38f072a34e253ac34714d70d3c0a8832e94cf00d48074953881e254a532d0e10412085c5bd4a5f90de0f644394a4589ca00b402580a501420e1c06f8a3d81ba3df23e9c083008a01243e98a39a092090208fc0f7023d28de24484cc946700bc08e4a2f8a1619347ea4a298a42148c36c4a258c2a0b2a510c08300fe0a224ffc153090127ee018806893ef1b3436385e71fa527d6029838093e706b40d2819093e3004409790fe93df159428484f093db14a41c149e9809e06f24f3c9e7100a0f5448349e787be0f443fe49e593ca0f7c1ee880693cb20141f0892493b3016487089cf842a086c87149c7837e02e40de49c38822105c66b49ab939e26ac4e38393138526ae4e789ab17a60e3c5ea49cf93b2271c4e789c293b326ac5e849cf938e0e6c73d49c393863a024e3c397138d27361c583951a8d272e077878a938f0e641c68e9693870e6c1c88e7c935726ac5f2838b17ad26ae1ca838917b1268600f81f903ea259a4cec5df0581266626380bd037926562988f78899f107486a4335866a20a214bc575011e12941dc40d98b3e13c2055c29701560f8c06c84ce93271bac7b4498d8106091a4c4c6bf0d8e1aa24bec1c301cd25961df890892a7009c0594839898a20e2452c0f111491f0e3bd83e88f23061c04190948f1f176c303478b804e3cd40e34779871e2b6201dc77905862b641c7803a8ef30e2c01d446d8f061f0a09ec46b1332268201dc03b02790b0e21580b082871a9c1a7413d898a131c236403b816200ec3c7813d131217344b2878b003a084c27d84c1098a100c0e387330f46267209ec9650f16084c29a82c301e6050c217813d045a217a161c9650f1604e43d78778807700ec2b18988807713142618f850f2225f44a98403082e0fec7db82c30075254e4b2878b0426254c39987a30b9e13ec534497d8a6a2994079497386861ab201dc4c5098e00ea4b6c5131da125965248af114921b0429a86d30b8e29e42d984c1098e23441e888de92c3103c2f8493f91060f4443e4791898a131c3c8491982ce1a0c05947af8ca227423d5d109038d1e465498fe1145d1e3e26284c7147a3f8457a478b898a131c4bd8fe112c11de626284c715563f84519475b843a3ee2383c4ef09d2162a2bec083048904f6328813c8ac308341098968827b1304262842f08b903ce0018007132603cc09e89f28abf0b3c15e44e38856423a09ec13d1456275a079c56113ee1c1c2af8007137e13ec07980031326138c3d5813d13ae17444f589e30cfe16b42be45618006264c003813d0eb6144c4eb455f8abe15844ef8a0d138d1d6e09e89d7006a1eba383c4c5098617342e789e71f0a) (q (ReplayFast.packedGroup 6 0x2bc2808c12720212f965f28219041a2dd2512c12514492f966ab820b17c940461ba861308813cd6478882f06762d8a782c6e709a134e624e84829a5308a40ed82ff045932360e58b530a12144411481dd0b4e319e4f689aa98470e641c98d38973f2dd469d83991aad2c9e29c85b4914f2f640de41e580560d920e5c4e516a6169c0f28af11ece097c131824b04c20a740e588a715d6088c593901119052c9e10e8b330b4e019417584e701be020c4c6860f02aa3cd417f8f051e5d229e4538b270451229e072821f09ce153428686cd173e42945e683971cb5072e14e81e504c2092c131825f1ece2bc42728c8d114e169c86b8aeb18ce13942d390d715d602ec13b81f309e6142c286854d0442308c59981cb0386019427386d50d8e1b4c041898d0c1e05540de80ff0b1a34a419548a78d7e3d9c0f2824b04c6097c57884e709ca1b542d488a7017a43540e184d700ca039c2be8c6d1e9a3682646cf67053a0794130824b04c6097c57884e509922d4c2d390d715d6308c633c22704fe36e46d6838f1b69308e27285a721ae2bac13b81f309e614341108c8d0397308c63381ca991b435c1108b330a9a019405d85a709ce1b5436386d301be2f544c6860f02aa06f407f832b191a3cba86bc225164f09fc59350d589ce2c9c2be80e4964f2e745938db4a18f03dc09b50bf863e06f2852cb9f1cd5428630a82f10c6d16d637385b509a14256375904ea0d3040c0de4c6d817a31b2782cf050335413610e81d1026a0ba408387d70476183a822c6e707ba413a636c081010a266479f83c898cf00ac0118c66839731b44d981cb038d4046636838f18e93f8609a82e696832d04616839318613efe20d836a9d6300ac0e34e99802201a25f3cbe71d620e4c74c4b2787360e5c59347f98ff20f5446840d787be1b8c06b4fb78d8e1afc6d4c3430d5d035e2688f0301ad26ce28f89b297e706344c44bdf83b60bfa18ac10306292ede08083fe964f36e42868da8833719645f9416b833605aa522c38301860a123e9d00100aa169c4f641e583ca1f4c5228b2715e23d9c0318fb704423edc2a68bdf0d9a2edc0d2904c9f6f30cc27384e50d9a089c13f8abb0b5207c418980bd05ca06940734bb789ce13947c78bb69f2f119c232841908a51f4e57881e5164e29140168fbf01ba037c7cb850b0a1a153411087d316a632365ec8c8d115d3e5e0f28fbf15e2018c59384e709ca089c7cb8b53044e169c13f83831f6e0e3c8524fbf948a42540f24fb184a233c2767c1550c1d34a635f846508c6135c5aa8d19831a0d3a646c4e71d9e424a572c02d208a00b458e82848fa700b427386d50da6349c6948d1f04a233c44c680830fa60c1418980151eca34640768c8d0b9e3cec572876c9e33085c0fe8cea9cf71b948214bdfa1b2349a5eec8c705e222b25dcc7e90fc62cde1eb87e683cb2c9c0f28225045a14342738f9717722cdc5634bb984fe3ec41cb901096a70a744474ac7853a3c620f2cb271cf62b1c366850d1e9e169c27281e516a63d3c2d38e8317722f7c5ee85b11fc12b1e2868ac71f7e0a745b288649f7f347c5b583971a452f765ee8bdf0b6224fc5b2c21503fa2d92563c4e7158e3e5c77c90110712429273dca45164e41a47418f4f1cf63efa834cb6b1a4a0e6c6914fbf8f5a3a0c7a780bb0b4e2c540748fe10f253e666b28b7d0732350a73dc6bf0d9a196c2fe8b21069d30ce7cc8fbe964f2c9c73d8c329d9f3cd44c64bb7976e039a619cb271866428427280631d9e2adc73e8b15071e41a41c185a7111d42be212836a9d9f291459390a1162a037c6198065043a139c27286d5215e16a42be8f691f6e0e3c8528f3f1d9d42be2d38b3301060cc435f90af1e9a135a857c2eb1e5d40468088d42a14b33dc1288d4e813b020404e50a1964e30cc8508a44a147021405050a1843a13948505095962200b404e9094a1432c5478c85a721422adc73e838f15d641a2850cbd9212b2c4436a86d3005a1e34851506b808e114a834cc1504d2353a741c29d1d053c2e0168c96986741a45228b271e9e02ec2d382eb06623c2c06f802d134e30ca785cf4f01762c5407381c305323c2a834c06f164d411605f80a09cfb35641348c16964f3d9c73e8b27166f143427380e50afa3ec47b48b37072e40461288cf4964f29147b38e7d164e087c2a684e70d9a2e7c0724f4f853a404273ecf67148a2bc4273822901ca13943638f4f0b5215f405e80e9034606fc82285151cfa01540f882cf1d2d411632883451dc60cba813c15d065d409601a8c969f6f3edc6b2501185320a3c42a500180aa07b27f3cb6504022dea785c93f1e153f862738bb91f2e0a6449f4fd18af621e27dfccff049e30727dbc25119f92f5605f8bd49f632df47d1c25116cd3e66134825118153e5e6ac8f6904d209fc2be8c1688e31b942384f699ab2094467d4f67853a3cca5efcb7517be34ea7a7c5a70452077413f89ed08df11bc1288cfd19f60e6c5b34b558d8e1afc5aa48ef824e04944774bd9835e2f641424f3f80a6112c1c24315862a0b0279acf35036a429279ac6d50da61b340de90a105d13cce14d87f8914f0a3c453488f851e223a797c8df1dfe234278cc29b051e1fb2785cb6311053a0e14d82990fd133762d78e82998b337478549c3998a270c66f4cdd8b6616c466e4f0b999e) (ReplayFast.packedGroup 6 0x27525e7c1030c1d24be232813505fd2106420892e973b14a41c34b7f9cd616bc7344b1f817a0f2257bc0510cc12a1e2b78248926f3b8c11449098a163692475c52906fd04c60d28bce80af02e40988056905f139441748e5801e00240f08f0100ad22de0d28ff4866b0cd445b48ad8a4214ac11448a78a123692417c4e70b511f0636386cd0bce0fd400a46618daa1b1c36986bf0cc11ea6040807f03791e7e36a86d304fe0a0445347898daa1b4c09d8bd30f811da63f383d10fc51d5602783828e7b020469d473b91d62df2371c56f048911be237824b04c636e46d6839317391ae604581bc8cc33ed40f8463382de029230ac1a32111184e2b68f708bd72a1c698824d19f5016e147805b1111172e25390f6888306947dd435d85ea1982184c48b118108ce6448251193104ee2b7824280b716740e5823300b62d5439d859d053a24ac2ce829d039608cc02d8b55061223641ae902b02750d762ce8da50b4216942d386cd0f3d04ee17a859d06ba20bc38d813a86bb0bd4087813b11d10c2614c859d10e908ce14e82330b3a24aa119c1cb053a1674721805b0b9616942d386e505ea0c24220893708aa0dfc4a1901106ea43f4119878900b20e643b480e506ba3ff41338e7e8883115417a833d1f1a1d8c3e287870dca167448e8613024e110431b839320850c260e5859d053a0a646d28875125a167417a86e50b4216942d386cd067a3e343b187c50c6617ac45690d30c2a23a4184891c8c67167448a45cb8b3a3d9a02dc29d00b6167446f453783962d52086c57b119104161e988ba80b7231c2ce85a703963ccc14e810503e6043402d84bb87a2242202dc59d05ea02ec13b86d30b1e016c2e58fa080b7132402d410d820a072c2ce8da5099216842d285a70d71041614e8f2e80b7016c79a8b1f11c9016e76a87970f8a1b8c25d8615020a1d545bf863300b61ea429b873d15ee04343804f2f8b3a0bd426485a7060642547974f33839616746d28f330b1e0d642bc8263162943561288cf2a16b09846244c55a1b2315264ec263049632721f9c4a307e542560e5826704be2d54693504f824e42525c3cb870416339a826c5210aa93c967fe89aa908f3c945bf47538d42162a392c4ed09de16a2330c1270c261b9419f8f8d20861d8c3c387c50cc1126609a846282771b9436386bf024a211c09d85e90ea505ae087833f09323e343b187670e3a1c940b54847824a185442344a189423db2824c2e505c604c40f6503582b209127fac1b501d13eee0da80e69de71b1c36682b51de60ba27b4c2b51fa53bce0d6832e9cf700cc08b4e438aca16126dac56f0af905ae0b5813a9b670e0c0e84da58a4215425aac5650b0d03662d180d8963f016458f48ad8dba17ac31943f387e627fa3cfc30908c51d4e45686aa8e7743cc5aa42338466404230bc2ed0c2d1ae636684650613076c165813515d60ba46a681d0859b076c17c8fe08597076c114410d8c2a049417a87970f2a1e7c38e87530f8a1ae43b4813b027e0b3416590a106ba043401e83090f521cec1584d4d8bca13c23c9c1db0f2534ee0bb80a48f0700b403646b59a9a0e346a042338c261e0c11946398bb2182a31ac6390d6a18d2675c6130c6d32360e5858697172e2c7b44c33819206f2613c3430d552f4e04382449717098c5c541cb851e072c2ce8888971736d41258d58964f07241134af7867a2a8617a8b6287db11941f68466928f08340fa8b8a92833934721838b1c7524d6078878a91e7106c22943ed87da0742478d0331fe923be10c81ff041633aa475c24b173923467798c32915b1c74198876306b9223e0248068909b1294814484795ee18ca419c313048520ae14c829b051e1f6a408cdb307323692406c13505d11eee5ea90488e3720ac08788d8895712ac607824b184d12ae130824f19e1126e1278c1286b30f7459341cb95e20a7464680590396142428786bf0d9a0a6c24d865b05f20bac10e835908b223bc09f871b0f0612ac2d387bb101a1fec5e988108f77019486b8588895732340e584e709ca16a4563806520990d66284850f0d9a1afc32d82f900b2223c2d388ad024a0bac09f871d0ec612ac1ac88df11a20f4482744ab85d62a84492449b853a3ccc14e8c8d00b2072c28786c70d7e2d4c05d8847038616242558b2509364354356449b8b4e0cc43dd89351282049c1ba813f20861c6c35a849a8f770cc43728e7b206a076c47744ab89ca169c575850f0d9a34ec22a8bdd038613942d38aeb0176019403180590f76048c0d6812f095639ec49544ab89d21b1c35f833106660cec3568fbb09560cac41947bb89d21b5436986cd08a6040430787bb07fd211e5a9829d191a072c27285a715d602ec03180590a1e1b3423384651a76211c4a290b511e60bb40929094908f211c17a86c70d7e23c40928e7b06620cf419d894721c62132423c2f50daa1b4c47283d121ba23ac4238125067639ea472c2f516c64254082833302463cd447281bf218543f609387212021133624b833f0999438e25686aca1bb06fc83a80e6a06b1b54369833117b240d482150db85fe089a30bc12506ea185c22087218f121c8409f50d783863e3c8158bd5014943562538462a14b1afc26b504d83861b5405e80e718da029481585889a7714240ed904d044d27364e68d3aa09b41345994c8d991a))))) (q (q (q (ReplayFast.packedGroup 6 0x149c0f745d78bae175436c51878cda0cba8c2c6f31ea1460e2848550a3031ba41ee879a8c37186c30c84f0a17b0d840cf87630e3a42b2842c2ed210a42f280dc6f31fc618642fb865a81b7406c06d517f8dda1aa22dcc6b70b713bd60df8afb0d4e06426b6c191012606823b5c5030ed6173c2ca47db817625f2149c7db10aa0a4c3f442059dea35b4108820519c145f62b483baa2f714b436c5179945215428bbd1770ab11f6e15282950fb53a1e36b828b0b4e23aa4e1c0151fbe01241454097812e3a1c4e14d7183ea08246b847f98ff21fce1f083d30fe545de11285270aa1203e14d880e902b0a6c40a4e91866622d2407c29d101d025e04b8e90a2eb13b43aa5173971237d470d8417195945c62098df295fb139457e4ef59bae3bd4681516f870a013c788516d9bea383c2068cac806f00dc1b551678ace16128a7c4ad0d61453636386bb0b81407636386bb216617027bdcedb1bc50c4636386bb0b8909ee2a485431ef10676147833304621ba42c98f7b04f606741884f7b9ef61d7c80e50b38a8a152c7bc403b8076001a800c54f1c8b1bcc2e34e398a4a1552265c6e70995389607880ef1c49363629089749887310c12a8d8c9283250471c8e3f071239124a9c50512a50eb601083ac957303fc55c4d7b91a235ea565c56f159513fe28384fe90231bc44084fe18af2453a69cc66b1a71229e2dd88a6859b187c1664a2585e2289255dc56f157527c631089f087e719bc1f9484d8cd62132629c6291fc12a962989000825f04bc5524c4d868642ca625cc53189a0e2c625506b809641aa778c02d1de11ed63da8f049adb35b40fb8d128fa714ac3e94fc98b76459a77ac1fb1ad13bc681580a4997b0bcc65e4cd1801a0044036427184e233426bdcef11af63bd412a8c449db3148428685549d9700c485742719d9609c21d9c56d076509c61388c1104ae30a2138c26f04e112ee7e48ed9097544ae02589eca01714242c3453d8a7a16d27e4ced912493afe018912a9aef0e241ca8e5e86b71444888413f827e402c1ad4d3f8a520f045754cdf809238f204bcebf081a337a002c1650222001404b493fa29a34fc7e447b78f6e24fa5c4cb89196610446524b89882a104c6fd42079712081c10981f91aed23be29581ea8f4b23bc3d243a98752440a87fc41b06dd2b2e2958aca9af73bc412b8ef484e309741388cf299732ecc1098d14971b2e346bd8d6503f22fd25c6ccb916fa07ec5c64cb9842632e27f3c0bb01c53ca61d4901c99db375c6e58399174533a64178b548f6f0f4c1ee887a87531edc87f407d80fa0ea25c4cb8916f207ec5f749478a222d52103cd61040e33a2477c8ef128e3f9a65ec2f510ed32e667682071ac932de65b8cbd081632e25c0c20f1701394e2828e2089ff13fc27c8d649c8313ec28085071d1d38f629581ec9bdf3ca428285071bf52ec65d88417081a394a5d8ce41081e38f23d2c7a5176237bc5b447a5a2da1e94670516d842607e46b6516b976208445b4514da29a3f22653cca7195a32940db8caaa29b103c20b8df2839f00340e74def842607ec5c04d738b9a17ca5c2cd7317962db40fd8b849ae735cc69a820719c935ce0fc82131ae5214e147885297532ecc5c7cb6904ae2e3a5d3cba91be237bc5d34ba9a29a37bc1c48ba8a29b45345d54def87220e5c6f751699c16095c6c351678a4245962848554a2c736346f482531a2545860e884649bef37dc8afcbab1c1245761cc8df09bef37dc1ca839b174d37de5d883971bed456e45b861501d226643aa50e7a1ce2ec45d4838b174d439e8738393073237ba8acc59f1ede2c7a71dc3d310dd2e5e71d8bbf07323932408c4a709ad14fe29f853d12551e1e3c38b9317360e545cb478790220e6c3c35157a2ae2f2c5e18395178d455e8ab839b0732395a8abce59072e39a28aac27f0dc53eee1e080a68bcb17947dd51538a02071a8a7c4ff1a8945361c68dfc9cfb37e4701838d176531d673e826318e9452676c914585da23a263acc7504c239f28a0cd0d225f09bc61e49658b5a25926c7cd8f225d44f66898d8d04ae387287ecd8304ae341a6c2cd0904ae3612700cec921fa37dc1c48e009d9337c46fe838b1c11363e7648d8f04a6345289bc2591d96363a897cd811bd6095c68247b58dce1ed24dcc6e913724072896c83f07a620d23cac795016b3dec05a4911891a2442479c46711e6119271cc941072a0e3c71c4cd198c6368412a8d36866f1b9419b836087f704041fd4bb78daa1b4c5db4cc399a2102c661510d8a0a05944a951038dd20d82880c45308c908d60778234a1ff1ba42db4d3f9a7e32aa87ec38f072a37ba3cdc79b1ffd1e1e1cb8da68e471e1c391501f8dd6407a81acc93206a356a450c8fb046222821f8c46707e21192543c6d50da615bc1248a87010e06f219bc3370c69313e62780cd177d438e3eb81d083b3010c0ec50dd8852119a86bc2cf0459434e25386aca12b08b416a8228915b08a44568af6a1130fd41fb84609fdf14e47264e7f9cfe005257bc6d50da62bdc7f781f0a02308b41138ff5805a223a7ddc10707fd3e3624e86a89e6b00b40344f338952415a797c1a309ad3b56004913c89c3173c2704ecf832a10a40c74e7f8daa1b4c07f90689b7305647674dad838634ee05e80e699130b9410e82e8950f022c54349d5843a) (ReplayFast.packedGroup 6 0x47563488a2c902f216c8ea8817154a0c0c10051d5902e012c2928b731a7a1e0c05e90c91f9a234278cc6ed0cb617fc22f4d718a5a187489942019ae23c6410050cf8096433a40bca4900963d3c3798c330b8e3bec2e2852516e644cc05e8fa50ad21e0c86480e7035247541dc447988f210e20a0c86310ca050440b4c338b3644aa5cec5650ace1b621c3c7a918650c3e84d8c53173a0e1c145852d061d44de2ce9136a0df09f483784dca40b3e84278856b051142fe16d90be9277212449d84cd1279480e83881bf037a039c04c8f00a40315942b58740a3ff0a6414e88829663139c5984e8f90fa0f644414e418bb20ffa1d8c0c1076113fe72084ff1a8613d46a04e818bee17f42784cdd9d0216cc66e4e819d0216c47474e4f9a46098c7274815853a205276dd09b1e392dfe76d8b7ea3fb0914120857306551fb637991e48e4315ac390429185460a4415087eca3f702f405b83b6a34b10ec1f442019ae2338c1008d24a26f1bbc2e34d71841a35c2871ca2101491f7e17787dea1a30bbc434506d8d7a411636685c68e431374121808705150ec61d88f10824f049c39090f09fdf3d646df4fed81760a2a4a8c95106d53e9605e91ca9e0b15ac4c64a1387ba284c7824c45a34617f47c34a138f2e1dd41ee90d091631bbc7f647cd86623e943e691368f630cc43d8825f15c51ec63d88d1504d63112406c629101922161dc86b711091f162a4861a8d6f0d9c80183b48c6b13b427485508b570124110806c89a31e041f4439f8a1a284a1acd0e31e790b3612080c12349058602c904505460a5437580590992048c09283dd09a22d8c3cb83310eea1f1416688c70a7205841cf86350c221adc1b985e906b216ac7cb85790d021ac445842cd88ae0b3442f45ab852a0a8c09183dd0b5618a437583dd09a21e5c3e28b630662016426482cd118e119c7cb8539099e058431a86b706b215e434086b111910b3622b88d711161344166879711561c74176906c8b5716ac42f8457118e0c0c2ac82f51fdd47e621b8268a0c7131483151f789da13a42ab51f58806046c8b951f389d2160a8f8c50f0b0d460609a86291e7a0ba40ed8302914f070c04283cb0daa168c63646e18442229c1454637837e064a07ec02f01f916e637087630eca1f143d385b90c6d35a615191808e530494394495b803e256c0ff8a00996f0904121801323e11ae612080870d7107e60fb81f917452e065c08d6897632ec465b51f189d613bc1609048a18f28b42ab50698bca0742809c30305cd0abe314846281eb03d41574fcf8d9a337c1734b2f8ad20ee2595c54f0b852c6e72c8e57071e3952573c5470a9a13c2570d0c703792b2619e833311f92a6627584e70aa52a0e272838494e713ac273855094c30d5437b859d0db1293e1a9812d20d2287630f82e494131b1c19549eb8a1a3f3a4d1d071031d24ce7e985c084d329cc4998ae713d6444c13489a293d724cc5738a7304a2293a4d8c0130016045a499ca732216293c1258a08922f1b540dc8f108e971bcc2e245f38c9a404a26fc837122e125c489443f80ea1bea158c2b114390c1626284c702b50ac68fa83050562143c541825f087e2b22158c2b1060b29841258a8285630ac449989b085632cbc4f58b1b23e647c404184df0e962a64570874705620c142f94ae1804e141439781c715060834131800722322caa3a5c0830e95137e04191f315c2137c54c874b862617ce26e91f489bf27ac5978b1b23e247d420b80270a0a137418282b10e961d1c39987b9038e17cc2f884df03e619ec3158a2d1a7a001a4f5d1f313d62a0c13091f68f5714143d58d72a3ef26c40418aff80662bfa8facb2b04c62a0a8f9cac904be2a0a58dc0f101de2c6a8f8c5cf0b9a2c6e54c89dd163547be078840f0b9a0faa8f6c511224947ae55280c71da547a60a981c1093e064a300cc4d02a23ea40c98033210517e630085f909e1479e1aa85a50db147967e985c682b714941bf415782b6055a8d7c02d235d478e2858550a3c30f1c2428f10a3bf149489951dd8806119a8edc50b0c0947662d1837b0799475e0b98118a37b143c8de51d5a39a1b647888621075e13c20abc157002912160d783c30909474e88880e4a3a306bc242504181b20f1a797c15d208134e6378849d1e5e34e28e7c485239b19bc33984f0a397166c78851c9817a0f328e3c08d07714716291862109e1470e37785c4a383012c79a505d806241728dfc0c5002946f62b484f0a377188447151b989d6161a8dbc6f30b7d46d61e18754a36703bc1638f12a363037c4cc4fe983123fa28d7c085002946b63d480df1e6946ae03f80851e2146a61088aaea34f100c1b540fd81fa00527a1c6f71e850dc62168370855f174c15751a58276260478851a38bee17f406c51a186a6187c36c519d8b3a40023edc6f7202e1f6c7a88efb0caa2884778894e86cf023c1b34ed380aa46726d3c5490a8613c26d1c61d0cb5308e37b859b09ae069c1e642a9801a0aa25c9ced303e12dc66d18da707262e4a35acb7118461ad28cfc05f0fb94676298838296e32dec5b7838b16e142ae18d90aaa3371674793918da31a0a1a8ccc4eb09ce155a8cbc5df057917762f085dd0db1465631086d90bc2114a8c9c51106d946464548f1d231f02fc144518d817e091a8c5cfad0a4a1d5402a8f26a313)) (q (ReplayFast.packedGroup 6 0x6cc0c984c3098e3e0429a830b087a276c55f8af502ce452a21ec487035606cc0c985b5077e10f22dac4c10986131c4828907091a20d221ec9e3090e06ac0d98193087a12e626084c3123e20f42358167158910f629a8b0f0986131c2358921120a16442da430b8d9206cc19684870356064c26084b9098e277c5608a57160a2bbc0b38839106220f441a883f087a0c2c373824d07ae164478748e18a22161a414c82911c11f2600487c893bb17342e78add13ba2a4244bc3ff0bb2199c356447986d60da40048f4888eb11d423c449d893a43d244ac00b00cd224e01690069043225c44a889310420a747ed5215844e01ba909c02d1e6a005406f87a89f3b03c420683e89487140c208867f14863e7246ec41b1f650c2618488c2905320a424888dc9adb1cbc8a9413f901a0bfa092c125027d27a60d881a91ad91836285860c80a7014c4f45211853a3ca2907d08b032148368388190a40f023c2ba8244a3ff0ccc80f513fa27e0ee42b886ae966f2a9478b8ed287b70f6c59b51ed8ad21444292836d0012002c1c1838507720f048e291cd1e721b642a886ed23d90fae07883ea8c6702043194f2f9ee23cba8c7c6cd0d7e196a8bdc4f10f66154267dc54f052530be294917a983f307c1258c2e983f33ec1278c168d6f47fc60f43b39e3a1adc1d9918e81232a5404844738bc211cc20051ff84c2098c643434982420d22804c3010f5a12aa6c6c6c70b8d205e0d88816839b10140e641f983ea07e23cfc50b1b191e263cf878894f30fbc53c49a182aa40224adc9a112b546a627d91a8a2b310ac8984a61898229826d9c08321550ec62cf83b0800b0084002453d87ba14f2670d15923911e262b7878894f313b46d949cd94f2273257bc52b15ed11c6176847084072e046708d0304062da22add1691a19052e0a5855a9f2302f47884c25984a094c60647438b261b9c7c88743053d47ae8c38344a1d3203423150858dd2421286ac45b060542960d390a4a07b196411240ad8dd602b481e50d1a1aa34da85acc11049e33ca614c24b04c230a2644c0bd06a604d43148c8913322f3c04080e6a0fb07042548190988b3114874500985660cba7c1c52704423ee2715c4430dad33ae19583270c9315cc2be446d99d611b4878463d8c7a192436c4881806201aa43fc6710cea369a2e9cea90ba638aa149c59b1c890a461488292903721fc40d84cd11013c0e09a86291f2d3bf628485829cb33bf45e183931cb13bf61c6838b17951e6e375879a9d631bcc2a7865a9b57368c22f4b8183f22e026bec6c70d5932461cc8daa988b3c0c77e4c358c3e0b9a619c6c50d5916de14d907c853f0f8c14f85b695ab12b421c44ab895622e249ecd7f1a06095c6ec48b99afe340c12a8c36910b1bdc2e24819817a0f3a40bc1b30db107360158507039a1cb23a7c5071d61147e28185cf01ea1d3c3df8ad4864b187c1714321864a0c820ecc51f03b1081636286aa8403080410247db8b3a1f6a359c2d703dd12ce0af84b4861f35f461a82551a0105862068eb881af166c1e340a9818e1aca04bca49102e0d5404b8c3301ae02a437986d909660582054c817012e30cc0378141110a3f6477c8ed3067e42640548303061d1f7e40c8872861f3cf4189830f04ca0d5c607430f997a347206bc52d240e2bac77c909a81530a6440b80971866292402580591172426c44d8fd916e60e0c05484e509d614b48cd83ab127a3114175830f04c2324486880d70fbd311612f8c4505361f9a648c29b0fd5311614d8eff0fc524f637b9008917322e440b81411df2025c61983551492481c25986d90dde47ac44290c9067e14c412f826104c624f426e834718c524f61758f3d06260ad463182a31a7a31945318c609173205c77c814111723e0c8c048b9812e30cc40b8ef91da60cfc44281411e7a4264189825f216912ce61988850ae630cc259888590d620968f58288896714c48648a59048d0cfe0258782864b0cfc4124321917220920b0cfd900dd050636b909b12d5025e04b8e390a1215642929133009611643c1829910ca47fc1ee8c74812f205c025920d00de1b5c77c881706423e0c8c0832105d63b4c0258a49102e1b5c3e98ef92006481c3c18dad00da00bc864809706aa195c36c8573048e42ac1928afb00b2218c432814102c10c863e991eb1da61b5c77c881706aa31147888f3d0096292480192070f0636b40368031005e33448648531088612cc84c8355056a0c847e186d9127a1be2259cf3d0966119c44282b506423f0c90986d8910b0b042508884988b012c3c18a949137426c4f6828a90931a6c34786d88547143c90240978546025a259c6ed188a368a04bc817241e3b4c3e991eb00de29242988ef9240e1b5c09a804b0f0601b401780310886484422b909920060d5411e8097037a42fc192889b1439025e6d681bf242a287417586510cae1b647af866d0966237c4248c91041a025a90ac2b5064213c436c86ed127b19242c48514909324f42668848a423483c36b84431da601bc02587831b5a01b4018802f1df2481c40b90030fa614c41aa8a4908ce484411e9181056a0c8427886d90df2484e30184390d361452908d20f1da6426440b520f902e012c906d09b13da0a2c05d806e902f205c037520b8bba0ffa904d20705cd206640c84cd10f1481e29686292265) (ReplayFast.packedGroup 6 0xc1fd44c380064652260c003133912ce0019178895f000c3d4443380061772210c0030bad0f9e0018b9287cb000c8d0411f8006047a1d5c003138d0e960018a288743000c1d5437980061d421bbc0030bbd0d7e001835e8673000c861430580063d92080c00302010bc6001908a8587000c83042b180063d82141c003050506f600187b28377000c7da41b380062ad20d5c0030c8505760018f868257000c798412780063ce207bc0031e4503ce00180f68167000c36c40b1800606f2047c2eb139e27648b540198006014c1c1400780063e9c9038575011e00d47b78a67163a3c748fd90ef02ba06fc78a90ba800704ac00180070162006426380f316e60e244ed4007800602c400c84c50986131c1c4839512d6001c414887915562c0428184171e760bc43b78a930f463e1457a85cd14d102c609580b30162278a059c127142a20a4556820914f902c60dd82b10162106458780f10806000c0148127142a21e458b87ab0cf602ca093c4c50982117c0018007098e131400c896b071613e409580f300b206ec1588403084e10643648b0115ea1db43b785cd0ef61e8c48c8f9d024e17c2059c0030a0e06ec15884c1098612cc3c540758bb61472039c049044240c2001c00303760f94158404387c621ea001c01914922b4c0018779000d000e0dd82b10982131422f842913ae106456e80f108061194315801914922b4c0018aed13ba130c26388290086282c1bb837506f2141401388cd0be21ee43d086fb0aba01cc1d288388087000c5768aa700ea00645248ad30086233a03ac6c10d9e2af40034043898e131446583d10032016429a83a10eee1e64828403b89da13a42aa400390f20b0c00189a50e4e2b5c00c81bb05621b4c36084c7000e24144d78a4915d22b4c56c85bf12c9000e0dd82b1084e0b0c02185b50006008401d404380ee01d4401403b83760ac421082c315ba03c400c8a4915a616d401d80430f5e2a9c00386fb0e5e46a4505401991b606ec15884c1098a0ce40dd82b10a3206ac4bb80b3131e141400c81bb05621304262895908be119441a84190c56260c2e685f10f7e1cdc3a7820912d106ae059801905d606ec15886c109821314367801d041e236c0588403084a1064232862b0cb60c1447c8505146227742e6838d15e902ce4ae8019027225744df80b3000e0c147838a0f071a282a059c5350216000c3828996803302cc49081ab1416241c0038019141e0e4c4ae41ab816625740d58920816724842b080b30357274432c8399000d04ae0dd8519056102ce095892103760ac405981ab000603cc4d28433016106ae32c890710e2275a059c5610256248408580b30356212c4d241ab83760f9c15840b383760ac405984250ba102ce08581bb056213040d581b3098612bc258867b02be063c11b80b30ba326941378ae8816700744838a53000e13ec3a487350e2e174413789bb016626b22e8cb231e6e2cea2b0c12b12aa09844b4412b83760ac426084c30ba219f44ae89770a0e00ac3828959106a02c42138419131e260c07885610e6a1ccc38b87a3025604422b0c67d03760ac42e8897712ba24843a78561122120d60dd82b1082e10344c78421130519f633e81bb056217444908829000e0e6456c470583761c14158467d8da61b0426084c70cfa20d42e38ed6906b06ec15885d1060a248c41a8ad292470c140dd82b10ba20e5c41a897a825704ac6b9455389d2154a490c97103760ac426084c508be109c0dd82b10d82130426286cf08ca109432d8aa7060a0e3455548db89821314482845e919f130426284c7119e0dd446d49119052001a483c1bb0562109426084c50cb21172482c1bb084e0ac247cc98f15da0e345804879837621e4158489f885228ca43cc4270b6921c60dd8a8d056104f6786877b02790bc679d876d0e8e173c56785031e761dbc1788984907700bc08b483987762b5a41ac83515b20e344bf483587120e444bb48298982131432c846490471414547480395ae283452846c989f200a41b241e58e9e141c82381e48b6b19347de45918a063fac0f245638cb20c0a0ddc4c10376230a25cc4b9032106ee2da859105d606ec36784c3164a158c17985ff1d62216a2c8c99f090e1b2426184c70b6a22ec2b188c7097a0cc477f448b9016122c401457b90f2122c43845639182122445e41bb8b6a06ec058842f090e1b2436086a90d5a15e42c841bb890e06ac0d981bb0322208a246c829091a210c245883a8377121c0dd857b0ac616d2246c48d092e248a2dac4c109860c2618488c88ac71b2436085630d5115ee26088c30af6131c2da84c3098e3e04581457b837615ec23584c3118115ee24386c90d8213042638b230af61abc1988a19118616d4131901e904713042618a268af7130426184c701d63e7c2bd890d07ae2c3a0ddc4870d921b042bc858903761ab42c8c3310982131c46288c3117616d42c892108b6b23141eb88ba897328ac21c443d887a1254488443d9076122441b430b89de13a42c341bb8b1215e426184c71f02121c36986c9037613140d581b30a1e1a8c2c3819309d613bc2b581cf218a0cb42008e93061603cc01d81c9051a10f45608a5702ce16d221ec43d0d9206cc19684b908d6123452e85b5906208c4411443d8d9206cc19684c3107623e444f816704622932185c4870356))) (q (q (ReplayFast.packedGroup 6 0x15f42b984e709d636d450380f6931f214c13c89850afa15cc6da8a0f06ae281c527485384f226142be84e7141e0d5c4298ffd1a55261611f8a1890a7283c1ab823f0b632db41cc8d34847f09e49038357141e34bc4e3898f130a28a485c8db50afa020c06f80dd1a6e3e442758d3115d616c469683bf10a608fc30790fb132d28a613c8a0f15c642dc2b5800b001e022c1218a310a1201b451485869463283c57183571a6a28c411382790ad6090c1ab8a0f1a620e541c78d2b1a5a144429886d7228613c415a8f3c946309e45078ae3216e002c1ab80971a5a0e2c8c98d2a941f271c13c920706ae098c5078a31222642e46da857d179a13ac2738573149a29441128ffb1cb603dc7d28ed3071a3982528c57d0ae636d48898a4f8a3a4662526c279146215f4273835704c6283c85c8bcd1cee0e64524cffd1cb528c65078a1981ca271a507c263138e09e49038357131e26145079113217236d42be89d71cc63e4427585731cd62bac73083bf10a6089c28e823e941f0984131827906ae318c85b856b0016003c0458243141e01b450c8a298b76267a50cc26306ae09846318279141e285628488fe941f098c1ab826118c60d5c13c90b70016003c6308a0f044e15ac1218c5d072a0e3c62b8c590a2214c436b914309e23b8479e4a0f812e31641c5919318ad271e13c8357138e20ac1168225142a28345718b6d1a620e5c1c88d2b141e34b250aca0d04c609846318bcd141a39ac1cb83911cb63984507c03500aa2082506c527216e15ac284800f0116090c2788ee10ce20caa4e3c2791416271c13c899d15c5271e13c89c7141700b458e49d7805a012441049c786ae09e4131826118c6267658890b6911f316c62c83bf18b920862be808309d62674120427986ae275c6798251049e34dc6088a2b1a562d6c44789d706ae33cc1278c1104a234dc5158d2b140e34c450582790712277c696427986ae275c6798a0b00e6339413c824f1822223c69889c700c6037406f802d04a234dc5158d2b140e26141c48d2d16e614948ef8f3f18da2664644918308b2115c7be8bcf10420b1c68d4a0b93ae0d5c679824f182234c41288d37145634ac4d7c3951a69223e4eb835719e6093c60882511a6e28ac695888f13b62db2447c9d706ae33cc1278c1104a234dc4478a2b1a562b1c2dd8d31135e27761c48d2c911f275c1ab8cf3049e304401689c7111e089a4ebc3570496098c6148da1145636644eb89d997220e5c6ce49d793b20d5c1258c2904c636844eb89c700c627742f549e39b36277e2de80df005a2dcc8ef844b08923e944cc85dd1dce403a4eec0dd01be00b45158d9914960e246cd8b730a4a477c2258c6d0d9e3df40e749d986ae092c61482631b4228ac6cc89d91722276e1cb85ea93b3275c1318357049636846148a2b1b322b1c2dd85eb135e0e246cd49d784c60d5c1258da1185227466cf8a2b1b320e542f549c786ae271c6798251049e34dc6088d31145634ac1cb838916da025c69649cf94b20cb24e3c3570496098c6148da10bd628ac6cc839707122e4404b8d9a937f46e42a849bb837607c24d7c02d16e646ac05049ad895e02821abc357130926962cc901a933f151428485bd058613c24cec01503e205541598cea847f020c120857d005a018c6dc8ceb047e22ba4cbc4c5228926164c2825f049a099c1328cf11a4e42e4607498f930a08240fe8215042e33945b680731a69261668e824b04c609846c98e3721723122342c67f0d0a37b22d7cead0b5e381a11fc2b3047e00524c1cd171dde3882010cd0b1a22343c0108c0c92ff31d44bdd1411c1525de60c90cd1a2125c634883a492d3343461e826b1bc525960d481b901cd25768e6847c8f871af436685c48e271f0c389495981fe04da4aacc3505ce148c2a849239b0a380a490cd111b16095c70c4919a16e12aa482cc551209244622b84530d7a1b1436686d10b8a12ca483c505155d241686c8dd891f309148cc90b7048a1b8c275874b0aa9236e6918dd103ea35ba467c1fd0412339a2adcb8b0ab5233681f8093183e343412a8d8690ff0ddc15f413d86a221fc059402181e20594010813d0e260442465c7d720423e12449c0e7152a0424876488382b23d4a43dc59b20991da652f876890f30eac86248719c0244ac6fb484b9092170c7fd912301c92126515851123a520e68ad8ba6906b04b4084482987ba4142412c3df0f35200e53583288fd33a2c8438bee8fcf1fa41ee83d30fce472443d47e991061fa41e891c910f919ce1d7867323a20f3a3e9c51124091ece2848e38851b3f7c14647af80a2013405847a9835e3dfc773859f07991e8620b80270a0a071c3d5872f0dba1dec23687998b9a3e723bcc02102ca3cda3bbc7d3104a2a923b7c76f0eee33542088cc08eef10142038cc68edf330c66d47518a4e3e0c2de8a5909e2188c05947278d22162a382c08b01610ed61db83b50ae2120236cc5091f26459a029c6cd0a5a3e441c140038006014a369c00311251b3e00192128d93000c61746c18006483a35cc00322f519f600191ec8c7b000c31e46438006465a2efc00320dd0e1e00183868bbb000c5ce45d78006482a2e8c003109116fe00190be8b6b000c901456180062b822aec003211914760018f208a33000c35c44f98006479a263c003235913160018a4e87f7) (ReplayFast.packedGroup 6 0x98c1308c631cee39ac1c7839b1cc247045e6499f84be1e641318e77049636841308c63010601c41aa827d04fe267c4ee8e5b006a39ac1c7839b1cc22f3402a853122663b4c06f8f7d14ce3c424eec3951cd5267e131825f0f3239dc1308c631cd60e6c7fa8bcc8ff704dc05847e388e21fea3ccc07113ba15ac506859d0f323c143f185090b7a267c793823f835e08fa4cfc5bd0a123c142ce856b06aa149c3a884f1058618540a880a28ea7143c3a9488f9cbe0e645e247e393ba1e647828071141a16742b591370b8e1af435d86f30fc63f6479381af036a0cac2c58b1d09d200b411482a920260afa3f1ca0d00e216742e3913713ba1e64782856b04be0d5413e858b0a22455c041802d00922c7405280df20e616d476f895906711e660388a0d0b3a27742b5826104be1e647ec919b1e4e426c610823b035e07d452e85090b7a267c16184f10a4614947af917d111e0a6c3f14a5d84be09846308a0d00e227742b5913718ba162c288839518ad1e660388a0d0b3a27742b5826104be0d543cc85090b7a149c27884210866319462f858b0cf63e4c09386ad0c463e0c5a3801d04161eac205840f18ae44e460048538a1215ac11087512192091a3ccca0d0f32097c130885318c11e660388a0d226e1e62529d0631fc51e6612f826118c227742b58a5d18ae297c038825f04c227742b58a5d18ae294c0ee81df09f608341c58c59214e44d436b8c0118be10ec557858b0e5e143c3bd879918c9294e130825f14a6297e1cc8b4694bb14442c54a5384c2097c0248097110231641c58c56941b27742b5807114a602ec52b8a0d0a1229365268584941b28344ee8f0500e2294c05d825f14ba162452f861501d208b46ad81bf0616073c0e94a5f81063c141aa80df1b72183c2ef80ff1ab52976515915714b301243c14a4d86aa09fc2938a4c94af32341454a5393ba15ac12f8a0d1456282c8059156949f39745e3838d1cad29362a88a4b8c360572514c30b057d28364ee856b201627742b5826104be283412f826118c20e5462e4a238d2a1082506c8e118ad277612f824b185228ac6cc8071200617ac1ca8a9b072e0e245c88b731b35263e90085868b6309445aa8a2084a300d4050423f858613c429183a10b1501c62d88071047e263c5718251049a099c67f8a231b6a15f42b981ab13ba13ac2738b390aad281e59a89dd9ff6350a128c0710b6208fc4c78ae31a6e0944679857d09d6139c6da8a070ae606ac2ab822313b32db45ac8ffb1a55263e2d88071047e263c85c8a2b0bd627644ee824d141a0e5c5b34a0d8446025c1c48cf693bb01c44c78a2b217227642f589dd072e2db24eec071131e42e451589d90b6217ac11f8223012e27724c7ca290b6201c44ed90b7141a2614005800f131e20aa514ca290b6201c411f8ae3149a09341338cff1446292a526c07115c616c411f8a071a6e09446798a4b9b6a15f427584e70ae606ac2a84a298b6208fc7a7822300e21424525824d145242e45158b6713b20e344de8cf6949716c4284823f1e9e088c0388b6d145242e451589d9071a34b44dec525137928a603885b1133b142447f89da8b6301c44ce8ae3145216c4126826719fe15f42738ffd1f3116c6038899d15c634dc1288cf30afa139c5148ffd0b6234aa514c071133a2b8c514824d04ce33fc2be84eb1b6a481c6b28a0b1f223564575838f1a9d28a6038899d15c634dc1288cf30afa13ac6da92071a6a28a47c88d3115d628c61c78d2c945301c44ce8ae31a6e09445058cf2943308a443a49af849a099c67f499d933a42e42f58071145627644d7824d072a33f24d7c99d217217ac0388a2b135e27624f1cd2f077e34b24cec99d00e2271c4f1807104ca305c1ca88491825283e225838093c701c46988395109234aa4edd0b5049a0994605499d80e2267485c8a2b0bd627641ca8d35049a33f24eccd2b049a33d24cec071138e26744e88265182e0e6c59f49d19a620e6c5b649c79a6a099460d499d80e2271c1268265133a302a4e3c0711a6209e61ca838f1a5641746964071847e097c125826304c209e40388da1159a318c6da857d09d6139c2b981ab0aae088c12f8263179a09846318e6b072e265e7fd8e5a80e301c413c824b04be08fc4cb90b9145636644e3822313b1271e12f827900e2265c85c824b145636645258f4f0bd60e5c1c489e31721265e284825f185242dc2b58a0d0016003c4c789850b0d263e03680e480e309e413082630496097c11f898f1b422b346318db50afa13ac27385730356155c0f98223179a139c73583971cb63c1c01a836f197e01c44ab84030836057c73c8e6f0a0a24d24c7c2790496097c11f882b158e088c10f898518522e4451589db1b3126162dd90b70ad61c84045899e84f309e4131825f130a263c90390b91b6a15f47358e771f2213ac1cd838f179a2bac730498f84f2098c125825f13a236824c2c2790496097c56385c3217227421abcf111dad09e612f826118c2317413c80e506ae097c130885398ba0e544258c5686af0834131825f04c2318c614839518ae14447eb9115108a100c20d842d18ca19ec62f8c01004e1eaa13cc25f1852098c1308c63216e0e6c5888b46847f0d5c13c9207138e283c11f8b6d130a214c4c782251ff634ac4cb8fa51da60e346964997941e0d5c429898504f2)) (q (ReplayFast.packedGroup 6 0x312a1c5cd1f1a4a0e2c690429d93b6089c0ed81c9089e0a7440a444f938e01c44ed87990e822a3411389e303ba076c2c486910d3a1a9c457835501661d044a0814100a6113c090836693b7278c4ed8f66957b0d5452f49e3845207740ef822d1a52278c2888b5506aa0dbc2b38a5e93c70d5403889e315791ad68018ed30d692af62c4869114bd278e13f85a713da1ad635a824b13c52ad613c84aa955f1c841434aad8c4e188c555c56b09e1276e10e89da954f018c032823b0626183c3e089f108bd2a6e7f686c70d9a018c03280bb06aa2f5406f860f1cfe04042f34a93802604da3f1ccfd049e306a14ec07106620a6c14e87e2952302c42318561026e040421c4a8f889a11923fdc355048e1634535435f86be05f40b887fa951b0c6453ec08b09b929ae18c80b094d31a4434e80b294cf0bfc52fc6450cae02ca52ed0c90489293e5278a5d178a0e245e14a5d87220e5c72a4a579e7a1192407cbb1101d29562b9851c949b2eec716838d1c5d28c60d481b901d12856629846491330a3c17a82ed1131281e58d8d771cd20e2c72e45958b2a04424f1cb7113c632445ca49e387160e345cd49dd9eee162a4ecc3f1220127464ec8bcb13a22f1a4ecc9d91cbe0e4473449d9937a27461c7839b1789270e30d865a911f39644478e54937b0e4c72e49af9da626aa4cbc5331ef1262e2ee85d10b151b6636c8c5c8ffb020c6758240811b023445447998b4a1e6236cc0d1019a2f1a359c52f0d6516ae37785c10396016c7e985f7231d0dbe525858484f30a748a242678392007c1bb82dd0bba13c2132c6ed0d5508fe0f790711e0202c2038c265047e1ff4041836f005a01c4050425f8022270a038c0710b56426c1b7898b04ca08fc3fe808304be02ec7ec87bb0516072c2d2912b13ba15541338a311a69099e12f823f0b5601c405d828b03963f642d282650ffa020c3dd836f13ba155458a909b0d8e09e4895898b04ce265c6a783bf1aa116ae132836f009216ac79a45eba332091a2d5c26506de037c01685ab06de012411f87fd00e209f4132802d1316020c12f83550db2099c69a8395071e34ac2f58d2c8db3012401683551aca0e541c78d431a9e17ae0a08ed31efa299c78b436f93160dbc36c85eb04be3a0c1148225135e099c5b68397072234ac696850d137926be11f825f16fa0e5c1c88f8b137a353a4c5c23f04be34c41338d588db301c41b7823f04be02ec7ec828b0396016c36c903d20991b663d28229162a21921b7c36f0bd708fc2e1826504be1b642e18a0716f90dbe11f826504be17ac1b786d984ce27621b7c52716fa35641cb83911a863e2c6a7803506de154422b86d68bd708fc12f824d04ce274469a424d96fa35641cd8d64847f0994038824d0bd62b9411f45eb9fb2276a11fc071049a09944d785090bd616742de886b1e4e15ac11f8f048bd726bc284824d00e228545aa82868a6f06bc161c1a7032509361328071049a0b0c2ce8a21160e405c06f899c8587093413280710a6e28841618b068bbf1b1435d865a8587288401689c306aa037c3a08f050bbe055407f8d5b0b1109360388265135e142429386d90b7a283405182c3018e09f43aa898b049a17aa36cc9af0a4e142403883550a6e1b6407b49af84ca28ac12f847b973e11ec5b7839b1a8111ee1ca839716f50eee0c18177016109e62ba83bb04f211ec2ba8fa704f2353419547fd84be26bc868424d84be1ff41268cf916ce33dc0698a548ffb2db44f180d30ff90b0e2ce9005240a3c140a882c2941b02ec50692049493028459080a4941b167480b861505863c12505c9c704a1276e05d920114ad271e90088e092b302ec1aa809b02a2313419c90790f5e16344ac499d8b3a288401689c306aa3c142ef81551e0203fc7c1832b0d76171a4cbc29910f91e6636686bf0396016c2b28e431d02196a13cc0830aea3e9c79783ba84cb09e412f89db15c601c41aa80e50f3209942ce88531fb10996132825f15c61e6413c8071017625f44ed899f213612ea132c25f1a62099460b479984f2039412f8ae3138e1e6460b839506b6304a3ccc25f138e09e40728ae304ca34c41ca8798903b012c769889a8cfb0cec19e881c84f3265c13c826504be2b8c0388355182e282c6099123167e26741c8867d1829282e12f827904ca305c5058397167d282e12f827904ca305c4cb8ae313b601c41aa8a0d0b3a214c5054a0d933e282e84d8b73071230524cec25f15c626744cb42a386aa0a8a4cbc25f04f2099460d8c17072a0e3c1cd8c13182a417459f42a38a1e0a8c511858484f3097c57182790a1201c44cb909b13b615ac6988a0d16da282c2c34a0d96e6448c69683891a5509e612f8d351a6209e44e8499784be276c571807106aa09fc4cb899f10a62db4505c25f15c601c41aa8d31072e0e446958d2d0cfb19f478b918a933f14242b58a4c932f097c69a825f1a6227441ca804913f634aa3ccc35b1a55097e038825f0496098c130879918c63684041899f141602ec4cb8fd9051628e40e5805b209a40f44eec6c7005a037c0318db91cfe0caa4cbc99f04c6097c3cc826118c6265c4ee82211cd6025c1c48e609417267c131825f04961e646d0826118c6265c50589dd979a0e5c735499f84c6097c3cc826118c601c473b899f141a02ec14581cb13ba2922506c25f0f32) (q (ReplayFast.packedGroup 6 0x153c396872721ee0ab44c5844d0d9d1c9e86281cf0e5616f43678a8f0e4d1cb686281cf0a9628c430a872d1fda42e4151474d800e153c02d807123860d3a396c5bd0a96151411e834d1f26294a11ecab5024e471431481f1047a405a270ce491c46391c7288e4b09c21d343964727824e1774393449b81ca001c2a7805b09362214003849b0a9e08841118c55151b119444ccc53115d126e003854f00b608847f6806300e2110424d81c31b5a448c5468fad0495126e00384410a9e016c1108fed0446152c24d8b7324123e9490388990955126e003896500e2448c125831b0ad6049c8e284648497092c24d8389119929ae5358518951b42dc546910b016e02c259cc02d1622028259ac04b0c431bbc31080b296472c443714b1b8dde119483a834e902b2054058428f88ce06fc51690ed15d63e5c0a64007800e0a3c4444b178de6018c5694b159fca196c30f81f0863715cc18d4abf9b72163405846778cee409a125cabf049609846164b0f8dde1702131c2631b2e092c693426384c63ec2369c02d013a1b4a582c50f16621612581c4af01492c0621090b095df0d4c0d681b5088216d485c8aee9527003c54946218d920e143108fe295eb3cf436b449b8936092c1308c2a86370c6c1214aef865e0d2a569c36f23aa0e0a151c34f068a0a8c2bf829d0741287e377834e91031aec6c647e3856643b239dc003070907a63d781e88d6b06fc0c8446f837e0d12227c6c5062e0ba2223c1bb07cd0a6639d82631f45097e21284b6849f1a4c223406b943e069c5e984eb07cd001e003824f15a60a6480b859d04be01ac0168881012e113a17ec6ef15da1a440d9424f849e0a640038e830e822ccc0e585a10b0e11ba127c29910d611bc8018ed30d6a28ac17e8261049e1f8c55f839316cd11be14c846e95db16741aa8ae98afe1bbc2c0869115cb0a740594ae386aa0a1c144804d1589097e007825e95c30c0456ec7ad18a90a6656982990b8501b6158806c95b31194189918095af1bb41f24299853244dc569c00715e10a6e0e78e7a85330a640038071151a0d3c1a3823b0b1228b4568800705352b461aa80bb037e3f6405887af03de3c0404d8440959b16741aa86f30c3602ca14dc29b0fb921b6176886c958b06ec0f74ac185ae02ca24dc49b19e92afe60a824f19ed1e66209876e8eb71dbc20b8e8c85fb2d0412587e305fa2cfa003c0070f3221ac0ed81df157e1d6c802804d202e3cd4255919d115d2afe003879910d6076c1168abda33a0bfa55ac5670ce213c23ccc007226e1e6212fc00904bd238e83188e293c7125c41347998f32276e14d87f093ab13bc12347998176001c038834f0f3206fc0328347047a08ec3fd87db233a11924e6cdab08cd271e35e86f313a911164168439088a11923f7c31b068d11c646384710fdd205654780b28f3301c4114822d03b6001c17f81df0b3a0d5487d856b0f320d1c18d8a5e8f3316741aa858114951b6e288894e8b6710cc21c44ff9d02463a262c10107f9111e34f80b286df1b241c142a3868a0d3c34e887f230d0a76313862309e109e68e68157090508ce64e823282831bb431f84f91d01048e2b880b2800f3d9c0a082a3053a001c1b7822703b6315455b8c750b664512003c1410546019405d829d06aa01c406f8123102a020c307836f098a437c0c69087000e116c78b84bb04f2393a1b7c21d1fda072c88841238546037c031806500b202ec1aa80710662016c7f68a2103b622bc1b78175031a41cc05884650246135c36d904286df016c510874101be02ec038834f068a3bc411e81618ff611920a0c4ff028206fc7c74141853a0a8c0a0881502c2089c13f81df00e20dbc11d834486df0d54855863d0a2a0d3c1b7834482c30a741518141102a018c05d835500e2087417c8bd91fda1b3436381cb0b4a16847d08161037e02c43cc8013047604dc1a382bb1d02111c2f34799843a3fb40e58fa10d8e1b3405d806300ca0d543078e7f02021e620b0c21d1fda072c7d085a10b4a1b1c84d881500e20d3c1a28e810476262455384d502c113fe1518141102a018c05d835500e2037c0418db3060a13fc3078175031a41cc08080b101fe271c113827f0c7a10e422f86f509ad271e10e8fed0d9a072c3cc8fa0902b01c4599874103be076c3ad86c703963e848c785db0bee29d227fc0830c9505861aa80bb0c1e0404031806500e208747f6834f0d9a072c2d285a11f4239fc74085e682830a8c14e805b1fda077c0ed875b028222bc62a414180b63fb40ed82a303be1d6c3a0829d09fe018c05d81f306aa01c406f8083060a183c0768101102a057c0c69073028225045ee8cdd162a3314131878b0826058240ac05b0e82020c151864b80ca0292151c229053a11bc13f822d01760d540388d2905462b441a7864b06890a8e13f82a288df400c769846e901f3a044c484251da11e6632885e68c9719b452f438b8c7e192c059436f847a292a151cdb315790a764f1835b06de0a744ed822703ba076c0ef89e305463cd455a42a38f3215ac13e8ff5054601a413c802f071605042218457101d113e466844f0496098461883951855113e4e687e286df278c4ed879900e2162411381df03b601941aa829d24020dbc28880bb05461a746d186d7089e09e41c5444f8e82037c5108f0512b202921c5c38b04c2) (ReplayFast.packedGroup 6 0x20542dd85bd047a28ac0a18a310a8a0fc440a86a721ee050c11e85bb0e5a119240ac1430a8a08f4518800710961b54377834f037e20e236ac8b70c2a28c443c884b0622001c795836f174d0fbe00390fc855b0acc1a3414380ca08f464b813f055a0fbc2e180dd01be018c0a190f70daa171c3618b1a8dab170c0a190f701ba037c36a892f01610fbe06e80df00ca018c11381c9003e22042e19017192e02c41f786ef145a07c416d8aee87df072400f88810b86405c45c85b505b63a5a156c23d127a0ab487b8143831a050a156c223027e405c0398a1500ca08f464b893d0b7616f4111854b01ba037c00382ad0b16159c40a88af14dd0ab649e85bb047a28ac2a286a308ca119c156818707dd24f6111813f202e01cc2a5823d051e1f6c87b8885031a0d144578ef31fa51f6e546828f800e24f211ec0e5047a001c3ed828f0dee43dc6d685c71d7e21c2147c7db051e166c69d85c7037e287a147cab5027e08f43ed82ff08821d84032806308ca119c3148a7915b20d3c14785b495b31bbc2c091e4956b1f6c113813f202e08f43b08881156a001c55fc84b138d2ad60328063153e166c05e9143166a16d41a749c79da638023b0c007148e1d844cd43ef8d4e3f8c1f784389173072400f81f123aa26ea3edc13f000e088c59288b8847b04fc6bd4161800e35fc6ec825d186d04fe09f89c721723f643ed8161047a087c553ca2b1493001c6fb423d938e04fc85c87db02c208b44e3813f21723f643ed81dd03be3c14885854b047a11920b0d0b90176020c2b5806501be05824e3c0e5027e29242b58223043a3f64419844105fe271c82282e886f3100c1bc4a538a0a1e2a524ca49045a292452980bb226e2a6e07381bf069d294e0318a49027e089c2b588330636442c22085b314a307c44dd86ef145916ce17285b30d7a1b3477d4a49827e15ac885854b0a8a16f42dd84f101ca08847f6831b17a6418c4be8464827f04fc7ec8a491ea22c8450f4a498442170a4c7c993122504fe09f85c28633425417f413f8632087c4c78db514822214189813f08c928f62808e5293b734348a88df0931f0c6411180e48ea31eac4118dc086330c642e1450781be141a18cc3190e572c94482431991a229041898319222608943a886bd0dde0d3c45b81bf05ca1caa468c065222636d40418a4101be03744428abf08c91d466da85c4800f001c4ed474d8a8a16ec28484f113ce15a478846d386ee369a2d9c29d05c90bf6284858a80cf00b403382fc8aef06d478f828a8697022c5eb42fd8f1a1b4a131c313057a13bc4c6424b884216ca119c62905fd072e2bb84f080e31cac1124007800e098c57840078396098c003807104660d5405d8fd90b3a092c284920101ca039c3a882fd037e0d2a125c233230a092a2e5c08b048d092e00382330fb6405c0e5826300e246641258ae121922b64123424b83960392119c1cb000e08cc28480e52246098c0e580e5012e001c86488f9049508ce13181cb04661bcc07285c521921b8c468423380b6072c131800701ca11042e280730d7a08cc1738adc8397072c131830303961964003423384c60c0a0e5c23301760d54131800700e21d342e581bf013205d404d898f05163f640e5498f8a4e1ebc11f474d817614249008fc905161d047ea8db3159a267a2e5c23301760d54131800700e21c9c2ac81cb0516172c3a041cb83964132393ca1f1ea108ce0388233030e0a6a119c233000e14241318f4f0b7616f403880931ff606844b885430e4e292c2c5472780e2001c1318f4f0b7a25c42dd86758ace1472119c0710cea05d40df800704c6024c0388ffb034208cc2be8727233108ce11982b1131d19d633a874c85470d4415149bf9e16185233ac0070a12098c7a785bb0b7a024c0388ffb034225c42a186750afe292a33ac5090b760d2c2c586750a3925c628491990aae25c42c5474da18a098c3a6898f8f0608ca3a6c26314a2001a283c0dd01e6183a281c5030a0e3f846b340f789ce03da395c52707cd1b3e2ee8586893714248c18afd0d3a1a44259426384c6001c284849b131e1b3a319c0330c6511be28489be84c7001c03882630d9e02ec468872b0442426c7f681cb00b63e84326897d154e11bc7c7472b81ca098e24d800704c608843678fed03963e843cf8a9a8e4f444c39342638d9e098c39545cb9b66020c8aa851c84c7001c32c822503b60d5424d8071164219542e585a704fe098c8a4855a8e571b3c32a86cf00b628845908a490066001c7fd805b1fda076c10f81df06aa126c038855108ca119c28588af069e393c25d90bb089238ac12784388e4f36cc6da851c8d9f126c5a9467194e615f214cc57d0ab508ce14c8263027208ca07ec0fd034204022e5c54d0c82151c0ae851d069619c433a8ae6898726240ae449b800e01c42a7854500b6126c7fd85cb037e06340c390f713d2119436785bd07e2018c06e907487e3063487b846502ea061c04c809b037e22dc8ad88790986119c00a8fe307e22c0421c46cf800e153c038849b0b96063487b84651ff6061c4f48099013606fc367806314791b3e003854f00e2126c2e5818d21ee3fec0c389e902ea026404d81bf0a96151481b801908ce119400388b710f224441f880148b97126c003854f00b601c43a682ad08ca118c2e5834e855b16f486281cf0a96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc19f848f0b8e166c53c448f937e123c19f884b0de60a8c5188615116e171c43c859b15a621244d549bf937e123e072833f0b02212c348857f159a1bcc0298a59037e123c1a9861f07ca337c54a844101ce0ba477a80b701f60bc252cc33f0b02212c348857f159a1bcc029848f0c3e0f9466f834508823da4174448f867e212c35182a300a61bcc8369104887b10f448f8913091e20f2047c08f21c1212e4258a590546292258dc4210c092c5e5d783931bfd0bde17b88c6863b0dbc18e80028c4b189429941cd9b96373c6ea8dbb1ba607346814b01988e2a2668b82551b2129664df8a89088216740298cdf0d9a43243718a5895a330f46f88e0d195236fc3ce8e0695130cfc15185c70dde28b42208a9520da014c8648a47202640cc568834e948f0cfc02990091f723f6485b42a385460cfc5448a31148d2a9e30d813c953734346b581f71ba12a2654489bf81be0cfc5158053137e00b404990c90f060294158818703412a2619f89650546291e2dd8509028614724b8c35101610a8e151833f0a12014c86342a3867e291c1518187012616f40298a890b7a448c0d08970951328c44b842a3948e2a2419f85bb137e14240e782a306892a2619f80531e0a42e41a18aed1fb243148c44a59a0264022528c0071876341c12a8d82948f0cfc4b285bd00a625c219fc33f0b85047e019811e93d72e5c4f5839b072e38fa507cd931a3a095c71b49eb977a0e545e0488585a204da3a5d1150cb51b56781846487232f9c1c88e9d07362f6a1c8c38f07222fd219fc885067e1bcc4f5874b0b3644ac36a474b8e960cfa4f5c9eb067e1bcc36a888493d70cfc3798885000e448c2e291851b6a248c2ad838907dd276e00391688e4f365c1298e36867f014c393833f000e156c1c68391072e248c4f583ee867f1c9c02988850ab6448c1f7800707120cfc49143ef800e0fba393c053233222142be8fd91faa143452c8b210e4e001c4ed8a0f072e3774683826d1bf1283e0038b69176609b45d249db800e34346f1826d1c1524f62b9824291f30e9c46148d18ae602ca442c05301ca35ec4428549230a432447c488587e235ec02988211ea202ec3778a9a904303948cc8a5c8f9b3724681826d1bb11e567d68d4700311e3e289836c8b671e5482840038006283c0584575800e266c544826f140109c63e6827087df0fbc6fc438d800e2ea21bccd051bd2084c5d2432f800e248c73e83ef071a2e3a133c007148e2a2412b8a0083c33cf4457413f8dde1aaa029c32f11a2014c2a7822d04520be40e4801f0c2a22dc800919d10f21982029c0530b860cbc55388d080a7014c468832f1456151451885bd0a96001c41c8ba70386119422481270bba42cc2c540538a9623447fe8053043e3f6409f80071b1e07cc19788d10a96444c6da88850b8a1bbc0f086150ffa15f42b9878f1bde0de44ed826705cb2da41cb8d0684cf001c13691511bf107866f18ba5072e3fec6ee405391a20cbc09f8007045a08942a585450aea28ac2de85bb141a22dc41081e104ce16cc172856900a520860039143174d1e866f1893d174915d6197822d0a8a152c11288d1027e07cc0038d8f0aea07840ed8821240e00d47d28ed3174d15d60038d8f062214d47fe86150392007c0038839174e06fc1b98ed322863e9484c85751f860cac6a682b90bb622bc4638e7b1bb6340c6e58ca10f42374a49ec3971bb92346072832f800e23442a7893d065e170a49ec8d10a9e04fc3ac893d043a3f649038fa52002212c4cec00710e124f609f83f111a2153c031822720024674220918f0cc2287428785db0fd9234609f8007127a23442e18a2b133a08747ec90b922c62b845288ab495c3378c1ca8ddc94a30e546c182531a0d275e06e80df153e3e948999075201d271e53c85c2933b24f446885c31456037406f806500c604fc00382270392007c4c2899d0b6a403c7d289c6933b405c0e4801f0b8622045284985933a275a468c93d01ba0194031813f000e088c11088d1145626141a985b518a6477c5708aef8676209a570cde3143e37724c2c8d1127a08847ec90b9044604fc4c288af157d2b760038a4704a6280255fc0071a06094c6bf4ab5800e34341298d86930b28ac0038de314e237744c28b73143f0e246ef498593be2a7a468c2211fb224f409f800711a2363a49ec13f07e22a543ac893d130a220450f821d1fb2481c82a8fa506560ad456c8a79800e212c5168aeb1c01287e09f83f10eb2261449e8007044e076c9038fa5157d25a60038968930b08847ec8984927b0bfc49e4759800e1d6450f826b04b233ba50fc007184900860108c8a927b04fc49e4761a2161d823acc0070eb124f64578815800e1ec66e48c3704d6340a396c57f0b023de457243f1800e1ec46828c3904de37aa0a1c6910ace162a09fc13f02862cac2a78007065f28ac67d88712001050e07283f10ec2050c09f854f19f62c5c003832e87e3050c09f854f000e442c0728cfb162e0cbe4258e00847b187409b4143965604fe0a1823d027e405c1f8822d0452072400f8615116e170c44088790e5a1bbc35186a70b022b642e388b921ee0b3c19789f7068a026404d908900291cb60e4801f10f228b40f882cf14e90fc640a85bd047a28ac0a188b7146218542a5800710f20fc42c585690bba014e0298ba687e3) (ReplayFast.packedGroup 6 0x219e29e87b1166a01bc2208ae10a121554293895503f91ec629e8ae1120a14f45708b350a1238e489185228a7b2cd429e87b105d632f40378cd110ce433c0189115134e43b48c78b8a90cf01bc22087b105d638040fe8b372411206e20b88bc8f6301bc6688965152a11041d5853d00de334459a87b1219e00c458f90ed12fa12ec4bf47b180de25946688b3516fa0c0c32b86510f6236b422c896b1c011ec6700886908e6206a29ec35b10ce01bc4b284410a7a1ec4175893b231e177c56b81fc92770bac28785f70d1218f40fe8fa11f9d1ec60378441152a25943d88cd107573ebc1d5883a8f63219c29e86ed00de259459a8cd10f623804434847308b2206e22b88d711b235a442f47b18ca21a8c3d8453d8a7a0bac037844110ce380459b8201186a215a29ec06f08822a544b2886716fa191417d853d21923344094c9b502520ba229ec06f16fa219c328865708822a544b28579166a3804668804b10d211cc22c845717363e444cc858f037e24ec40d853d02d52e6e7008afd070521a64b591330b463e422e4c4f90b920a0a433c303197a2df2178c8231b7504a601782f102510f5e8a2886707ae21a250fca1f1a452e5e54c900a972b0d4c30f85dc97271bb44e14b918dda1ab2572c35315c92e3e1668d7a97170804065897d0fce25fa5c1d0031f4e02a25c0c2f310e92df66e58dd1072a375a5bdcdd11bae0e3c6e64b7189d6139c2aa4b6f85e61eda124c15104912db665484151c1911ce8b98473127d2dae36385e701b12d9e6f68ca3082e37725b1d2071af5154e276855290cf0bb443342f1837e0bc2239d1350d92110c2394b5b9b9632842068dd296b3244c3ff83e312292d4e3b08a690eb10f6e284855509d6402a021cbb91d1e2ee41ed8042907f3e8414544cd907e2494266892c8d9f143c34a86ce968313948dc4b3f89de47ca59dc53b10112cd6029806e930706940c7413d8de604f235bc6b71305248600389209247001c4914b2b800e44f2570c2230ac501ae13e806a95bb001c8ff476b882e1daa449c0071b1d09ce003827283ef07dc44946738b3e19ca24ec6f1093906ee0e481ba898f003c26346018686180254fc2a51e510a7e373829e8b7f0d4c2df4a9b883a44a253ccc8b193609545fe42a185421e6a195c2b90655032606480b094e3341c6fc826f187529760038c8b196209bc5fe43d9922624041ec87fe94930f7c6224a4785e6218a048c01521da02423ccc4090f323a22105cbbf0416348a369c6f30b761b4a0f3c1e71e4d287e1068e4c941b121c47c4a059ff608b2291c5231ba123b617688ec93ef040c05849df85e6216a0fec2f310ad07de00f81f703fa28024ebcb6310e5224e449801e8bdb004c0ac85ec939f1bcc32d431d86a2012c18e48439bae0e546e5410f821e22f23adc2bb13e20af20b5c929107a05ac48941cb9fa6072a124c08b04911326746875b1d0a1dba24ac4c90929137e08085d6892b137c24984951085271e1058d60937f11944d2c5810dde3f8c7bc906291f7153c37785c7134a170a47acfad16e640ea471c8e30165236e1a986ef0e5a1712467c1f91a062dac0ff8ce283f32e040fc820b04122e0a449ca6f03ea2812429c8db119e2a6a33ec7af03d917e604c809b0029148e6e583891b99117621089c0827f19b409f43d18d8e1aba10dc3d1043634d41078bca8437084410d8b6c87a338d468e821317750cfe8f5834e866718a422e41eb839207ac0ddc01f03750c86364873a85ef106c4fb42a38bf244c2029c33f00a6001c17b83210afe16041518a2b066616ec51889850a4a2e9a199c2f7067e28ac52482a3867e0c842c0857f0dde0bdc029867d05462b7455a88930b76214c54f89850a46262c87b8333074223ec1e888f4930b292c69e489394561bbc438c0071043171c33ac59b10e10a8e17b833f145619f415180071bc6224c6ee839522c50c8617b833f000e19d45158ba7067e0bdc15188210cea26fc85c898514621854292915b139e06fc19049bf8b7a14247ec85271419261615180070cea2e9417b833f145637741cb8de28ceb014c41088930cfa2b7419f85bb0a1228b42c586751a79224e17b833f22320a8c0038a711bba378c50f8853867e277c17b482185ee0cfc5158a490cfa208456e82f7067e28ac0168007145a29e4700804b13ad208617b833f0cfa28ac151800715c2458a33ec2f701be0a8c19f90b9130a3f6217bc0e5067e0a8c3ac856b0ec2014c17b86ef0b02208417b86ef05462caa17bc33f05461d642b5876100a60bdc284885285ef0a8c4498a950eb226fc3798881067e15ac0298a2d138e34ec7d281bf14ba43247d3867d1fb2291c19582cf05ee2052449c33f05461d642b5876100a6224c377858110420a8c44986ef16571d644dfc33f00a63fdc86490b690a716f4410c5bb10a63f643908aa71041224e1518007067e1d642b5858b0a2214246ee8969000e212e1ca8de881c7070c071483182ae11fa3c3cd331792084c738447b86660cec4184329a2ae11ec129878682ab0cb40aa887f065121261a98f01002a02c408182e88fdb055c8e3448f8882224a151c33f091e1c1c42582a3109214443f64849937e0a8c42586f3109228c430a88b70b8e21e42cd8c66962f1bcc83687ed0a1e196a52ccb171c2d21a61768868937f0394424c2a31096)) (q (ReplayFast.packedGroup 6 0x3045974b818d7e35f21d4c79b11be0ea444646258d7a30ca1bdc37b0c492df60bf8173016128d60058a3496f72bf489291ce96e30e947ad49979ef21ab22f1d09f1dee178c860432381620c8c4b845b982c631f2244c5b922050fe6460848911850ea62c983a882a7054c23f421587f21c9410a415582aa0af4392864282ab0cb40aa81af0e4a265a1ebc3d7057d2dbe36484f096cb34cc647816518212d1e0bd89ac95bb2b744314b43a1822b22578c1af03720c82561c00f09b92a9e3f083df10e520f6402809510790bbe46382ef1155270621789c08f631ec42f94a6b9ef21aaa475c44902b51b6636c80d101a62d1a435cc391bc6033c5d24705810e1c12415cbd314d508ae07d84c0825b20ac096822b10d61bdc2e3859b11d626aa546c459070123ae475852d08b21eb2435c9eb10570894096886b10561bdc2dd8b350a8619045468509168521ae65e8b34905704b4435854f08b21bdc02991850b8a3cac475882b174d2a361a981fc93eb22bc6298462919f42cc7a5486b825a1bdc2e2805b164a2b0a32dc397174504b60298a8d025a196c115886b03fa30d40da8f27105521ae09689ea8e77117c1b784528cb704b454686f30e760c9430f865b0bb62c5c09685c28e7704b411581fd19d91526346863c835b3c4482080c5070904f619e8ff0825b2a342a48353064a30d430f812d027a06b42dd8b6e835b2a342a48353186a150c0d281ad18a61cec5d3413d8de604f42604549951a15242a786f303fa2d942dd88cf13ea21ac2b58aa71e0a2bc24fac54f00a627d25b2ca8d16ca2dbe2a78053230a20aa5b2c54f03fa2b0a5a2cded1bd619fc6f34b4382ba177417e4b3788ae092c84e4a8d951a2cd212eccb1193609745fe4b35800e2b0a578c72700a6233c3f04ac39b962b0c5d148d1a22623444c64ac3872e3742524c0890771228680f88a0948f19b41a24a0f85ea249a2fac6c50a6517be2f785f5141d28e62fd860309e1284e19281fc842b10cc1fc4209841208545ba49f780120e124fac8730fc2214402f8a4882b745bc0ad467d837619f24dacabf1b91269e0c480a28a5b3b4c296499781fe0afa4c1c3851d0e2b0a101cd0d1756083c6e841f98406233c0fc8b648e4f2d146278dd08c8f0e94278452d98a60dfc4fa852d05cd18ee5d98b6904de2d0a2fac25b04da33c22f7c7271a4d136e2fa84db0bdd1836323863b02ba108430644cb87ba132a4bdc0bb17a525c607f82c08f9b001c3e648759fa221d24aac42923ad251688183610dca251248cc9030f7a242a424c42921e919e633c838482b3056442448f78bba3bf243bc989132d21b62828ec682b3004c0ac80b08cf319e436448578d2a1a24572478392262b7447b4523835a260a100c18502f202c2036c06f00a608041aa8f4f040201b43c1804b14f629dc1c78389150a448c1344201800e01b403780df10ae148c48c87830096448c515804700a6032c01689a710ee30d41009115231e177c3f38dd119ae382c706917f1c0e19fc43649198dea335c26b487790ae01b403780df0f060ac429191150096011c06e802d134e431466b8a2b00a605d419c81531ffa1ac43dd8ce11f2a20bc52f452390ae01b43c1804b000e21dc32c885b05e6148a43bc06d0f06001c0258e0090af01bc03680df0f060ac4023804b01ba00b44d390c9000e014c0528c97067228e442b8a2b1125215e2ac8e008f631a341d24799830205d4058477fa31e1d02170c35301fe0b8203dc07b01ff03fc4fb476f8d9e1622264c4c90ede10543cc46578cda0e922c8c6d10d86196a29fc50f0bba1a242c2415985d20564501453d8f36218a202cca5080a32aa23aceeb0bb60f5e08180ff12e20af21d5c53f10ea14e443b412982460ee2039cd7b06260fc2036c06d12fe0d6c03940978dda196a039c00700da25fc04b806d00e60bac0378441166a14243d8409780e601b46868e090422216a039c06d00de11046e88303152a37c40368d0d0c5629ec03986511c1a0eac65484170b22173c4b488cd0efe36fa036c06d166a2bc2036c0970062433c891812900de259454a847500da0f5c8e48cbd0d9a1afc3a5406d838601b21ebc3d708eb025c867912302522dea1ebcb3516dd025e04b806f166a2dc4864812900e60edc6d683d705e611ca1ebd0c9166a241428489191c7242ea04bcb3507ae025c23a83d700de2cd429e83d7012e04a44a043d780de0f5c6d68b3500b2195c700837308e62e045098a4687af01bc2208129166a195c65e8e0112d63b4c22c83d71979195e094884287af080461a83d68adb1c9421041238ada048a1f1c7dd10ca0f8c431447390ea0f74439412995c20c0c17d835300e62cd4094809700de11cc7a790bb097511d685d8f4e82530c0c17d835300e601bc239812900de2a5401890cf219201cc59a84bb23921b1c2cf836b215e0ee420d848082533e6c094447392fa215c8fd412985f60c0c30f806f2192334454a844102520d4c03988570cae0ee470084731a7e297c23a88bc82530d4c094493b81b24722433c3a711ad215e2b6857114bd214e71d8874820b041446247b18aaa149c4aa885310ad14f629e8b6e842f085c1048d5680e7001c03943ab99a20eac037453d92fa02ec7a7407390ce1ec429e8b350ab21904037844115c207f4173807301763c5c4be8b6f12f5) (ReplayFast.packedGroup 6 0x40422780bb17a6200a11aca2711f1078e46181d387ba2312076c0e503a6078c815809b037e07cc0298615116e2c84074899921da03b43c48235176616a45a08892846b014c30a822905fe3b8c25d82350ffa2ad23c4d02b02be063400384bb1c1a2db46548a531a191956541836c83c7074c0df82291642078c54b914309ca3c920f1c1e303a606fc0748b210c2a014c2c4809b185d078e0e981bf164208a4029858903c60be45be8b7f1e49078e0e98655045206fc30a88b713321ebc17f81e3070626aa32ac1d3031a026c11481bf01d243b430a8b21116e014c2c482ff068e3b8c16b88350caa1be43c486770612248232ac4d721fe1aec273882b14e916a632490b904c9074e30a8229174a203c37682f903a643140e785a90fa6070c32a80e915ee450c0358bc68fa708a437687d3228626aa3e9c6150452014c0ef885106160afc6ad847b213230e22d4c1cf218a22dc1148053006a2c0c87681c315de1f4c8a18661239216a23e9c03503be438c355830b0fa5203e0e98ba50452185477182ff1ab611ec11a41d3988631245d28053068a19b452f800704521bb417c81cf165a074c2d084e90616203c6fb4c4998862e941a2866d0c2a461c041822922aa297a622c0831f99310e114861505fe0b3c19f8083014a001c01a8df6974b014c2c48c42846b0b140f980071b7a2e946518ded046a3412621c34f18862bbc8ab4c43869e00d40528083112530e602983830b5312ec2d4478986361e2405945298a523eea619c3931bf926de16783d688f311e422a89b6863f0b4418f4b87901a04d418fc31f01612dfe2728515204a0f9a5bccd610726352a235c46b11812cb61a290c5069e19b44dd4b1980a612ea465c4390886232a0dbce91036d1a1634186851c412ac670c86811c3521de3548fcb10ed17d635585f4952f18545bc46ab8d7e1b1c35541f583ea2e1a53ecb7f1ef529e61f88a7d0eb121be364838490a3145453545b390a221bc2d988728a3f12ec53c41b1803e1b2c0d88481087a2ac454b8b19165a0b1c28f4593a03e164a14ac29511b130c68348f3c80e301c41164c2f912643b43fe82b3148106de6f28de71bba06dc6f04bc786a230ba5e1c57d0ffa13bc1eb4915978634c2281c5031a89132e48984cb122926f67e288628b5339a44de8bc682bb16a40ae4b91867e0c9a523c6a9148e1ac24eacf7917210c7e045831f13aa25c2617c32708f62742229d1bb08a502a606180a895972b2c05949e39192278c4614c2da35e21a24dcd0b7067d19c6114909b0ce1264e80f80ea91bf1234703453f8d8a1aec29f4349a1de0d2227aca3d1a2a13d4689488d9326237a2c9c88d0b26237a4cbc5891682265a436c1c722a621b22c9c593137105661a98158985706d40848b9e833f405443140d5833e03522fac6ab0bea29aa12dce671d5a096c6d84b6f9886344a5a3cc1b0eb1234e46b904f11a521fe0ed909a823b0aa408e435186a221fa50fc0a300662d1a37fc5dd16dd189e003893e874f0e9c3fb44f986161bfa10bc50f0e0e181a105c93f10cd082631384f88407080c104820a8423084410b8a1e8423382468682111ba1125e1f1901e892b125c405448b9d02186c27c411d806604720b5c1bb03e103462458804819f12540b540cd819a03440674493918622f424988c8985313ec3c54a799d2a2f8c1c98eaa94e3001c53c49c1800e29c2396c3530e5921e643c87c8897f3b5425f49558c9a270207cc0f912a928c637890d286f7168c1bd45758ec215d2035c1af00d50a062b78280901f13b440749859f9226123cac5250f2920e651888388ff71fec1224959813225622dac3530b691cb6377872c962f2c5c2e1474d80a61d322d8c5110b6109d6003827495b3021489f42ed95b2170a092c2ed024930966128d0684b3001c6f18c3d04b2361a5ffc0d302d2059c5ff4c259bba09ac61d4c21a0e206520a7ca35029e3b3a60fc11502260052069ccb51c66059462440d181a603445a649a38382268a60dc56b206a4152129cd1104a6362a60acab51bc5040e15f82bd02063eaa609cedb240d0a061408bd298230fe445e462389da188c8244c0f9b620c1c714453d997a14f2605c5d10241300607f82ba97eb0f1c85283c895e3069c5784bef86a60b4c2ee4be79e220f242d1838497cb254c7024b6d96da381a5d7cb9f01b23c4211ac01b0469033e5d780cf18812f767078cad081e386a5edcbab1bfa0e4c7044bd9a1d20bfa5ebc41f22c12f3e0be817105612f360068e98979741ac2314bc985a60c5c0594bc5973e0f321a8c35105752f0e0f28e56897f12fc8d74b759da62916114830290d71bc487a4295852a222a142d14320060a12061ce870186031c1c04285850a3b4c2728a448db3115484e41ff8db221aa0fac1ff03ea2dd25e0c6890d2a12ca161c3cd0f520b0a4c0cedb13012de61f38228843308641068b78819b381c63880cd17c52efe49f88bc8153400c1b380a8977b45b420491709777077c13f8a4a96fb08a417c91428fab2df43ea456d8ada182a3e8c2d705fd03263d782d501910a168018ed30fa245d41424bb98392007a5d9c22905f20f9a5d8cbe51a1a38241098baa9153344470b8213175d022604488a886470b441698323102e02c25d4cf591dee10e25cfc0c1237d2e7688484da973701341e64b8b879a))) (q (q (ReplayFast.packedGroup 6 0x19ba333c2ff11ca0c0a2f3c6a90bce19a43338ae68cdf0d2c0c846538fea222c46a814b91b2052c45a4641979a28ca30bc22700d9036e46387f1000e036a14cc8c7118a001c29c82988bcf177c3544595a1560a04059459383e601b404745478ca21d12265c31f183512c683b806c894308c43a1432386460f5a244c6ef0a161a242bf85bb1446191a241c50b016642cc58d443d9eb243bc85443f78d6242ac8bf43f58b4e3c5c1b382888673090c6bd41f583ea3dca17acdd5194230dc6e58dbb0f3a376a170c59d1c8508f61f2823c8543173c077859485370bcc150429985ea122206dc05f0dca0bd485e80da852b15a48f84277848a0cfa133c06d01c9057603680e882470b8c2ed84f081ef0d4c3d6402b942632f200ac06d00ca00ac2a6836d002901ee36a845e802b03dc461801501ee014c25d807b066203f6003901e80f7005407b8053097625a403d801500da03dc110853500a612ec07e81230c9504be20b81e482470cc40298bd5000e164a07ec0530c96020c25d812280f7037c06e801500da00ac2a6854701ee0884031806503e6014c04c84bb00f604bc2c480fd0c1e41dc2da815d0363001c53d415d81fe19c45e1855a81fb026457f818d129a037404c80df012601b4031806500b2183c2da907501fa132421c815c825f19ec315812f15fe063400391731c1a34346548b9d120d04be3768a6b06162aac091c007182901ee326802a802b00ac326812f00da018c03d8015235e245a00ac06d00ca00ac097807b0a8e037c6368063002901ee09780df012602f403d806d017a018c09780df0026024c07e802b00ca153413b91c923be163422b8d711f220884029812320ea0ce44c08f6b04cd048e015865300da018c05e80df0026024c07e862b01ee088c09186cb04d206842f38ae7075e1c0c0d8412380da018c06f80650162048c3f642778d9a39fc5b5412f817a01b4110909b005615342a380f700c614d40298a9512ca039c0df82770026193414c80d9025e115c1fa8be70d7e1b3409484a116f60a6a097c0d90b1e1b3400980bd01ce06fc54a806d00c60194029845f025e0fdc69f8b6b239e3b74258843d09920a54265429980da00ac4b2827700263e4414c84ef0a3a19bc1dc429992ca3e4457385710a3909de03680f70056151c2a6860f04ee0a6405e80e7037e0a6e1a783f0853301b430783b112ca292c74086ab13120cc424380071f8a230a13bc3b100a6402a015d12300a629cc07b806d0442018c0f9900b053209dc84d80bb113612ec0038dfd1c1634346b58df1136600ac39c8d6c8533014c539900b01ee01b4110806304460a6425d87db017a481c2418be71132241214cc29912fd057648088e70c2e243a07bc06d044203dc14d8dad05c2151c2a686f50c82259459980531af617740ae88f6893b1a9c435429b8ff6026414d849d0c9a0b860298a7320160b8224ec7fb0102448c04c80f7093a014c00388350b12224a41ac6331f5622f423d8b66893b0cfc1a78633093a17940038bbe8ff701b430780f700da01943fd88351e9a224a325c64b00d920d677887fb0386037407b84d70d761b0c07f8a7511251fee0298ef10b1103de03680530ff6004c41a80f70a123bc442240f7838601b411087fb106a037402980f706aa3fb407f81010d9a1b1c2b7879f0bce2b9c17040f7906a01b43fd801301ed1926424811a81ef014c2be86e32226192407b483580da1fec00981c31f1e259441a86e314aa091241ac0530ab21fec0098a7303863e3c12247fb80ca43b4307808312f90b860e180530ab201941118a73106a0b8406e846310a20a3c3e680830ff5214602985590442088c4fa82e180a629cc41a912308aa477c17083ef0ab60e2449142e188aa03740e1912300a615640318065044629cc1109113010615f44c68015014a3fb46dc82e1095224245484835838625f47c78bd31af50f4635f83d09057142452591829023104c0f2464381660b4c321480f979601a232bc4f10cae263219ed143173607c2092c33d0249200e02590a68ffb37145d082131a010dee1bd89a4802f2fac00b8b4c8fa71ebc35941318262038405d85188f830b5c56547bba136169c5604795969a31f41c98c6a8f1326c44dc425b8612096a36ac0bb1fda1f0441f467181763fb450487ba81ef13ac07b405780ae0392319c1c3102115ce12282410ae62ca2076c5730489015e07688b70c2a015c14d81bf13321e22076c057053602640df8633116e21e44cc8c1f209626bc114405781da196402b80e4890702f484d8c4480af120c076805314e6015c10f879520160bfc30a88b710f21b5433888928dab3eb436a479581da40e40e187899ff623d436cc007174d120e02b80ed00a629cc8058ffb043e07cc30a8637039e120c57791dd112619c425d8914890722dc30a805314e618d47fd81c3207243d447a8f710d7a1aec241844f0db22992227c6d908c5015e07280ed043e015c7fd82eb00a6196423384650c6a126c17f8135101a0c5443c844f0f120d0c3eb8ad48f1311944068467068a0c4c3c484430872121c00388f88f13014c1f68ce10976156a227c347069e0acc2fc4057838640e43ca8ffb00a6196453982ff1ee2015c2278463101a074408385e50bf234e41a7444f8386115440883471a320d3c8108439013602642fc8f851e02) (ReplayFast.packedGroup 6 0x3ec4c582af06a1056e2a785bb0b7a036c03e8429142e1514284805302b613c45558fe3131606c412584630892190412dcac9149d092e0c5834c83633c6c33b8f4482b7153c06d807d0852118c2a285bb134a1c1a03ec0db142e142403e800714a2258c612407d8ec2036c0f9807d000e1d4c5fe8c0d025e311a03ec0db0a1201f4466896312d101f63b080db142e151428485bb0b7a07cc003897513161d4c0ad84f1155615a45388a891e761db43b98f0d0e6e241c6858cef00fa0efc4758d0882b7001c27784330e0e418c49f86a702b61d64578898282b707941c48d0881b7036c0058509001e092c2a785450b7a056c183825b09e22aac7f1856904f212340d885dd000e233460a807f151e1e6212dc5bb0a8a056c383824b0a9e06c44df415b80a614242a2897501b6002c009800f049616ec4f3815b23562f1438387610c41036e12585450a1216ec2de805301b625d4238825b09de1c1c270833106520ee425c89e70a663c4406b91bb15e112e602980a3000e30f480f883c865316f4284854504b613bc238824b0a9e16ec194425b80a6036c05185090a8a25d41258aab119a056e3a681b90971044e6fa81e51a21036e125854f08ce014c28485450496036c2788aab0ad2056c12d811502262ebc222c9e71199056e12585090a8a25d406d815b13d2049c7f1854f1ff2111225cc12700a6151428484f10ad216f43a689e7035e069c19080d682b714242a2897509e215a48148fe3049628ac0ad874d07e706bc0d3819082b7092c184830681b7014c2a2824b0a9e13bc1f983b902b6279c06d415b8b7616f406b89171e22056c221837d084206bc0d38c1f09710ca619491bb08c914ce2dd8a690772245a270ca39130111c612582778a9e119a125d05700a6028c2dd85bd09ae14242a281a90a9e092c231827706ee238c2b5875886ef14244ba42778b7a135c0d4824b0a9e151482b85bb08c626941a7424ba0ae014c2a785bd09ae06a427086c5049609dc2a285090e0e028c555875884ef2824518424b89c21b142de84d70352068c82b854f0a8a14242dd8331069e15fc7f188db06ee299c457847104ee1e24005836d049511c60299057014616f426b81a70a9e3c9c37081c90e4e11c2270c5090a8a16f426b81a90b7625d40594329a39a205c7b64307800e381a146c42f1732046c81589e084f7028c12dc42904b609ec81590570b1109ee12d803301422c4404284290f9201e450f81b5163a05ec0c3816f085e10b41468b812356000c4f3827b16820c1c2b08457230626aa183c42f085a10a45eb89d50a120ca213dc429085e2e0431281b50b021bbc0de86ad13020c1c5eb827b139e0b542994307a0be10a42178b810dde08ac20f84030ac2115c17f88af060e38c2146c25b006602840428429083e1f244188079143e06d458e81870b12472c4f3828d13ba178c18488b3181e399a146c079143e00cc050825b0b1228b479f8b11085a2f5c3798b9505fa26aa12dc03301420214214841f0f9220c403c8a1f036a2c740c3842f229e0a3482b91cb13ce096a146c42f030e453c01980a1010a10a420f87c910622c74146845513ca096a146c42f030e453c0198079143e06d458e87c9085205ec7f9816f0ac217bc22d84d709c21aec35f82d516160a3456386850cc517be2178187229e00cc0508b11010a10a420f87c9106227941848ead17c6043433844e1964a17ba183cd9509c20c1c7114685968a1a1455846639592228c83288fc87331bcc58a426983121ac208cc6bd0d8a1b340cc40799fd2024c3e7826902320e6403c800715162a0420881e4873307cc036895a823f185c096411982320d4c33181fd0232451c08f8ab312de0e648fc4663823201b208fc1190d961b0c1aa889b1e0e19343d685588233007c0e4811f223e198c08f864d085e447c285801f03921b4401982250232203c233902b2251198e00a8224823f447c3314119806604645e68015023d198e593801e8557001c4bb8c4104de386208fc0df01ba047c5dc8616828f10b484340418cc60aac0a3402980520102504c50f09122f02484c9090a1617647e945cb817605720c7c98d0b96063a4fbd0151185165604385948af715ec43949f5810e0a0407681aa93bb05442f183268187030c85d49b9878e0a041e449b180ae0c0a4d7c05704591c9602988af197a2b940ed872486470ddc191499991063eaa4c3ca930e0902ae3ee886310ca02ac42749618b9a25823a9c6a1084e1d4c3838a2d0aca261c28789750c790cf636b90bb067926465c58990930325d4356858a92eb159c4ee47c58b7a142409383a50f8a155a4b2c5930a4e07e24a6c50b12e9248e01a895688db17343d18d730be21b7409c846c841f141400e820f038d245600d890f84261eaa47bc50f22ce390c1c58b0491eb2f345e248e7800e371a472c61f012d22de32c8d3c913700540374899843a01b2434c04b08ae21a4034487980a64512428c8e310dd1d6e3eb81d10eb5191e285864d084e191c8ed4199816618f484081989093176c62648458d562c3a41ad14f0ff740ac23347db802a0392161c2c31ee1081635e82048c8f1a5c34584210c8d1eb61a9911f03d604b23cec0531faa01bc096474384f64532381c66d1b511b962868fd48dab0da41b584e513ed19c602f880686431124190466f931a)) (q (ReplayFast.packedGroup 6 0x173420787ab07d63cdc33d84690922057c12f8a808117280403c89c90a0a009c07b8a6f003e14d40fb8adb120e259c39787330e721dec3d180af14da449c53f85cd01e2103c3d5896107d21b74236808b03b102be5008079139207dc48387330f461cbc3bd87470e72007c07b8a6f15b6259c01e85350a0a009c4a585cf159e164453f840f0f562be41f5910712c21b740a4846d0cee02bc4d945918342106c890857483ef0684891895a81ef3cb42c88a8501ee2a2c0d082eb1e0e2724315801f140207dc28289070e5e1ccc3a387a312c229fc89391b314d903de2c88a850c9a164454281a105d6007c0e480f7224608922c8c1a10d8610dc29a82eb1516164453146c38a6a0bac0d086c30da21ba43a5872714c62a2a374c6e913911c9e88a81a08dd304e44b341a180f20684049857480f301e42ba46e18a1e3f4c31e46df8886257a31cc0b70c1e01b213cc65908ae09e431c86df06b6281c5a091328dbf18e453e88c484f318e413c86ed0d62265c28891570d621bb44cb85111682115c8998a068c73092c42243c9973e0f22211c4230c711ae635c8cbf181205a466c4547884e151a365c67f1259027e81c809e8d731ae40b3816318fd1ae663181651ce516e62dc816702ca31822dcc5b91ce11ab62e78f888cef1ca43e590a08ce3059c0b18c808cc7201c59d87e08c9737dc3d98ba68c0f176c285864d0d72181a320ca1109ca44d2283c0790a0d172e2e588f0827b001c09e45958372165230dc6d10fa5183603c8a1e898f01e4263430580f20c12195c6f1065517ee37b8f2a8b7f0be4036407b80a601ea2c5c82d0e7516165d9822c8aef001c45040c986a603220d6c0d90359148e7ff89448997142c30644bd8a122612258c6990f61113e0df907486bf2d4c6bd43558a1e215a1a6c05300f63c6c6498584869719b4256834309790cf6740917e866717fc8bf432b8cd63e3215cc5c700fa171214cc243048e15dc382427f80a6279a045c847144901ee2c4807b0386022c2e5808b00f602ec2b5900b06aa162c4d7897d0477020c778407b800e01ea098c51d1e8d01ee045813100f6020c505864b11fe14246fb407b811604c403d823b21322c6423d83451bc501ee07280150116099c54a858901760d542c5807b09ca144413f85a7217621fc84d833d07ea44d42248c0a84ff2074700407b84ce039430784dd00c601942208a9501760d542b5817704fe20744ec8bbb0bc60ae44f8807a84ff19b41aa85a7069a29a419592048493343411ac1e51be1022e045858881a7034c413408b91fe08d413f856b048a4324124808b240e40342c58013026213a4288834b043a0a64419883b05fe203419942998a2208d413f856b048a162c12490550cda004c90381311702306c35686f108ce20ec465881916320a621a5c511046a09fc2b58245219207cc124808b240e40342c590550cda04c41a586ad0de2119c2018007144e044a1a5c51109d200542b582450116481c80690550cda004c007910b0d3a20cc41d861713763cf4199c44f08c908d613f856b048a432400a82490116481c806858b20aa19b4007910b217204c437688ff046a2c54113423585d6297c003882f1b5a08d217ac51105e9034e5ff80d318a2058c65d424984921a9c60d84870b1609fc00a806d0666070c1a5821d05ba025c0038b2511f10d2e036801506a6121c30b82eb05f20b4c2e8805b11f10cce2b5905518362f4c1a984cb0b7e185a13fd0b901c905de8dd8176849315ac12280130d4e28a460d41318ad606fc2c481312172092412290551dea0d0c7d48429146904c62c4910b20560d7c098868f095a09fc2e88ad7066509fe05d902b037e09fc5c3845e82630d7c05d8589221640ac0df858b0ad612c4348834b068602c4782813508ca2b5c098801500da0be48c7435f8b1202ec88581bf0b1615ac291835f09620d0c60082fb03fa3e9c26e866f001628d421690670bdf001c0e644b1817616240df858b0ad6432c5c08f0512b20a2a1afc35f037e3c144ac834317023fb21afc0bb221606fc2b58fe7219612c400a806500c602c435a835f0aba113422b8a6905fe09fc30b452381761624885902b037e162c2b586a7095a402c2f789af00ca018c83b845f016241d47be814f0a4517be2c4830b0d4e02ec88585ef1e0a026c1dd873d161a356a2f7c06d15bd178e05d883e8b17143c47f45338cb22e5a28bc6ed09162e4a270c9e50f3512e606c8f9088e314444fe443385d61e6c3fb43bf803a009c5ae43b98dd21b7c496434da13614c485d43298b120c2c154851701450c8629388b6860f28ac2e142f783e601b2157c007196509e6212915684b720243de8800849706c42c0807d222208a4116836d00121bbc2e391e5226e17ec33082cf05ed06c6377807d10e105de30d846482b72c4411440db8b36267203ec05301b601f40ad8bd101b6056c03e8093142e014c4d381a11612153c2a285090b7616f44c580a312ea162c0c18177095215ac82c8321151e26b4016825a82b701f404980db142e014c4d381a11612153c2a285090b7616f4233846309aa26940ad898b014602842c584490c5205dc016856b20b222bc17f8ac91499056e257844d131501f606d854f00a601f40ad8353003e07240d882ff044906c65e6889e82b7036c03e84290a9e14242dd85bd02b6) (q (ReplayFast.packedGroup 6 0x6fc0ae80e900c6026404d851b20ee141c81580fd0c6e12b422f40fd837e057407480991002183c08080630136146c2da850700b240ac198818d0ab60d6c35184c9087203f44694121837e0482400c1bf20561fdc4008121817a0574074880902ea063403180bd0132026c0df860f0a3604045f38121100d202603180bd0132026c0df850720ee146c31b8be7094a201e7b78ce109d644ca400d02b16311fde07380bd16311fae4f287f1153e23123f2c0071601078608d902b03c211823f0ccbd11f100e658484290071188e2ce862311de04b23eac6bb0dde29d23ddc589105a1eec23345438d121b821bbca2b06ed047613d811c86ef0ddc379887086ef16ec180854306ed1cfe0b28caa8dbf107436f44f189e227bc39f44f195fa13c239fc73f0d1204aa278c9ef0a16460c278856702551f4e080860e8f9707cc0f247c5832e3ba47e084528f8307f450e8cbc8f771b0c04b410d821a23123d6c06d037e1eb23dad1450f6a230a3d9d14d1e951ec635d8a748f5f016c15c47ad81ca014c2c487a580d603a23cdc79b194d03f607e88ec8be313fc2f8471b94fa1c6a3cdc10f106d1e662f5863c81c31574017803301c1101e1c0837f0022280c875413197ba04c46558407055d1e267aa886c88db077c23647738452417443b476f88361612178cba31a06376c00e85050f56071c6e987331eb21e8c17847618fea236484288aa8e0b1c14855475585421ff2098cbdd0812105470a401f803e04c214cc01f05311b8600f86e08c0f007c3034119803e04623a9c01f130d1d3600f89ae8e97007c4d8473f803e28221bdc01f06f51cee00f8bce8e0b007c3824199803e0662398c01f10a11ca600f88f68c8f007c3234489803e1222393c01f0f89120e00f848280cf007c0334057803e015a38fc01f1055195e00f86568c87007c3214719803e21ba18fc01f063d0c8e00f83228e17007c3dd456d803e15b210ac01f0429130e00f84c280e3007c03846ff803e2f2237ec01f0dfd1ba600f8ae88dbb007c5b846d3803e1f520aac01f02a908ae00f822a8a93007c2a446d1803e2cda22ec01f08b912c600f84b08777007c1dd458b803e162a33ec01f0cf919e600f86788997007c26546cf803e25c2094c01f025103fe00f80fe8403007c100444f803e113a29fc01f0a7d131600f84c48d93007c3cc46c3803e1dba26fc01f09bd1b0600f86d28cef007c4d24665803e29a225ec01f0979000e00f8002849f007c127464f803e2c0a320c01f15a5126e00f849a8c43007c310436f803e0dba223c01f088d18f600f8ac48717007c1c541e9803e07a22f8c01f149517ae00f87ae847f007c11f4019803e00622eec01f0d91175e00f86c08ba3007c31e4387803e0e1a2c8c01f0bb9161600f85d68aeb007c2e84561803e15822aec01f0ab9146600f85188a83007c8d843fb803e0fea260c01f098112ce00f84b2895f007c2574421803e10821f3c01f07cd147600f8c6c874b007c1d24101803e0402158c01f056106f600f81bc8357007c0d5451b803e3df2095c01f0255049e00f812681e7007c07940b3803e02ca058c01f0161136e00f86ef0cd60e92209c01f1e9606f451c41a1882606820a5c88b02961fd225dc103192511b68c6883e8723007c367438f954a38f48e443539f421d02190c7e1104a21ca186c0071a2609b470e4301803e147213fc27f097509ce10f832084bf007c52f424188ae30c20fdc5790b8507de33688d083af170c76b41c983e601b43d241b9858a3d620d4d0bb240e26e209fc13f0bd5068620882ae81ef143471c40ed800e328a06ac05f0e3e1c4406a90ac80bb1c643858737000a017448340b58b9a103c186406f80de37da057ce091ba2298c706406b803e037405d80b700a602bc140897b01da02d407b806b044a27d4539406b80a602ec057828112f602dc07680b501ee06d4035821f0342287453941a1803e014c05d80af050225ec05b80ed016a03dc10f824106261f3428e8b2481ef007c07b40b5815e25ec27580bb000e02e406e80b7034e06bc04981490352343468a8d130b5a02d48fe81a10b96435c03541a181ba014c50c40b5816e02ec05c8149045e001c05e80530662068413982290e7e215405a887c835302bc4bd84e709d602ec05b8241000e037405e81b5034e06bc41c8ed10eaa00d41c890ed085a106c1368109062627420d0c01f12f613ac05d80b701da02f40d381af00a6172c035822d135e16143e08699166105260f988870f4903de28e8a98815f03741c6855b015e0e5c1f740af9ff603741c6855b07362caa045d1a90e661e8c31884150cfe136a03cc05f0fc9007e003801f140201e40fd81f7150901e60458a8b0342445403c80af0c5603dc537801f03922912057c08b15160684491857480f303dc537808b151601e432788c680f3007c542851b140213ec03c89c901ee29bc0458a8b13f229b40138f550e621bf42a0872f0e7203bc0d08513039206e40d4911521f219444b38229138a266c01e81d70fd610fc332408b940201e44e480270342007c282808b150a07ec7aa87330f4602bc53f912714da173c0a485f1082a2a0466b8574829318ac0d080af14fe007c0458a8501ee29bc0e48353060208a43208a77071e29ea057c01f1402022c54281fb00f227240138f550e6a1c5c397877b0342) (ReplayFast.packedGroup 6 0x5ec033c9e512d1010600f830305f6187c2ba86ed0b2219940008037023a432c3ac401f800202e400f804102fa062c4c48d7b05f60c0c56b86ed0e0a0b540934041800202e41f8401f800202e44ef89048003000400f86ef0dda156200fc0c701de2624020801f0686019c4f98d7b120a03f41fb801309821f02033c01f0002010406380ef0d52019c3348343006e40ac4c689e50ab5019e3348343006e1d0c07e80671ff626340968777065d03f665e890481df031c000801f031a12b435b8a5d1f66206c4e040c78002007c34e8691074a4594000801f0d2215fc39340ab8b761ba2020c5630003007c00086ed0d3a010459586ef0755010600f804102ea06041a180010dda1a7c3778007006e40ac33d815f1f4e29044c6884d155213ac27780ab0fae1b3c13e80c70392010c07340ab997a020c0c08331015609f40f780ef0d92003401a82d5026a10040e640ab839202aa077c27d047d02ae1f189d68083007c000869d0dda1adc55b8a6306062412000c0010156001c00f8343006e40ac33d815f01de03f409089f30082415457681490d9a2aec2d382e900861f5c073414989ba004c007856b0d22199456b872115ca13043598cbd05e90106090800100da3b3407780ab058a1adc0208a5c824303f400080ab000e007c1a180372056121c3538693024204ec56b87e0824322c44f2897e81fb03bc00080ab00da007c6bd86a714e21f941628ecd0083001c00f8343066240ac33d815f10c6216480c875f0eae048402086ad082a26f2077c00101560b14003801f0686057c0e480ef157635ec3f28a710d4e01b476688a9082a1ab404782cf0ff903be05581c901de0b5c2c940ef803e0d0c0558001039203bc00380370cf6057c127866501660d7c27a82ab0d6e29743348247082a2254766875481df0b7426080b306be004c83f40018156007c1a18037205606040c6817501fa000407785eb0d9a1b1c71e85c90b2503be000902b006e007c1a180ab0302063407e817501de1a4478286e90cca19f430d90031dae0842077c037003e063400080ef0d5104fe257825081df36cc03380610719000600380ab205600dc00f8343031a024c16283310cf6057c43188590dd640643af875702420104000840322e6423c4c485c1092d0006003800101de04fc6888a531c3500061578c8b195e208c3dc87bf0e8e1cdc0008f54827f001c077813f1c3e30a468b413f81de173c78986ad0e8e009c3dc87c704e901064738c9f1a02370c2828415120e1e2c39980410e0104861a1885906620a9c3eb8f63153a218207ec1c901fa262435485c10cba36cc143885910ca067442740fd8392024c19885790fba216409f8aaf0dd2213c1f1870d10c902ae00f8331006e40ac05586c701fa15e40908093030205d43cc81c9027f163c00388630fba40643b387650e221e9c2db829f10ba166c432412181fa007c35380ab0d8e001c1a1867b02be048409f81b30c7a2aec76680110fca2dbc53882bb09ee1054150830e827f001c33d81c905f601b40fe82f11bb610546504121800e057c6568d111c3631044a982551c1e362c3eb8abb05f600ac6ea40fd81561b1c00f8331006e40ac4c48487030a05e43cc81c901fa2794795876881fb0724003819e8157007c1a180372056171c05580fd0cd204840e4885a824f1b1418d85950515048609082fb03fa2412090c01f068600dc815818102ea26340f490031dae156a07ed02b006e007c1a180070b8e02ac35480b3090e06140bc80fd0a5e17ac0f740fd866207244f2819e815715e434886650156072455788630fba219442c84a1109d02ae0f5852f03de2b0c571401f8156007c1758cbd03fa1bb430f88e5172a03f40cb868f024e402a07eccbd05d607f447286ed172a0ddc80540e9800e26d200fc0e90156001c01b902b01fa007c8478c1117123f7442f87f511ae1bbc5ac829a803f03f42438625170214dc074806d000e02ac33d815f02420c0c6818ddb194237244a98abf1ba63c1485c841b0cda0e84145801f13d504863128b81006e0aa405586ed06ee3f742c888e10da103f60748007015603f42568dd51bce0c0c129834b1e0903f601b82a900da02ac815908f01fa04848b988668243423c252869b0bca0ffc2c2830b0c460ddc18140fda11e082a074c007205628340cb40ab87e202ac35884a50d56453c01b902b1442028401a82a9040a1aac44980e90dda07dc13240e991261ac424380e9027e2112074c007118e279429e82f3111a263c29d893f16ce0c342a983fe81571ac42438205006e40ac1f880930f92224c58e80830afa16a401681bd1532052405540e79a1a32a45f28e0c81372ef4202916c806f06fc04d8a9501ca039c3ed82b1017a00dc074819115f61a7c349836f087103a60df809b01ce02dc05d826701ca019454a82b10882200476e8c4d01d2062c28c825881d306fc04d80e7016e099c0728065152a0ac476e8c4d01761104400902b1dca0cc428c80070aee361a01bc1bf0136039c05b826701ca019454a82b101d21ad460f803681d312b41b540b9830e09a204dc0e90136048406e80b901fa3c247d686d881fb03a405c812100a603f41c18b4100d503f607480dd135628ac03540e981fa026409081bf02ba03a430780ff189a018c04d851b070200544c684e7222210e60038e0081fb))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c023902b12fe2e3c76b40218082019c1a18047004200ac01b902b02be0484348869d0d9a190c7b386a7024e279456841278d4e19ec288849b13ca011455688cc82430104033811d8cca163c01b8579066240ac3f5404180ce0d0c0238021006e40ac08e85810afe0484332859b0b3a0102090c29d05fd04763e180670686011c00080ef0b3a03ee09d8d7a81df093c4678b0e80cf011c1f88047006e40ac03380470056065c34d8021000201f42e382ed226e0bfc3ac8b47056a04ea023c0ef00fe00dc128804680a334346df8ca916da28f44e54047805603ec023818d00a200040f980372056279407ecd0d1c0e32a44088df081f70144079c0371ecd03be0238021205624bc364404781de014402340ef80a2008401582eb006e40ac07980ef0d7e1a7429b800701f60a242bc89e5075103ee85c8f0505163b8c62640f3806e0144015902b0cf6057c25284ad05520c2c1ff89e51ece039a077c03700a200ac00081f3205603bc3128591000e23848b989e5049103be010803700a200ac815867b02be1a440c080ef016603cc05fcf67017d03ce12884af05b20bfa077c051128e00dc0288007005640ac33d815f017d031e0f28d0c817f0ca4044c9e51b7e3834654876b1be1013602680010496423c01b82a90dde18945c08fdd15b2225c1d08627000e06da028c04d0002092c84781b0809b1bbc000804d119e42cc52d404d8dde21145f985c08043001c010404596da039c7048e0d1a1a32a47ac84f7004e0a846df40218dda0084322859100020be40158037205619ec0af80450b0e14444f28df101ce3834654876b1fdd011602686ed004219142c8802b006e40ac2c08377032e0d0c3488665159a166c020d0550889008632c8007017e000401b8645008a0084020804d85d6031a020c6ed01de1dca010c2eb0042001c06389888043000417c86ed008213a415e804d09ce011445880bf0c8a00ac0f9803704be19ac1278089043a3d9c010805105110086376867b131a3e9c1fb8ecd00261dbc09880210f121ccc3d187510d6d01460d781a7036a04fc0c8404d808a22c4023c2eb006e1ac47b380c6808b02fc00086ed00820be401b80fb04be03cc49e84e51126013411489fb008e011407e404d83e2014402680fd8d9235ea07dc0010d5626240c281791d9622b2079c0bf0c8a1bb4020825f127a3ff41af40bf800e066c322800105d602fc063808901df077c26140c7a056283205fc6ed0082000401582eb006e40ac50682f90dda26248bf917321f619ac49e876113ca1b442198bcd00be0e32044c989050e0a2c05f83f6808319b4613402b806e00040158041018e40ac04490dd0d61031e111821d0dda051c28a8089100617d2044c73b214d010601580b9008202248a78265146a19b4334824704e10226000802b008202e41a1818b131245fc87d866906720d0c01b902b2132021e76b897e808300ac41a802b0002062c02088cf008200ac0c5898902fa0d0c05c8d7b14e60a62020c001005602e41a1817d04520bfc69482d50a3235ea015c001006e00ac1b88041068605f40b8869d0d2202c4044808701560c62043c0b101120be40438229088e001c84c800321cd021e03e854d16aa06aa020c02b0002010406386ed05f2021c2c880ef045201f480540ef80020dc401b8223100610e2063c037000201040558229100640ac5e682ff17ae28ca055c07d08dd022602390a680830004020821f043a00dc77182ff1a520b5460d860d0eb101060008037005640ac17c8087008204742c08066810f189430e84ad02fe05cc589856080831bb47ee902b0b22161c08e824b233a2c4c22f914303e2198427685750f8900ae1b88001036206d401b860d205627940158089078606a4466402ba05600dc4f281b50c1a00040f9801f031625a200fc84d2056001c6f88d0d1c0e0fe40f24001803e000402080ab018e0d0c0c3817d02e21a7434886650456021c058844d0056137439082df0ea500ae25582890cfa00aa043c0c7068602ac000801f0d3a08ac0c38041036a021c3e084aa810f021c26e40c78156010400f8001006e03bc06381b50c1a06d43ac8ee5102a15ac0438bd30d36137413e8c4d01f60d4461a8cbc81df05bc0a88a78818f000401b80c7006605ec13d855c818f010400080ab003e205406381a502fe18940fe8cbd186a025c7c98ad6818f40ac0ca80f301623b3c347869b0aea1134589823d08c102ae020801f000200dc815856501562e044d384ad02fe1d64140814f0dc64554793900b0f7502ae00f85650d8e1afc3668041000200dc81583310686061c0be8171015603cc06389d301de12ac65e8097074a12f2077c06d0aca1b340038cb709ba2aec8cd909b146a07e420180430491031e2b286c70d7e1e640fe84ab09ba4154007919b21363aec76b81f913ad02ae000817102fa061c36386bf0d9a01040da828101de12ac17381fc8083001c00080410d9a1afc36380c702fa05c405581b501de06d4366806d05f60ba407d8563000e274c6fb40ef850619f2055c00102e205f405882fb05aa007c07780ab0a6503be17580372056072419040c78082001c00f8001006e2e0450d8fc900dd010600f800105f60c0c30f86ed15ae19942ba866d0456010439683771dca079c5a340418606000417d801f0c3e199401b902b0082) (ReplayFast.packedGroup 6 0x11c00380010042143c35186a1006e40ac29b804d16aa0a541ab8c14809b011c003800100421a8c1bb824b211e0134010857f00fa000433a8354809b0bfc45780e8808f0004010850f0d121a5485c8f050ad6122c62685db1556195c0ef820921b500ae232862900cd0086015804d008e008400085ff164a00dc81584e08057000401085ff2056011c0268037141e148c3b3802b0bd202ac049809700fe3b5c40f80870c22019c6f140ab87e22414232823300cd025e00080210bfe40ac023804d006e283c2918767005617a4049807f066e207c29a861100ce224c3e68083083a119417f81d110fe0df42b98f35126d01fe06a881280cf1a6434680b2809b03cc023c02b23850086015800100421bbc87d845d161d008604b804d0056000401b8047015601fc04181970d321a3401080b31622019a03fc00b000e000401b902b1af6224c0c0808500fe1a64829884d09be026c5ac8782815700ac0008037015635ec44986990d1a00840598b0700cd02ae023802b0002091c33485d12101011e026802b0002313482f83430e06180403980830dda42041228047212e22bc3e64097812e0a340004097800200ac01b8b13214e08b411285270996478a043c00720f50136000804d0056000434b868b016612b401b87c900423cd4033c22d04520e2c3e8402b8056025c7db8067006e40ac04386cd037a167419c402b812e00ac29080010a161b1c35f86cd015617fc20984b28157000404b8067005602ac2858ed081570f440c380930662001c000803720560aa4309884d1c82026c1ec8901122602b43ff4097800200ac28586a5009a060c0c48893000236d42b7818f10923e82044c123115d019e000802b0a16468c2cd8da4805700dc000802b2346019c04b8ee3045a02245889154812f00dc01580670b4e08a459180898002176c01b905f179a0b02033c0670056169c62680fa80cf00ac000808909d2144c03380ab030e025a055c067030205d400085a30b3e28e48d185a701561b245db8101098a213409a8133235e02be17f80708157000401b85a30b3e28e41e2884d0552390204bca9d006e00042d38db520be168c2cf8a390b36001c0338331031a026c3294089806e00042d38db520be168c2cf8a390b36001c06c85d9153a019c198818d030e194c4b6809a80cf169c033402b806e02240159010811300ac11380891f6e2aec6bd402b805600dc81581d712fd0226000804d8d4a0fc2015c2eb000e000401b902b0056121c25284ad0d4a10d421882a91c820134033cdb5112501362ce8ed71be23814654840d131d00ae3638001006e0f440ba8181005616840a080451a5100ae1e8818102ea00dc026822900562bda026c03707a205d40c0804585623cd2015c229212a12bc06440218256117200fd05f146a42da000c02b095a000401b902b003e279425288c5118222f446188890fe21b9c3878a368003008400088fb005612b43fd402b803e008400080372056011404b80670dde23ec01585810496089c1168049009a22e4374805b0b3602bc7eb917307b10136026819680cf011401b801f012e019c82a902b011228ac4f288cc8113011401b801f158e025c033917301121f5c54e8ad511aa3a440a54089808a00dc00f8ac7205619ec0af8088812f0084000902b0d62025c1a180ab01721f5c52b40b99f9600040228037003e262435880ef158e40ac33d815f13ca039a055c01f000226243588fcb01de0d0c010809701562bcc15e8635044d02ae0228037003e00044c486b11f9603bc8158ac703e6057c4f2805080cf417c1a190b9032d011602280b90002008404b872a808b007c02280210002019c055869d02e205f434880bf044e111c472811d0bd640ac31482df0162030460f8460817f02ac348869d00ce011428483a509362d54332871f0c3a18642b481ac81572e040338021000200dc09080bf0a1214944ea80aa817f02fc090c3cd078e3b9401990a2817f089c1168055214d019e01b801f008a40ac033905f068642e476b896880cf007c82a8037008a2b1c8158ed7182a061c46640458042000401b802b044e25e4116402b80fa233a00fc02b0042000400f86cd0d7e26242ce85a11702019c02290930f26076c33784f905c5011600f8021000e169c2ce8037205601144578ed71ba101162c7918f0a6a3b5c3da8dd0803f00ac0008045003e02fc80e8f4a817f00ac0108045003e1bbc033800111f640ac1258aaf03be19dc23040678cda25ca022c02b0042000484881db1f9618941a18aae803f008401b902b00ce0d0c00f88af21323b5c0038dd0803f019c1a180210056000401b902b0cf6057c04b8665155e18740ee86d713ca2e0c8c8801f045a429c7b38044803f0d0c557802b000207cc01b902b0cf6057c4cf8509051206bc0d3801f032216c405f401fa05600dc4f28f5d003d025e37685e680cf00ac3588b41005618940108001006e40ac03389d50a9a025a033c8af1ece27946e8402b800200ac37780418b3a0ae2015c0411e2e00ac25684a5006e40ac33d815f1dae3d9c6f18d0d12d209b451d82a91c16039c18583fe8083129414b9003076500ae34f86a706860cc4243803720563d4484c8ed7000e27da010c02b00ce0d0c84c8041006e40ac76b8020808f069c5ef828a80430084023897e805700dc02080670042)) (q (ReplayFast.packedGroup 6 0xfbc05182a91a0e37e4010826d1bba341c280815f0216019c54d80750136389401440679bea37ec33f88c8806702b403e8053000e27041f78ca500662c7201cc54f00a609ec2334019800e02b40168ba700fa00642a2805300d600e43778f2b017100e62a2807d015a0064016854b0a9e02ec2cd806b1e7e0c4420c8053016203540af809700720d9c1e1820116861e8201cc4270a061064214840303e6014c8e58073173e00e4057806701e200a2057cdf303ca343a039d1cb034e06bc78b831100a60aa405781cb00e60b32014c78b0052341a04bcf2b00a6025c3d08edf1591025e20c84290072025a06ac05308320c4479f806b0b3602c425a40af856e02ba058c4a323c212140e28477016102ee2a2807d003202ec035c5fb17ed006613b80ad0dee0354035807d0a9e1ebc26a85fb005a151402980a7174e3eb41bf84430032002407c893f0ffe0f5448040d580fa02b413b854f0dee1ebc2fd802d00a6000406a8ed51f5a2e9a06ac0ad04ee153c37b87af00fa17ec15c8f51005a2e9c7d6800f0dc635ea064ce671cda39940138d308183152c2a784830dde44a2013c0270181006e6588e1300360322068cc1d1812321c76680c118f5032624381311962388468a80c1920e1cd438b872f0ef61eac8f784911e6d02b67838ffb1f6623741cf91591e12002c056807d06221f0c46780bb0dee298479985c50dc602fe1a787588177014c05cc9e7014d02b603e831100a6233c016854f0bf602b405c80bb13fe0c2205dc841091a43bc05d90ef066a26a40ff40bb88f60f7c55040b981a227fc3ec8495100902b62fd8053019a20140038e1b195a31047078e19075a3f12016c053167200b403e83f0805b014c5e6802d005e429c39d81168157372c6818ddb025e3282016d123044201f40f98007015635ec52e89c1182600b435b8f3b082e1db40f28f0d181a342c68a84d9077a2dcc6848389014d02ae0298b38814f029c003807d1c1634347fd912e814f001c686807d1c1607cc029826d13b625fc0518b1d1bc600cc0c680fc813b04e465440899e0e153c110807d00a6022413d84670bf63b4c5d386f70f5d0226783822100fa01144e0839712fd0116003863a805b029c016807d00a62ce41f8402d95c2029c03e8053005a011448286f7011101163268a2f15c228543268053005a22bc055402d805a2c4404e878d008902ae053807d15c22412053d11515c2142c326879c812f05e46158200811328bc570864d0a16025c36685990b2e022204bc2b900d901ae2a78608809b0b94686402b8c9a1e7c53986350c8d004e00984e50a1617f430182ff1dc60c0c03f82d305a2018c032802b02b2070c5cc402b80ca02f48768aeb05661d6c2314013803e013401585db0cda157c2f182c10026416c449402b803e0134015806b01be0fc2035c06b0dda1af4026802b0386069403f85db0c16107430384650a4a244203fcee3148901ae00f804d0a8e1aba026c02b034a068c00f85db0d2a1a2403d8103065a0b4c1678bef0fae190c37e845313de070c04b80df014d00ae00f80530bb6013403586950d1201ec015815517de01fa053c2291f35025e07285bf08c901fe029858680d7176c026801f112601fc0da806b00e6146203fc31f08e901362f180bb136d010e16885190fc60c7a015c0d9017a0c8a00fc68d0d321a94021801f21ea01341f2802a809b1a64352801f21ea014c02186a30d1a176c3cf804d01b23e8403f83330ca2117c296835918a609040dd80a7204101fe2328467099e17745758b750a5901362fe860308cd011e04d879a803f1a8c00f800100e60d12021c6a30086011c51f83130d4644740b086990d4a43d42ed82bf00223d6458686a30d1a22bc19985fd0ba203642c540478bb628fc18986990d461a3400f911d008e22bc0fe85fd0c9a0d4c0264047a23a0a3a021ca3f003e01ca01bc1651951007e0518001803e011c0008037205601fc1a180ab1f36025c2e1806d011e02b465e8dd100860a3c84c82cc815b17f42fb854923463e84021813b0ab502ae0008047096201fa04bce83096216aa03fc0070002011c7cd801f00fe32f43e6407f8002011c7cd806d003e00dc81586ed0bfe17f42fb864d1266023c03f866d20be066411791a31f4227942d9407f808e01b40008f9b0c9a023c2fb801f0dda00dc2fe8933205621641f18adc803f000435186890d2a1a84023807f032e3ba404b82fb06062b5c5ca85ff02823a04589801f1c7a1df4875409780021a8c350807f032e143c344842f0232025c2fb86e10721025e00086a300fe011c65e881480ff011c0368001012e02ac03f8cbd09c627aa055c0010a1e1a241bb8b550ba1025e02380010a1e1a5417d8303172a0ddc2c3407f8d121a5424486dc80cf322c658826d01d90136113822d009205aa023c0010042143c35186890d2a1a8401b8047032e1d642b5804d0bb63bb455583550a4214ac104815b0dc50136010856b00021a8c3448695189a306c123804d016643cc51a404d8ad6143c36685d508da2aaa023c0070002008428786a3006e40ac023804d0066428c03f87c90552183405081b5026e025c22886cd23760f3c2bf806680ff00040268021006e00cc28786890d2a1834050809705b201fa04bc6c3049628d203fc61f053a0b7c2bf84b3044d019e76b8c14809b) (ReplayFast.packedGroup 6 0x3202014cecd00ba00a4135871518fa1ccc3a4405d84d63012014cf370b720d0448a401b8116006c8ac800506b614441b68017007a3adc1cd8ea28047059c413401b8036022c060401b81161f3c003801b0e7e209a00dc01b000e001404580010db609546c4401b800e022c6874005807a1f3c045807522b2008c00d8c7b1d82357c66984151d7a00a45f6806d03e6241c39a87170e12417406580048053357c1098028807b02e47d940299abe31ec6698415120e1cd438b870900be001200dc07512a202e401480d5049a2544216840300ea4564011802901aa022c05c86d7171a02b4003801a8053254405c842d0806008c045807522b200f4014805d19062d3c10980d080bb456403a802312a2100c216843b007a02e4014805d16c22fe407885cd0e261de202ec951080601740ea8ec680bb001c65885cd01e20174268403d92a210b4201802300ea4564018804b00da41740718093007a307403b8c988127321c157807782ca209a01ec1f3004e30241308cb08047022c03a915918fe358c7628eb912a21734201842d0172336476180f1004610ec1f487810e6e1d2448382f717e1008e0788d6300461b5c06a8d79040e2fc401e89070e5e1dec21f86fb23de36dc03b846906ce3a82045c44308361b5203ac08b1d96421c82e804b222245642bc807501aa139c27283830896115422b80930af225fa049c0bd009600c42a0844f0fda055c7c8898900b6237a045c0750116412c4a8836909ca0dac0048385088602c2045c08b00ea001c686408b81763ff42728f3f01721094216841b080601d48ac809319923aa45f08ea31d4a19fc3a4821301161cbc3998e490e721e8c4118e27018609b406440c397c203a46ba82c9058a098c12b8dae81270efc7fe84e709e6024c1b980c301b20abc7598be901e2084c0e3878b0e5e059c3bd8e6d01de174c45283eb1d3e11a47b740ef9ffa13a418a80ef1d3e11fc23540ef9ffa139c27280ee81b30dcc0498ffd09e6030c1df867f01b22d744878ccc81df46d47b786c9069103a61678263050903665d8802681870efc7558be31d5e332c10981c7122a1734078878b0e5e1ccc340877b0f4647bc1f48961028a43c4391816c817702e4212842d080601d48ac80bb018635541378c708187030c6398c17169231dc6018213004d030e0038e0d1a1a19fc003910d195102ee20d8075016331bc1378d5280eb02c405c80c300ea07ec4f24075818609fc03a80bb01621094216840322b203641be80e5006201b407181f3104e001c2bc8a5d0d6e0aac0b280271819038e0df920c81b301d406a80e4818701d4058845508f2030c05e80e301ab44442729132818702c422a86d70172417411480b1084a417422a8579017203a422d847900ea02ec216840322b215e4061829109ea03641d580d481b303343318e1680eb02ec05880b9084a10b42bc9159006a3ff42728f3f00ea170c06c845508f21b5c8998655018608a481c80c51daa0a440af86c91a22386c656868512a5036605880b90af2170c03a8ffd09ca3cfc2738035084a456413f89e501de1d3402580d90a82037c44185a7150e2482077c06d08e6001c45440e99e8611e2073c6bf1e21038622a845b123a1ef449540759ffa13cc05d80b1017210b42019159000e01d406acd13195e387c01380f10cfe17346b981c90f721b5c3bd91a480eb001c7fe84e709ca00d405d80b10172109421684030af245642d680e101ce035449680010736262406c8bb516ae009c0f981c921c601d206ccf3f01b1039e2d680071ffa139479f8035016202e42bc91590cf619fc2e1839b176a012c8998aeb08aa27947cf81570a8103860038ffd09ca139c01a80b1017210948ac8d170b5a001c79f85790cfe0354365839b13122da406cc04b22662bac22a89e50a821fb47c840d580a61ecc40583d507be24347a18928817702c405c841b0af202ec06a80071c220e6c5d640d59ffa139479f84e7006a109420d9159009644cc575845508ae417406e8541089e055c3f68f911312016c2468e0e817702c420d80bb0183001c61f40bb8162106c003826f1a1d02e628685251e1202740048457222d02c64a88fb3210e0dac004836909ca0e1422180b9209602c205ccb7707363572058c0b104de31e2058c39b04de2d2a057d1591d6a3ab40578403083610b47538027199d02be1b4836b12a21394004913b1d4d02b65f68b6117f2009c5f840a78002162204ec5570032154204dc09b07a625243de8942813724e43de8930812f149403e408982ee02ca03ec94d003217ca03ad0c51ffa13940f64073964a01d427784ed05d601cc37984e913860a8c149899d084101d603982eb162d01ce00c89de80d706fc7f985f9032e045461040678032170a026d01b0afe16042768543172501162d085a5231e13fc28782e0807301ec3a040339ba202745d5402d823606fc07040218926296200cc021003100a60038d14804300cc056802d01120a34096401980fa02b43e180390032001c01081f30136079401440398066153c484841d018100ce00c80ad00fa07cc029800700660aac4908d111c3209b46f3879122e6044a019c07d004200b40538033072e0112019c019005200840f980530146415c01c81a103c900a600380ad005a0132010c033003202b42a5854f00fa07cc02980071382))) (q (q (ReplayFast.packedGroup 6 0x18c00a8065068a1a74348833f13421bfc048805b19d20f04700404580ea2a54023804500a61624000835b00f60c2c036806300ca16fc2ff80770d4e2ea419f40778bfe00044cc847b04f101d6023804500a61624000806d00ca029406f864f00ea16fc22b8a9280eb014c2c4800100da019406f864f125e011e029858900022d041ad806d002a019403a804700ee02948d58aeb128101de03d84aa808f01140368015044e011c592407580da00541138045008e2c94022806d002a089c023805b1ba201b40228015044e011c1ad805b1085011e0298b410b1201ec0368063002a01d42ff877f03e101160298b4100f601b40318015008e089c233807503e201143a040758b12187c36188e4808f119c03d805306b6162400085bf008e01d431f86c280eb0d1444c8b3302362bbc0038d8116ce227411888b4808f014c2c4800102360d6c03d830b00da018c03284bb0cda17b435388830c1e2e44083843d165e001c023405f8c1e037407f405d89e218d42fb8b3e80a3149c04e403d8a4e01f201bc037187900d618083a5013900a632c80190605009e030919e8017001c0058053004609fc22a845b04b60f5448c40238016109420d80050b36308c1e681af004e19cc7b68023035e120436281b5000a369c4794027800a002c2cd83cd01ae292427584e70ae2009c180809c804f002c00280d70b3626442e1400b801600944f2400b804a003c20d8425000a09fc58f91c90d9a1afc363800b0746001c216842b004e115c8c782eb01ca0d6c018806d0d52018c07180288017448c78482390016120409440298772209c266836107ba1d8c3b3892912361c743ae902d2046016448f82390901009e366800f000a11044794025800e1094002845508b6009401390f50c661afc8e4912d01c2026c1e9890b06ba240a013c45b08aa001c07083e104b500962168425001e001483e87a917ea001c54a87f301c1008e2e1888108fa12040d78f570119006e7028e0d1a1a009c654400f801e3b2c7fe9087083600d400284e70046009400d806d00c620c4029835b1ff600a401e88c50a72231c22d8a270b5d00f60038e088053001401a800f210e106c7fe802300363b2c2738025163e014c082401780da037c06e83d701fe074430784af002e0b6c30b4025897e3dbc036802500c6055a011c0231ff60c1a011c15f001e421c20d8ecb06b6051c01a878f000a006c03680df01ba02640f990770c1e009407f8ce1000e0414028401b9672003e7fd800f140a023c42d400f8036003c01480350f1e1d2a007ccd7001e006c01a878f004619ac515917f0e95008e011800f006a1e3c00d805705d63fec00283630c2a009420d87df019e22a410c89c70fd10096240847f0d8e02148e483b4804700d43c7801b00ae1eb2007c0350f1e006c02b800f00520c0a010c0991e021b22007ca2b00363fec002802100020094513800e8043001400d8ce1006a1e3c02b805300421edc00388751c1500867fd827f1761006e01a80a11ff6335c011800501460004003802119ae0214040841b08fe10b42018ffb0036008c0f980350f1e028c0af8001061232b470d8e171a22383c27b8934804700d401490af004500a622d904a8047028c011904b1ff6006c114818102ea17ac0c3803508363ff42728029212a0b2c16786c902122e7c1c34029830205d41148d2907cd008e05181c1006a00143e785370326199c838401ba09643547fd801b14560bac2e189e517620cc44eb401b9ffa139c279904b0836100c5158cd70f9e00d43c78ffb000a028c2e1815f0d6227940118bb10af6006a011c9ff02a61b1c161401b9aaa332c49a8ea2802f4314442864e801f014c670851e80133a6c75e839317d900160028ffd09ca3cfc01a80090096035482e80df01ba113c3274009800a28ac01e8075049a0024872820d197100268ac8075007a00145158009049a170c66b80af13ca1d34239400988f200147fe84e5209611541c280c5001e035479f84e719ae00d43e7809f0d9207048f484d71ede039a002c075011600142128951205e001c70940058f9e022c8ac80050a2240bc1ad836d0012006c011801700be017401486f7019a014c0038cad02720e9a02ec0050a220db4004902f06b6006c011805f00ba00f47a0803d13da171a02fc69d0d221c641b7844908aa19942d3859b01ca27945638e0680470014288836d0012006c817808b00461a7434880010e3217741b7844908aa19942d3859b0a522574513405d95fa160c1c284490b2100a657e838508aa115c37c402380360014288836d001240bc3e7808b0286008c2c48a2d08fa0e141c18455091a0fcc8e540238ad214441b6800b076e0f04004814308e21a74398401b803600143e7835b1d9a40bc201803d011601d48ac80290046017402f85050d0613f43d5826b167a084c603405f855e19c407881110e2a1ccc02f826b16a2084c642405f9eaa09ac642405da2b21f3c01e800506b6006c03a808b0052008c0cb902f01da017403b8c6480bb100c01e802703e6086c5c286d708ae0c0a011c19700462d94413402380462fec0b488268053065c288836d205e100c00b8029183234cc64a8163104d00a67668373005203b43c38e751ce203c448387ab0b9a141439787330ef61e8c8f783e912c2197c878862f0d0e1e12014c02904d6) (ReplayFast.packedGroup 6 0x8470680151756083c4838dd103e62ec40fa86590dca017a016c02d005f382400a8bab0f9e4572016c0211c0a38347838df1081622f2010c0211ba2381400a8d0d040600bc654802d1e0e19342858df10e8a36fc3a7872f0e8e03d4163803d1ad500b601684371be100be00a8bab008e00860108e05051a32a420684091be2381c28982371da225a2010c015004207d401e8bb0804300846548437051a01a4326828d1ba225542ed8062804300545d580471c0a00846f8802f1f663822017c0211be2343428984fb126a3b4401b402186c6006e00a915f012e2e9a00ac2f70036092400d8df1004200546548403082e38343288463004200546548ae1003637c4206805b1c09006e01891a700623efc01082f7002a32a468691151c1a241c39987a30e5e1dec5708e0909f6381400d80b5084a381a010c0212246008488a8e0d1a1a141400a8ca91ba200c470491a90c621ccc3d189611f7e3812010c015195237c4010802c802b00bc024801500d638340a38df100ea102c8338e0480eb343403681470f9637c2035c28d0f1e01a60168df0809300bc0348b13080610b46f8806d03e6031a016cd0d06c600b4035806d0c2e012470090a70a623cfc03a8c3d04aa361c03d897e80eb131c283406b86c637da016c211005a32a2032c24904222244101406383c2182201bcc3d021600dc0b18e07046e378a030c021174d017e702802100be37c4206824880bf01845d5404782723742010c02100da37c4702840d006707cc124402185ee34346f88ae11ba222446fe874f00661cbc29387391ad600840ec81b91b7d00ce6f88d0d00fa04bc706402d806600b40234033821600ca023cd0d1be208d42068e05226a3802021cf3b1c1900b676485310c2d00861638df10e9e1cbc39c874703b203d46fe88911c09007e0cb8b5f104d005e284809c8007001c00f8003002a01b40328017164a008413f80471085008600b8b25000e007c6e84017804200b4003804500a6005c1a7810d1bd5005e0168007003e000c022801500da019402980171b9229f46f1914504fe187c05e83f11e32476406f851d0149005e00f8003008a0d1433686ed00da00540328617002e06ec13f8043017a17c427783b1097202945b183af07e9010e27385fd0a2a42bc19e402d8676209c010c007000601140298001021a078c705401f803e0bfc44c8003008a005403680650042005c13f80bd213600b41ca80431382011e011836a8043007c0018045000e01b4032804704fe25fc04380dd0042378a023c1bf00da3224232401f800e22640018045002a014c00f8047000206fc0758e1d1c160e543fb800f1bf1011e00a806d00ca005c13f80bd213600b41ca80431af62d8c4e081a910d20daa021c0a5039e311404283c9000a0fba016cb2b188a2ada00fc5bf00da000c022806500a6007c0f18016803f001c0298001003e021c4c98e0a803f001c02c805307ba23a4092892c802f25fc86f855a800701b4032801f0086000c2df8047005a421c00b4047838611640234043805a007c00181c300da019417f80430932193a021c0450006226401682ff038601b40328bd91f1e010c6bd4047814a2a4c327402d803e18cc1a78aef008a11541f8806d00c600540e7800f185a281a00fc00300da018c032801f01ba00b422d85b505fd00b645e80010006007c4f080dd005a003c04c81c300da011c3e984c8808f0004001801f13c20374016800f0132070c0368065093e0eec2c683fb0c4d007e4be81c3035e02dc02384a9003e175a023c00100062264036806300ca421c00b82ff17b2420c87682ad1345005e6d6806d00c6005454684388007000c00b8dad008e00540e1805f0c7225ec00f84eb210e2bac21c405f92fa005e03680470006005c0e1806300ca020c06e85f900be16d4080800f00d61fbc68c89a909ae0d9c37a88af0bdd01ae023800f00da037400a80630386000c041805f089e0c1483b91e923fa02a440e8438808f005c1a78aef008a014c08680071bd5000e0018045002e011c1a78270808f000c02282710386000c4be8639003e421c05b806d002a41dc6d6801700c601941a380470c5a134c24f800700d60c5c1b78e0080d7421c6d68007038601b47c7801500ca014c247821500b7110c70040478386135c35a86bb1dba29d200fc4a90299000e00b806d0386018c06e801f000612a42fc84d700d603fc3d8400381ba005c0e1801500da0194577834f014a0204453800f0006281a00fc0dd002e01b400a804500c600b402386f500b60d3c00f405b81ba113c2314047a10e0374016801700da00540e1804500c6019487a8d190e7a007c24f85f9089e03fc1938ac90cf2281a00fc05315de1c6c076401780da00540e1804500c6019400086f10c92011c1a2888300b60cfc00f832b148e129c84385e500ea3bc406e864f114e0c7428a90870cda0004036801500ca185c00b8ab909de22f428b8725000e2d6a03ac0450de20004023806d00ca018c1a2888300b60cfc00f8a47094e19244138007021e097202dc0010de21924022823b0c66209c0878a5c808f011c11d804507e1011e449804580da018c032805300f60d6c2c48001008a1bc4324849d133243d431986a108f622f40038b66808b01ec03a8759008a011c036835b00ea0bfc54a807b11322ccc02985890002)) (q (ReplayFast.packedGroup 6 0x1b400c859b1c8a00c410b8001002e014c02590a700da07cc1ad800700e602aa00bc0170032009200bc59b006e000428485bd006a005c2b386c100563be401c4037800200dc5528039806604b201bc031000e00fc6fb40318002160400280310b3600dc0968055132a188201bc0310b361604000804b00da00641258621009a26541bd846280630014377805300023b4c0968b73009601b459c804d214e1904125836f0a5a25ac3478689088600dc26482ee805f1434028402d8c2a3dd40384023804621e2012c0010459008e1ee88c2803f149c096400da072078a000c02f00460004012800d0032007c4a78511000e00e40168820803f010401180010e0e003400f85111fa6009400c900123ca0d6c03f80308083003c00fc007004a003400c804114a2007c1ca8010808300640298b391bed00be021800d004a00bc0204043804a21fc55e800c807f14444a79002807315ac9038bd3239500c63ea8758805f001c0164023801a008c012824b205e1bbc0174023804a003400c8023069e2bbc003801110963772017c01901b60ae2011ca2b0a22253c05f400d801a00fc012804500ae010c0098a2b00f600bc30a87290d463eac23d91568027000c072400d8026143c2c480230072003422d8046801b004c28785890046144481580a302363d9c0068031117900e600985110b1240ac01180070d4e143c37884d70022068c8fa87f9117a116c22a80590dae3b8c0d4833e8047004c287805c8027017c03085890de245640118013069a2d5402d80250086161c2b483cb00722d044ba80b3205611ec2b682ff08aa0b6416b84070006223a030c05f00bb0174012405f8b1240ac05188ff0eb2008e2c4858716aa1bc4353856910d6135c0d380071e22008a02ec00300ad016602384551682126c0128229226610e2023ca310cda159c2538b810c4a40ac01280a305fe011c0ed8aae808f090c1af4025808e016402e83db000e005402f802500dd017e003805900ba0f6c817806e80bb00a4023805d008e001c37b8820808f005402c89e5005209fc02c89e50b36011a02ed0d5205d016e29f838a80b3099c515800700da014c325404f954e014c23940498ca2015a023ce45060500b637b802c8087006402e403f93ca005201ec4e709de15a48204037832e034a00bc525002d0036006882680632ff462384171875008e3fc8010803f001c5b7401b8036014c0e9401b87be1fc2006c0950fe1002e3d280e48013001c0048fb3073e002c00d4009804600240069087003e115c018805922b2463c002803306c646dc45f88c510521e5c3ba839d06ea22ec8e488f480470024461401f804609fa006c033001e00143e79159001200dc21285df22fe007c1988007118600343f883df203d0036461918f000e014c006901e803f065c00f882713c62de435c826f0f2900de8ac8009139a1bb446488c3027a22f2006c03704fd002622d845906d600341b484e907fa3ecc4a89087001e0014019803f007a002201fcd491aba0e4c5bb403d84de31a463c8393169500de8e489e48067001c008851100160da2017c053014d00b613f801080572bd41924021800e2e8a00ec9e501ae279a00ac00700230054008801d006e3c1c5d3401d803a004400d803708322a8c2768f3f2236013c369401180420054008801d007e00ba010cca91a1a00440f98df1007a1d3c39a87710086004400c802b0037004400a80211c1a006c11680190c9a142c8bb401b8042383400d80211c1a194400e8513084500860108033005a00fe46e801c80670014010c0211952381c20a80330021008601080378022007400a802f845238ac01640218022005400c80211c1a1934285828d22ed00867838df1003a107c7038015082200dc32c846308862e9a008c01d005e237400e8021080600bc0088015174d0046292844322360dfc00883fd09d217848fb887b060100be010802f195200b401f8e0d082e00146f8403f802a007436f800d0f1e37da016c01517b500860108ca9005a00ba01ec01522bd00b60108ca91e0e00b401bc01d002a01945d3402d802a00846548f07003a19645d391f71545008600e8015175604e46e880210cb200b4292844306fe11942ac80170bf500b600a8bab027237440108659003a2e9c20d91210dca03940fa8078804300545d58e09186600b46df801d0886382400a8bab02723744686802109f61e8c8af841b08c618ac328910f1c1900b600e8443002a3f1c20d915e80431ccc00e8015175634340108e0d083a176400d85130e92382432689570ab21814006807d09b63902010cd0d0e66005400e8907176207d410186590dca38ac5d3401d802a008400e8e0d0856100c0168bb1049100b6010801d1c1a10bc2158ca9012e018200ec021002a2eac0168d0d041e374400e842d1952241c0f98bb103ea1964372401d805a38142e68021002a0074654805f22bd007600a915f0852381c00a8bab1a1a083c6e88df1003a1d3c52181f504e6382a016c7350ee2008420180151756343400e8505005a0d946f8402d8a0a00545d5801d0e661e8c39a87170e5e1dec70285cd0042100c2168425195200fc70340219c0a00545d580211c1a1734686801d0a0a00b465480f1081e00dc39787350e661dec38b87a307d604446b9846902be124433d84b71c0d00de0168ca91a1a) (q (ReplayFast.packedGroup 4 0x5c0368005005201cc00b80210002009a001c7f10003000c0df80008007003c029800d124a001c00180090016015c2f482eb0026249c29c83368027002400180490015003e00d801480170024181800b00060024003800f15de19641bc400b80120bec009800f068a0d3c33686ed218a002c385838f0cb20722005c00d0049000600480010006002a007c02d001b000c0e180090002002a004c00900060394007800c8013002400f80230029002600e8009000600641168225005e007600e8015000e000c32d4019800600c4029801f002a032c00c850d01ee3b642aa89650fcd006600c801f002a09fc01880030056143459a40318b26007c016c04f002900ae029803b1c7224ea012cb190029007e009801f0386000c007800d0059007e00f81c30006172c4b2802a803f007c012802b800640e40298853002900960018224803f000c0fc401d800e372a00cc1fd001b014c0038003002a2e9c006852c800b00142e1401780ce00160008033002e1bdc0028509003216ec01a806d003e25d2002c033000a10e200bc0170e0e014c00a8005003a28b48de827f007a0bf42cd83cd018a264485d80330002047c0f8839907d9005e00a800504fe166c029801d132200f42c086ef0cd60222002c0530002005c7698005025a2dcc90a4017802e) (ReplayFast.packedGroup 0 0xc00082a500220f840014001918a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32008 : (runProg 6 (evenMask 217) (s32008,get4 s32008 0) p32008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h76 h82 h86 h88 h90 h96 h100 h102 h104 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u12 := (R (R (R (R (R Z4970 u26 26) u38 38) u76 76) u90 90) u102 102)
  have u22 := (R (R (R (R (R Z5331 u26 26) u38 38) u86 86) u90 90) u102 102)
  have u32 := (R (R (R (R (R Z5533 u26 26) u38 38) u90 90) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5542 u26 26) u38 38) u90 90) u100 100) u102 102)
  have u16 := (R u32 (R u15 (R u12 Z764 12) 15) 32)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s32008 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4870 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z977,(R (R Z6178 u82 82) u88 88),Z977,Z977⟩,⟨(R Z2135 u97 97),Z6890,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3005,(R Z7536 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z225 65),Z5297,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1171,(R Z6386 u88 88),Z1171,Z1171⟩,⟨Z2344,Z7033,Z2344,Z2344⟩,⟨Z3195,(R Z7751 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5789 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6600,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2548 49),(R (R Z7202 u82 82) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3324⟩,⟨⟨Z711,Z6006,Z711,Z711⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6765 u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2790,(R Z7400 u88 88),Z2790,Z2790⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5089,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1006,(R Z6224 u82 82),Z1006,Z1006⟩,⟨Z2168,Z6921,Z2168,Z2168⟩,⟨(R u127 Z3056 127),(R Z7566 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5477 u38 38) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u32 Z1199 32),Z6446,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2380,(R Z7083 u88 88),Z2380,Z2380⟩,⟨Z3220,Z7813,Z3220,Z3220⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5808 u38 38) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1491,Z6666,Z1491,Z1491⟩,⟨(R u113 Z2621 113),(R Z7229 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3439⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),Z6058,(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z6793 u88 88),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u127 Z2847 127),Z7442,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5163 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6286,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2214 u44 44),(R Z6955 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3105 108),Z7651,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6504,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7131,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),Z7842,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z5860,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u22 Z1520 22),Z6716,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2669,(R Z7254 u82 82),Z2669,Z2669⟩,Z3531⟩,⟨⟨(R u79 Z788 79),Z6106,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2015,Z6826,Z2015,Z2015⟩,⟨(R Z2907 u88 88),(R Z7495 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3854⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z5230 u26 26) u90 90),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u22 Z1088 22),Z6336,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6989,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u63 Z3128 63),Z7703,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z5583 u26 26) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1388,Z6556,Z1388,Z1388⟩,⟨(R u49 Z2518 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z678,Z5968,Z678,Z678⟩,⟨(R u32 (R (R Z1631 u16 16) u31 31) 32),Z6746,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R u32 (R (R Z1631 u16 16) u31 31) 32)⟩,⟨(R u49 Z2707 49),(R Z7287 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3615⟩,⟨⟨Z951,(R Z6142 u104 104),Z951,Z951⟩,⟨(R u36 Z2049 36),(R Z6863 u104 104),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2955 113),(R Z7514 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4775 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4874 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z981,(R Z6194 u82 82),Z981,Z981⟩,⟨Z2143,Z6899,Z2143,Z2143⟩,⟨(R Z3014 u90 90),(R (R Z7549 u88 88) u104 104),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1179 u88 88),(R Z6394 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2349,(R Z7038 u82 82),Z2349,Z2349⟩,⟨Z3208,Z7758,Z3208,Z3208⟩⟩,⟨⟨Z455,(R (R Z5793 u38 38) u102 102),Z455,Z455⟩,⟨Z1454,Z6622,Z1454,Z1454⟩,⟨(R u113 Z2568 113),(R (R Z7206 u82 82) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3378⟩,⟨⟨Z715,Z6020,Z715,Z715⟩,⟨(R u36 Z1819 36),Z6775,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7405 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5111 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z6232 u82 82),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u108 Z2175 108),Z6935,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3063 127),(R Z7614 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z300,(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),Z300,Z300⟩,⟨Z1248,Z6458,Z1248,Z1248⟩,⟨Z2387,(R (R Z7088 u88 88) u104 104),Z2387,Z2387⟩,⟨Z3224,(R Z7822 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5813 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1495,Z6692,Z1495,Z1495⟩,⟨(R u113 Z2632 113),(R Z7237 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3463⟩,⟨⟨(R u79 Z745 79),Z6070,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6797 u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2855,Z7451,Z2855,Z2855⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5175,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1075 u81 81),Z6298,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2223 108),Z6971,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3109 108),(R Z7667 u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z349,(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),Z349,Z349⟩,⟨Z1356,Z6520,Z1356,Z1356⟩,⟨Z2454,(R Z7152 u104 104),Z2454,Z2454⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z633 15),Z5872,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6724 u104 104),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2684,(R Z7259 u82 82),Z2684,Z2684⟩,Z3555⟩,⟨⟨Z917,(R Z6114 u88 88),Z917,Z917⟩,⟨(R Z2025 u104 104),Z6835,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7501 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5243,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1092 22),Z6346,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2295,Z7003,Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z7715 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5622 u38 38) u102 102),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1393,Z6564,Z1393,Z1393⟩,⟨(R u113 Z2527 113),(R Z7184 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z691,(R Z5976 u88 88),Z691,Z691⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R Z6750 u82 82) u88 88),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2732 113),(R Z7308 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3619⟩,⟨⟨(R Z964 u81 81),Z6154,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2107 u33 33),(R Z6868 u104 104),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2965,(R Z7519 u88 88),Z2965,Z2965⟩,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4891,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R Z6202 u82 82),Z985,Z985⟩,⟨Z2153,(R Z6906 u82 82),Z2153,Z2153⟩,⟨Z3018,(R Z7554 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z244,(R (R Z5430 u26 26) u90 90),Z244,Z244⟩,⟨(R u32 Z1187 32),Z6412,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2358,(R Z7043 u82 82),Z2358,Z2358⟩,⟨Z3212,Z7767,Z3212,Z3212⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z5797 u38 38) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1471 u31 31),(R Z6640 u104 104),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2573 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3397⟩,⟨⟨Z719,Z6030,Z719,Z719⟩,⟨(R u36 Z1825 36),Z6782,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2814 63),(R Z7410 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5129 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1025 22),Z6246,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2179,Z6943,Z2179,Z2179⟩,⟨Z3086,(R Z7636 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z5520 u26 26) u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6478,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R Z2396 u102 102),(R Z7093 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3228,(R Z7830 u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z555 79),Z5827,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,Z6702,Z1500,Z1500⟩,⟨(R u113 Z2636 113),(R (R Z7241 u82 82) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3489⟩,⟨⟨(R u79 Z749 79),Z6088,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1913,(R Z6803 u88 88),Z1913,Z1913⟩,⟨Z2875,(R Z7470 u104 104),Z2875,Z2875⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5213 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1080 22),Z6312,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2235,Z6978,Z2235,Z2235⟩,⟨(R u108 Z3113 108),(R Z7672 u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z369,(R (R Z5563 u26 26) u90 90),Z369,Z369⟩,⟨Z1370,Z6534,Z1370,Z1370⟩,⟨(R (R Z2479 u16 16) u44 44),Z7159,(R (R Z2479 u16 16) u44 44),(R (R Z2479 u16 16) u44 44)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z647 79),Z5943,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6730,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2694 u100 100),(R Z7270 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3572⟩,⟨⟨Z934,Z6122,Z934,Z934⟩,⟨(R u36 Z2035 36),Z6839,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2930 49),(R (R Z7505 u88 88) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5280 u38 38) u102 102),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1096 22),(R Z6358 u88 88),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2326,(R Z7018 u104 104),Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z7727,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),Z5647,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u12 Z1404 12),(R Z6576 u104 104),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7190 u82 82),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,(R u127 Z3293 127)⟩,⟨⟨Z703,Z5984,Z703,Z703⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6755 u82 82),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2743 113),Z7340,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3639⟩,⟨⟨(R Z969 u81 81),Z6162,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2113,Z6879,Z2113,Z2113⟩,⟨(R Z2989 u26 26),(R (R Z7524 u88 88) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5064 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R Z6212 u82 82),Z989,Z989⟩,⟨(R u108 Z2163 108),(R Z6913 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3045 127),(R Z7562 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z275,Z5441,Z275,Z275⟩,⟨(R u32 (R u22 Z1193 22) 32),Z6436,(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨Z2367,(R Z7051 u82 82),Z2367,Z2367⟩,⟨Z3216,(R Z7780 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5802 u38 38) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1481,Z6658,Z1481,Z1481⟩,⟨(R u49 Z2597 49),(R Z7215 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3420⟩,⟨⟨Z723,Z6042,Z723,Z723⟩,⟨(R u36 Z1834 36),Z6789,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2837 127),Z7434,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3761⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5159 u38 38) u102 102),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1038,Z6264,Z1038,Z1038⟩,⟨Z2187,(R Z6948 u88 88),Z2187,Z2187⟩,⟨(R Z3097 u44 44),Z7643,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5531 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1280,Z6490,Z1280,Z1280⟩,⟨Z2401,Z7112,Z2401,Z2401⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7838,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u12 Z579 12),Z5837,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1510,Z6710,Z1510,Z1510⟩,⟨(R u36 Z2664 36),(R Z7248 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3498⟩,⟨⟨(R u79 Z754 79),Z6098,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6817,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2884,Z7486,Z2884,Z2884⟩,Z3842⟩⟩,⟨⟨⟨Z141,(R (R Z5223 u26 26) u90 90),Z141,Z141⟩,⟨(R u22 Z1084 22),(R Z6322 u104 104),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u108 Z2274 108),Z6983,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3117 108),Z7694,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z5569 u26 26) u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1377,(R Z6544 u104 104),Z1377,Z1377⟩,⟨(R u49 Z2509 49),Z7168,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z658 79),Z5960,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1621 32),Z6735,(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R Z2698 u100 100),(R (R Z7276 u82 82) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3591⟩,⟨⟨(R Z941 u17 17),Z6134,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2039,Z6853,Z2039,Z2039⟩,⟨(R u113 Z2946 113),(R Z7510 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4759 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5284 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1130,(R Z6368 u88 88),Z1130,Z1130⟩,⟨Z2338,Z7024,Z2338,Z2338⟩,⟨Z3175,Z7732,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5675 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1429,Z6590,Z1429,Z1429⟩,⟨(R u49 Z2544 49),(R Z7194 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R Z3316 u96 96)⟩,⟨⟨Z707,Z5994,Z707,Z707⟩,⟨(R u36 Z1774 36),(R Z6760 u82 82),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2753,Z7393,Z2753,Z2753⟩,Z3661⟩,⟨⟨Z973,(R Z6170 u82 82),Z973,Z973⟩,⟨(R Z2130 u97 97),Z6883,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2994,(R Z7529 u88 88),Z2994,Z2994⟩,(R (R Z4823 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4871 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z978,(R Z6182 u82 82),Z978,Z978⟩,⟨Z2136,(R Z6894 u104 104),Z2136,Z2136⟩,⟨Z3008,(R Z7537 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z226 65),Z5307,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1174,(R Z6388 u88 88),Z1174,Z1174⟩,⟨Z2345,Z7034,Z2345,Z2345⟩,⟨Z3196,(R Z7752 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5790 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6604 u104 104),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2549 49),(R (R Z7203 u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3325⟩,⟨⟨Z712,Z6008,Z712,Z712⟩,⟨(R (R Z1814 u97 97) u100 100),Z6767,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R Z2800 u102 102),(R Z7401 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5093 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1016,(R Z6226 u82 82),Z1016,Z1016⟩,⟨Z2170,Z6930,Z2170,Z2170⟩,⟨(R u127 Z3057 127),(R Z7571 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5480 u38 38) u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u32 Z1200 32),Z6448,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2381,(R Z7084 u88 88),Z2381,Z2381⟩,⟨Z3221,(R Z7819 u104 104),Z3221,Z3221⟩⟩,⟨⟨Z512,(R (R Z5810 u38 38) u102 102),Z512,Z512⟩,⟨Z1492,Z6668,Z1492,Z1492⟩,⟨(R u113 Z2622 113),(R (R Z7231 u82 82) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3454⟩,⟨⟨(R u79 Z742 79),Z6062,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R Z6794 u88 88),Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z7444,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5164 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6290,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u108 Z2217 108),(R Z6956 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3106,(R Z7653 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1287 u81 81),Z6510,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7133,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),Z7849,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5861,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,(R Z6717 u88 88),Z1536,Z1536⟩,⟨Z2678,(R Z7255 u82 82),Z2678,Z2678⟩,Z3536⟩,⟨⟨(R u79 Z793 79),Z6108,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2016,Z6829,Z2016,Z2016⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7497 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3858⟩⟩,⟨⟨⟨Z173,(R (R Z5231 u26 26) u90 90),Z173,Z173⟩,⟨(R u22 Z1089 22),Z6338,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6990,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u63 Z3137 63),Z7710,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z401 u104 104),Z5591,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1389,Z6558,Z1389,Z1389⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7176 u82 82),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u63 Z3270 63)⟩,⟨⟨Z688,Z5970,Z688,Z688⟩,⟨Z1712,Z6747,Z1712,Z1712⟩,⟨(R u49 Z2719 49),(R Z7288 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3616⟩,⟨⟨Z952,(R Z6144 u104 104),Z952,Z952⟩,⟨Z2050,(R Z6865 u104 104),Z2050,Z2050⟩,⟨(R u113 Z2956 113),(R (R Z7515 u88 88) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4875 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z982,(R Z6196 u82 82),Z982,Z982⟩,⟨Z2144,(R Z6902 u82 82),Z2144,Z2144⟩,⟨(R Z3015 u90 90),(R (R Z7550 u88 88) u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5424 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),(R Z6398 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2351,(R (R Z7039 u82 82) u88 88),Z2351,Z2351⟩,⟨Z3209,Z7763,Z3209,Z3209⟩⟩,⟨⟨Z459,(R (R Z5794 u38 38) u102 102),Z459,Z459⟩,⟨Z1456,Z6626,Z1456,Z1456⟩,⟨(R u113 Z2569 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3380⟩,⟨⟨Z716,Z6022,Z716,Z716⟩,⟨(R u36 Z1821 36),Z6776,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7407 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5112 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1021 u88 88),(R Z6238 u88 88),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u108 Z2176 108),Z6936,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3071,(R Z7617 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5514 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1254,Z6460,Z1254,Z1254⟩,⟨Z2390,(R Z7089 u88 88),Z2390,Z2390⟩,⟨Z3225,(R Z7827 u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5814 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,Z6696,Z1496,Z1496⟩,⟨(R u113 Z2633 113),(R Z7238 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3465⟩,⟨⟨(R u79 Z746 79),Z6078,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z6799 u88 88) u104 104),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2859,Z7458,Z2859,Z2859⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5178,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1077 22),Z6306,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u108 Z2224 108),Z6972,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3110,(R Z7669 u104 104),Z3110,Z3110⟩⟩,⟨⟨Z353,(R (R Z5560 u26 26) u90 90),Z353,Z353⟩,⟨(R Z1364 u31 31),Z6522,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2475 u44 44),(R Z7154 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z634 15),(R Z5899 u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6725,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2686,(R Z7261 u82 82),Z2686,Z2686⟩,Z3559⟩,⟨⟨Z922,(R Z6116 u88 88),Z922,Z922⟩,⟨(R Z2027 u104 104),Z6836,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2912,(R Z7502 u88 88),Z2912,Z2912⟩,Z3864⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5245,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u22 Z1093 22),Z6348,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2300,Z7005,Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R Z7716 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5629,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1394,Z6566,Z1394,Z1394⟩,⟨(R u113 Z2530 113),(R Z7185 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R Z694 u16 16),Z5978,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z6752 u82 82),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2733 113),(R (R Z7313 u88 88) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3620⟩,⟨⟨(R Z965 u81 81),Z6156,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2108 u33 33),Z6870,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2977,(R Z7520 u88 88),Z2977,Z2977⟩,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4899,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,(R (R Z6206 u82 82) u104 104),Z986,Z986⟩,⟨Z2154,(R Z6907 u82 82),Z2154,Z2154⟩,⟨(R u63 Z3024 63),(R Z7555 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z247,Z5436,Z247,Z247⟩,⟨(R u32 Z1190 32),Z6416,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2360,(R Z7047 u82 82),Z2360,Z2360⟩,⟨Z3213,Z7768,Z3213,Z3213⟩⟩,⟨⟨Z492,(R (R Z5798 u38 38) u102 102),Z492,Z492⟩,⟨Z1478,(R Z6642 u104 104),Z1478,Z1478⟩,⟨(R u113 Z2575 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3412⟩,⟨⟨Z720,Z6032,Z720,Z720⟩,⟨(R u36 Z1828 36),Z6783,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2815 63),Z7423,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5135,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1031 22),Z6248,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2180,Z6944,Z2180,Z2180⟩,⟨(R Z3094 u44 44),Z7639,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1273,Z6482,Z1273,Z1273⟩,⟨Z2397,(R Z7094 u88 88),Z2397,Z2397⟩,⟨Z3229,(R Z7831 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z556 79),Z5828,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 (R u22 Z1502 22) 32),Z6704,(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨Z2645,(R Z7244 u82 82),Z2645,Z2645⟩,Z3493⟩,⟨⟨(R u79 Z750 79),Z6090,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6804 u88 88),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2878,(R Z7471 u104 104),Z2878,Z2878⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5214,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1081 22),Z6314,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2241,Z6979,Z2241,Z2241⟩,⟨(R u108 Z3114 108),Z7677,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z372,(R (R Z5566 u26 26) u90 90),Z372,Z372⟩,⟨Z1371,Z6536,Z1371,Z1371⟩,⟨(R u108 Z2492 108),Z7161,(R u108 Z2492 108),(R u108 Z2492 108)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z648 79),Z5954,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6731 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2695,(R (R Z7272 u82 82) u104 104),Z2695,Z2695⟩,Z3575⟩,⟨⟨Z935,Z6126,Z935,Z935⟩,⟨(R u36 Z2036 36),(R Z6841 u104 104),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2932 49),(R Z7506 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩⟩,⟨⟨⟨Z194,(R (R Z5281 u38 38) u102 102),Z194,Z194⟩,⟨(R u22 Z1097 22),(R Z6362 u88 88),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2327,(R Z7019 u104 104),Z2327,Z2327⟩,⟨(R u127 Z3164 127),Z7728,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z424 1),Z5650,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 (R u12 Z1411 12) 32),Z6578,(R u32 (R u12 Z1411 12) 32),(R u32 (R u12 Z1411 12) 32)⟩,⟨Z2541,(R Z7191 u82 82),Z2541,Z2541⟩,(R u127 Z3295 127)⟩,⟨⟨Z704,Z5988,Z704,Z704⟩,⟨Z1765,(R Z6756 u82 82),Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z7350,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3641⟩,⟨⟨Z970,Z6164,Z970,Z970⟩,⟨Z2115,Z6880,Z2115,Z2115⟩,⟨(R Z2990 u26 26),(R Z7525 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R (R Z4818 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5066,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,(R Z6218 u82 82),Z990,Z990⟩,⟨(R u108 Z2164 108),(R Z6914 u82 82),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3049 127),(R Z7563 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z284,Z5447,Z284,Z284⟩,⟨(R u32 (R u22 Z1196 22) 32),Z6438,(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨(R Z2370 u38 38),(R Z7068 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3217,Z7785,Z3217,Z3217⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5803 u38 38) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1482,Z6660,Z1482,Z1482⟩,⟨(R u49 Z2598 49),(R Z7216 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3432⟩,⟨⟨(R u15 Z731 15),(R Z6046 u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1837 36),Z6790,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2840 127),Z7435,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3762⟩⟩,⟨⟨⟨Z88,(R (R Z5160 u38 38) u102 102),Z88,Z88⟩,⟨Z1063,Z6270,Z1063,Z1063⟩,⟨Z2189,(R Z6949 u88 88),Z2189,Z2189⟩,⟨Z3099,(R Z7645 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6494,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7114,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),Z7839,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z5847,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u32 (R u22 Z1514 22) 32),Z6712,(R u32 (R u22 Z1514 22) 32),(R u32 (R u22 Z1514 22) 32)⟩,⟨Z2665,(R (R Z7250 u82 82) u104 104),Z2665,Z2665⟩,Z3500⟩,⟨⟨(R u79 Z755 79),Z6100,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1923 u97 97),Z6818,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2886,(R Z7489 u88 88),Z2886,Z2886⟩,Z3847⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,⟨(R u22 Z1085 22),Z6326,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u108 Z2280 108),Z6984,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3119,Z7695,Z3119,Z3119⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z5573 u26 26) u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1381,Z6546,Z1381,Z1381⟩,⟨(R u49 Z2511 49),Z7169,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3264⟩,⟨⟨(R u79 Z659 79),(R Z5962 u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),Z6737,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩,⟨(R Z2699 u100 100),(R Z7279 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3596⟩,⟨⟨Z948,Z6136,Z948,Z948⟩,⟨Z2040,Z6854,Z2040,Z2040⟩,⟨(R u113 Z2947 113),(R Z7511 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4769⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5288,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1153 u31 31),(R (R Z6374 u88 88) u104 104),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2339,Z7025,Z2339,Z2339⟩,⟨Z3177,(R Z7734 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5676 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6592,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2545 49),(R (R Z7195 u82 82) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3317⟩,⟨⟨Z708,Z5996,Z708,Z708⟩,⟨Z1808,(R Z6761 u82 82),Z1808,Z1808⟩,⟨(R u22 Z2768 22),Z7395,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3697⟩,⟨⟨Z974,(R Z6172 u82 82),Z974,Z974⟩,⟨(R Z2131 u97 97),(R Z6884 u82 82),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2997,(R Z7530 u88 88),Z2997,Z2997⟩,Z4835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4872 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z979,(R Z6186 u82 82),Z979,Z979⟩,⟨Z2141,Z6897,Z2141,Z2141⟩,⟨Z3012,(R (R Z7546 u88 88) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5418 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),(R Z6390 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2347,Z7035,Z2347,Z2347⟩,⟨Z3197,Z7755,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5791 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,Z6608,Z1447,Z1447⟩,⟨(R u49 Z2550 49),(R (R Z7204 u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3327⟩,⟨⟨Z713,Z6014,Z713,Z713⟩,⟨(R (R Z1815 u97 97) u100 100),Z6768,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z2801 u86 86),(R Z7402 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5103 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z6228 u82 82),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u108 Z2173 108),(R Z6932 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3061 127),Z7591,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z5489,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u32 Z1202 32),Z6454,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2384,(R Z7085 u88 88),Z2384,Z2384⟩,⟨Z3222,(R Z7820 u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5811 u38 38) u102 102),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1493,Z6670,Z1493,Z1493⟩,⟨(R u113 Z2623 113),(R Z7235 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3456⟩,⟨⟨(R u79 Z743 79),Z6064,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1891,(R Z6795 u88 88),Z1891,Z1891⟩,⟨(R u127 Z2850 127),(R Z7446 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5167,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6292,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u108 Z2218 108),(R Z6957 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3107 108),Z7657,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,Z6512,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7134,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z7851,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5869,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z6719,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨Z2680,(R Z7256 u82 82),Z2680,Z2680⟩,Z3538⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6110,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2019,Z6830,Z2019,Z2019⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7498 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3860⟩⟩,⟨⟨⟨Z179,(R (R Z5232 u26 26) u90 90),Z179,Z179⟩,⟨(R u22 Z1090 22),Z6342,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6991,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u63 Z3140 63),(R Z7712 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5595,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1390,Z6560,Z1390,Z1390⟩,⟨(R u113 Z2525 113),(R Z7177 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z689,Z5972,Z689,Z689⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6748 u82 82),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2727 113),(R Z7290 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3617⟩,⟨⟨Z960,Z6146,Z960,Z960⟩,⟨Z2083,(R Z6866 u104 104),Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z7516 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,(R Z6198 u82 82),Z983,Z983⟩,⟨Z2145,(R (R Z6903 u82 82) u88 88),Z2145,Z2145⟩,⟨(R Z3016 u90 90),(R (R Z7551 u88 88) u104 104),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5427 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1181,Z6406,Z1181,Z1181⟩,⟨Z2352,(R Z7041 u82 82),Z2352,Z2352⟩,⟨Z3210,Z7765,Z3210,Z3210⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z5795 u38 38) u102 102),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1465,Z6628,Z1465,Z1465⟩,⟨(R u113 Z2570 113),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3392⟩,⟨⟨Z717,Z6026,Z717,Z717⟩,⟨(R u36 Z1822 36),Z6777,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7408 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5114 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z6242,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u108 Z2177 108),Z6937,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3073,Z7633,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5518 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z6468 u104 104),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2393,(R Z7091 u88 88),Z2393,Z2393⟩,⟨Z3226,(R Z7828 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5815 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1497,Z6698,Z1497,Z1497⟩,⟨(R u113 Z2634 113),(R Z7239 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3467⟩,⟨⟨(R u79 Z747 79),Z6080,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1897 u33 33),(R Z6800 u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2871,Z7459,Z2871,Z2871⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5187,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1078 22),Z6308,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u108 Z2225 108),Z6973,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3111 108),(R Z7670 u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z365,(R (R Z5561 u26 26) u90 90),Z365,Z365⟩,⟨(R Z1366 u31 31),Z6526,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2477 u16 16) u44 44),(R Z7155 u104 104),(R (R Z2477 u16 16) u44 44),(R (R Z2477 u16 16) u44 44)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z645 79),Z5907,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6727,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2688,(R Z7262 u82 82),Z2688,Z2688⟩,Z3560⟩,⟨⟨Z925,Z6118,Z925,Z925⟩,⟨(R Z2028 u104 104),Z6837,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),(R Z7503 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5246,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1094 22),(R Z6350 u88 88),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2318,Z7007,Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R Z7717 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,Z5634,Z406,Z406⟩,⟨(R u32 (R u12 Z1400 12) 32),Z6568,(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩,⟨(R u113 Z2531 113),(R Z7186 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z695 u16 16),Z5980,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z6753 u82 82),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2738 113),(R Z7317 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3632⟩,⟨⟨(R Z966 u81 81),Z6158,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2110,Z6872,Z2110,Z2110⟩,⟨Z2986,(R Z7521 u88 88),Z2986,Z2986⟩,Z4810⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4901,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z987,(R (R Z6208 u82 82) u104 104),Z987,Z987⟩,⟨Z2155,(R Z6908 u82 82),Z2155,Z2155⟩,⟨(R u63 Z3025 63),(R Z7556 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u22 Z261 22),Z5439,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u32 Z1191 32),(R Z6422 u104 104),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2361,(R Z7049 u82 82),Z2361,Z2361⟩,⟨Z3214,(R Z7778 u104 104),Z3214,Z3214⟩⟩,⟨⟨Z503,(R (R Z5799 u38 38) u102 102),Z503,Z503⟩,⟨Z1479,(R Z6644 u104 104),Z1479,Z1479⟩,⟨(R Z2593 u82 82),(R (R Z7213 u82 82) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3417⟩,⟨⟨Z721,(R Z6034 u82 82),Z721,Z721⟩,⟨(R u36 Z1830 36),Z6784,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u63 Z2826 63),(R Z7427 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5157 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1032 22),Z6254,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2181,(R Z6946 u88 88),Z2181,Z2181⟩,⟨(R Z3095 u44 44),Z7640,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5525 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,Z6484,Z1274,Z1274⟩,⟨(R Z2398 u102 102),Z7107,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3233 63),(R Z7832 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z557 79),Z5835,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1503 32),Z6706,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2647,(R Z7245 u82 82),Z2647,Z2647⟩,Z3495⟩,⟨⟨(R u79 Z751 79),Z6092,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6805 u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2880,(R Z7472 u104 104),Z2880,Z2880⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5219,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1082 22),Z6318,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 Z2269 108),Z6980,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3115,Z7688,Z3115,Z3115⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z5567 u26 26) u90 90),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1375,Z6538,Z1375,Z1375⟩,⟨(R u108 Z2493 108),Z7162,(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z656 79),Z5956,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6733,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2696 u100 100),(R (R Z7274 u82 82) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3579⟩,⟨⟨(R Z939 u17 17),Z6130,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u36 Z2037 36),Z6845,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2940 113),(R Z7508 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5282 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1102 22),(R Z6364 u88 88),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2329,(R Z7020 u104 104),Z2329,Z2329⟩,⟨(R u127 Z3165 127),Z7729,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5672 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 (R u12 Z1413 12) 32),Z6580,(R u32 (R u12 Z1413 12) 32),(R u32 (R u12 Z1413 12) 32)⟩,⟨(R u49 Z2542 49),(R Z7192 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3296 127)⟩,⟨⟨Z705,Z5990,Z705,Z705⟩,⟨(R u36 Z1770 36),(R (R Z6757 u82 82) u104 104),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2745 113),(R Z7377 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3654⟩,⟨⟨Z971,Z6166,Z971,Z971⟩,⟨Z2119,Z6881,Z2119,Z2119⟩,⟨(R Z2991 u26 26),(R Z7527 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R (R Z4819 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5072,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,(R Z6220 u82 82),Z1004,Z1004⟩,⟨(R u108 Z2165 108),(R Z6915 u82 82),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3050 127),(R Z7564 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z5474 u38 38) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z6440,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨Z2377,Z7080,Z2377,Z2377⟩,⟨Z3218,Z7794,Z3218,Z3218⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5804 u38 38) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1483,Z6662,Z1483,Z1483⟩,⟨(R u49 Z2607 49),(R Z7227 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3434⟩,⟨⟨(R u15 Z732 15),Z6050,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u36 Z1840 36) u44 44),Z6791,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u127 Z2841 127),(R Z7437 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5161 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1064,Z6272,Z1064,Z1064⟩,⟨Z2203,(R (R Z6952 u88 88) u104 104),Z2203,Z2203⟩,⟨(R u108 Z3100 108),Z7646,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6498,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7117,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),Z7840,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z5851,(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R u32 (R u22 Z1515 22) 32),Z6713,(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R u36 Z2666 36),(R Z7251 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3503⟩,⟨⟨(R u79 Z757 79),(R Z6102 u82 82),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,Z6819,Z1977,Z1977⟩,⟨Z2896,(R Z7490 u88 88),Z2896,Z2896⟩,Z3848⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5227 u26 26) u90 90),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u22 Z1086 22),Z6328,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6985 u104 104),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3124,(R Z7698 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z380,(R (R Z5577 u26 26) u90 90),Z380,Z380⟩,⟨Z1382,Z6548,Z1382,Z1382⟩,⟨(R u49 Z2514 49),Z7170,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z660 79),(R Z5964 u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 (R (R Z1629 u16 16) u31 31) 32),(R Z6741 u104 104),(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u32 (R (R Z1629 u16 16) u31 31) 32)⟩,⟨Z2700,(R Z7280 u82 82),Z2700,Z2700⟩,Z3613⟩,⟨⟨Z949,Z6138,Z949,Z949⟩,⟨(R u36 Z2047 36),Z6861,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2952 113),(R Z7512 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4770 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5289,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,(R (R Z6376 u88 88) u104 104),Z1167,Z1167⟩,⟨Z2342,Z7031,Z2342,Z2342⟩,⟨Z3189,Z7738,Z3189,Z3189⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5679 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6594,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),(R Z7199 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3320⟩,⟨⟨Z709,Z6000,Z709,Z709⟩,⟨Z1809,(R Z6762 u82 82),Z1809,Z1809⟩,⟨(R Z2774 u38 38),(R Z7398 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3703⟩,⟨⟨Z975,(R Z6174 u82 82),Z975,Z975⟩,⟨(R Z2133 u97 97),(R Z6887 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3002,(R (R Z7532 u88 88) u104 104),Z3002,Z3002⟩,(R (R Z4868 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4873 u38 38) u102 102),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z980,(R Z6190 u82 82),Z980,Z980⟩,⟨Z2142,Z6898,Z2142,Z2142⟩,⟨(R Z3013 u90 90),(R (R Z7548 u88 88) u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5419 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),(R Z6392 u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2348,Z7036,Z2348,Z2348⟩,⟨Z3201,Z7756,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5792 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,Z6620,Z1452,Z1452⟩,⟨(R u49 Z2551 49),(R (R Z7205 u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3372⟩,⟨⟨Z714,Z6018,Z714,Z714⟩,⟨(R Z1817 u97 97),(R Z6772 u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7404 u88 88) u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z6230 u82 82),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u108 Z2174 108),Z6934,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3062 127),(R Z7612 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z5503,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1235,Z6456,Z1235,Z1235⟩,⟨Z2386,(R Z7087 u88 88),Z2386,Z2386⟩,⟨Z3223,(R Z7821 u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5812 u38 38) u102 102),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1494,Z6690,Z1494,Z1494⟩,⟨(R u113 Z2624 113),(R Z7236 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3460⟩,⟨⟨(R u79 Z744 79),Z6066,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6796 u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u127 Z2852 127),Z7450,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5169,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z6294 u88 88),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u108 Z2219 108),(R Z6958 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3108,(R Z7660 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,Z6518,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7136,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),Z7852,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z630 15),Z5870,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z6720,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2682,(R (R Z7258 u82 82) u104 104),Z2682,Z2682⟩,Z3553⟩,⟨⟨(R (R Z888 u17 17) u26 26),Z6112,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R Z2024 u104 104),(R Z6832 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7500 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3861⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5239,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1091 22),Z6344,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6999,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3151 127),(R Z7714 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5618 u38 38) u102 102),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1392,Z6562,Z1392,Z1392⟩,⟨(R u113 Z2526 113),(R (R Z7181 u82 82) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3272 63)⟩,⟨⟨Z690,(R Z5974 u88 88),Z690,Z690⟩,⟨Z1758,(R Z6749 u82 82),Z1758,Z1758⟩,⟨(R u113 Z2731 113),(R Z7292 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3618⟩,⟨⟨Z961,Z6148,Z961,Z961⟩,⟨(R Z2104 u33 33),(R Z6867 u104 104),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2961,(R Z7518 u88 88),Z2961,Z2961⟩,Z4780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,(R Z6200 u82 82),Z984,Z984⟩,⟨Z2146,(R Z6905 u82 82),Z2146,Z2146⟩,⟨(R Z3017 u90 90),(R Z7553 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5428 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 (R u22 Z1184 22) 32),Z6410,(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨Z2355,(R Z7042 u82 82),Z2355,Z2355⟩,⟨Z3211,Z7766,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5796 u38 38) u102 102),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1470 u31 31),(R Z6632 u104 104),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2572 113),(R (R Z7209 u82 82) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3395⟩,⟨⟨Z718,Z6028,Z718,Z718⟩,⟨(R u36 Z1824 36),(R Z6779 u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2806,(R Z7409 u88 88),Z2806,Z2806⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5124,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z6244,Z1023,Z1023⟩,⟨(R u108 Z2178 108),(R Z6939 u104 104),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3082,Z7634,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z5519 u26 26) u90 90),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6470,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R Z2395 u102 102),(R Z7092 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3227,(R Z7829 u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5816 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,Z6700,Z1499,Z1499⟩,⟨(R u113 Z2635 113),(R Z7240 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3488⟩,⟨⟨(R u79 Z748 79),Z6086,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,(R Z6802 u88 88),Z1911,Z1911⟩,⟨Z2872,(R Z7468 u104 104),Z2872,Z2872⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5208 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1079 22),Z6310,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2229,(R Z6975 u104 104),Z2229,Z2229⟩,⟨Z3112,(R Z7671 u104 104),Z3112,Z3112⟩⟩,⟨⟨Z366,(R (R Z5562 u26 26) u90 90),Z366,Z366⟩,⟨Z1369,Z6530,Z1369,Z1369⟩,⟨(R Z2478 u16 16),(R Z7156 u104 104),(R Z2478 u16 16),(R Z2478 u16 16)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z646 79),Z5915,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z6729,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨Z2691,(R Z7263 u82 82),Z2691,Z2691⟩,Z3561⟩,⟨⟨Z926,Z6120,Z926,Z926⟩,⟨Z2029,Z6838,Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R Z7504 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5277 u38 38) u102 102),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1095 22),(R Z6354 u88 88),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2319,(R Z7016 u104 104),Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z7721,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),Z5640,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1401 32),Z6572,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2534 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3292 127)⟩,⟨⟨Z702,Z5982,Z702,Z702⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z6754 u82 82),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2739 113),(R Z7336 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3637⟩,⟨⟨(R Z967 u81 81),Z6160,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2112,Z6878,Z2112,Z2112⟩,⟨(R Z2988 u26 26),(R Z7522 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,(R (R Z4813 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5059 u26 26) u90 90),Z35,Z35⟩,⟨Z988,(R Z6210 u82 82),Z988,Z988⟩,⟨Z2156,(R (R Z6910 u82 82) u104 104),Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R Z7561 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z269 u38 38),Z5440,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1192,Z6434,Z1192,Z1192⟩,⟨Z2364,(R Z7050 u82 82),Z2364,Z2364⟩,⟨Z3215,(R Z7779 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5801 u38 38) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1480,(R Z6652 u104 104),Z1480,Z1480⟩,⟨Z2594,(R (R Z7214 u82 82) u88 88),Z2594,Z2594⟩,Z3418⟩,⟨⟨Z722,(R Z6036 u82 82),Z722,Z722⟩,⟨(R u36 Z1831 36),(R Z6786 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2834 127),Z7432,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5158 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1037,Z6256,Z1037,Z1037⟩,⟨Z2182,(R Z6947 u88 88),Z2182,Z2182⟩,⟨(R Z3096 u44 44),Z7641,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5528 u26 26) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1277,Z6486,Z1277,Z1277⟩,⟨(R Z2399 u102 102),Z7108,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3241 63),Z7837,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z562 u76 76),Z5836,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 Z1504 32),Z6708,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u36 Z2661 36),(R Z7246 u82 82),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3496⟩,⟨⟨(R u79 Z752 79),Z6094,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6814,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2883,Z7484,Z2883,Z2883⟩,Z3832⟩⟩,⟨⟨⟨Z139,(R (R Z5222 u26 26) u90 90),Z139,Z139⟩,⟨(R u22 Z1083 22),Z6320,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u108 Z2271 108),Z6982,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3116 108),(R Z7690 u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z5568 u26 26) u90 90),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1376,Z6540,Z1376,Z1376⟩,⟨(R Z2504 u104 104),Z7167,(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z657 79),Z5958,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1617 32),(R Z6734 u88 88),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2697 u100 100),(R (R Z7275 u82 82) u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3589⟩,⟨⟨(R Z940 u17 17),Z6132,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2038,(R Z6849 u104 104),Z2038,Z2038⟩,⟨(R u113 Z2943 113),(R Z7509 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5283 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1129,(R Z6366 u88 88),Z1129,Z1129⟩,⟨Z2330,(R Z7021 u104 104),Z2330,Z2330⟩,⟨(R u127 Z3166 127),Z7730,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5673 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1414 12),Z6586,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u49 Z2543 49),(R Z7193 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3298 127)⟩,⟨⟨Z706,Z5992,Z706,Z706⟩,⟨(R u36 Z1773 36),(R Z6758 u82 82),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2750,Z7392,Z2750,Z2750⟩,Z3656⟩,⟨⟨Z972,Z6168,Z972,Z972⟩,⟨Z2125,Z6882,Z2125,Z2125⟩,⟨Z2992,(R Z7528 u88 88),Z2992,Z2992⟩,(R (R Z4822 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5088 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,(R Z6222 u82 82),Z1005,Z1005⟩,⟨(R u108 Z2166 108),(R Z6916 u82 82),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3051 127),(R Z7565 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z5476 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u22 Z1198 22),Z6442,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2378,(R Z7082 u88 88),Z2378,Z2378⟩,⟨Z3219,(R Z7802 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5807 u38 38) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1490,Z6664,Z1490,Z1490⟩,⟨(R u49 Z2610 49),(R Z7228 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3437⟩,⟨⟨(R u15 Z735 15),Z6054,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6792,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u127 Z2846 127),Z7441,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5162 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1069,Z6282,Z1069,Z1069⟩,⟨(R Z2212 u44 44),(R Z6953 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3101,Z7649,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6500,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7126,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),Z7841,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z5853,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u32 Z1516 32),(R Z6714 u82 82),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u36 Z2667 36),(R Z7253 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3527⟩,⟨⟨(R u79 Z786 79),(R Z6104 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1978,(R Z6822 u104 104),Z1978,Z1978⟩,⟨(R Z2906 u104 104),(R (R Z7494 u88 88) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3849⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z5228 u26 26) u90 90),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u22 Z1087 22),Z6334,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6986,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u63 Z3127 63),Z7702,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z390,(R (R Z5581 u26 26) u90 90),Z390,Z390⟩,⟨Z1387,Z6554,Z1387,Z1387⟩,⟨(R u49 Z2515 49),Z7171,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z671,Z5966,Z671,Z671⟩,⟨(R u32 (R (R Z1630 u16 16) u31 31) 32),Z6744,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u32 (R (R Z1630 u16 16) u31 31) 32)⟩,⟨(R u49 Z2706 49),(R Z7281 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3614⟩,⟨⟨Z950,Z6140,Z950,Z950⟩,⟨(R u36 Z2048 36),Z6862,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2953 113),(R Z7513 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4771⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5294,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,(R Z6378 u88 88),Z1168,Z1168⟩,⟨Z2343,Z7032,Z2343,Z2343⟩,⟨Z3194,Z7739,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z446 65),Z5688,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6598,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2547 49),(R Z7200 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3323⟩,⟨⟨Z710,(R Z6004 u104 104),Z710,Z710⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6763 u82 82),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2781,(R Z7399 u88 88),Z2781,Z2781⟩,Z3704⟩,⟨⟨Z976,(R Z6176 u82 82),Z976,Z976⟩,⟨(R Z2134 u97 97),Z6889,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3003,(R Z7535 u88 88),Z3003,Z3003⟩,(R (R Z4869 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32008 ok32008)
