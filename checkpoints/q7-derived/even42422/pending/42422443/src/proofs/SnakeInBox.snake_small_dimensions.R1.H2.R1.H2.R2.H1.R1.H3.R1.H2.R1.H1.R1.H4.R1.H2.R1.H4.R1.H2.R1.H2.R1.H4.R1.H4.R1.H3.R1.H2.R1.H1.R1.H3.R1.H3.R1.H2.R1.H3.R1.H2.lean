import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s36026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1007727) (lf 882795691481956388) (lf 57349)) (node (lf 8117414157133615939724) (lf 1008913530189774888) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 56630687948871) (lf 8855446047466539712540) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876131) (lf 1004418176631062564) (lf 1876131) (lf 1876131))) (node (node (lf 13745036271621) (lf 3473693) (lf 909834881834975288) (lf 13745036271621)) (node (lf 8486322021408760414342) (lf 1135024766928781398) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750412365) (lf 12214435894) (lf 53331750412365) (lf 53331750412365)) (node (lf 132506789388457) (lf 1062972120760156228) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 79724190736521) (lf 3342673) (lf 9003074065242245660740) (lf 79724190736521)) (node (lf 532497) (lf 9298167898639304491024) (lf 532497) (lf 532497)) (node (lf 117112149942421) (lf 9298276011418640646208) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919587536) (lf 9002956938666584981512) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12282159239) (lf 3408255) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 8043735262827291246616) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398294557) (lf 9298276037806919712880) (lf 51133398294557) (lf 51133398294557)) (node (lf 13872528070710259515496) (lf 9002947933666353479692) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 1597575) (lf 8658067569) (lf 7674728330355460833316) (lf 1597575)) (node (lf 1237135) (lf 954870335869190202) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 9150422822457658785832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047258149) (lf 1062972118746890278) (lf 7047258149) (lf 7047258149))) (node (node (lf 756688309476966532) (lf 3309863) (lf 1098989367538040888) (lf 756688309476966532)) (node (lf 57727112224777) (lf 8855121781696298680336) (lf 57727112224777) (lf 57727112224777)) (node (lf 132506252353681) (lf 9298276005921082507318) (lf 132506252353681) (lf 132506252353681)) (node (lf 16846266603) (lf 1062972121565462608) (lf 16846266603) (lf 16846266603))) (node (node (lf 5570207763) (lf 3539291) (lf 8707854110164899299410) (lf 5570207763)) (node (lf 102816619585683) (lf 6862945483724127797272) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248672326) (lf 123159932829786) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846315731) (lf 7453223273088327909388) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268876937) (lf 107212048007184) (lf 10268876937) (lf 10268876937)) (node (lf 4362575901) (lf 756690504405811228) (lf 4362575901) (lf 4362575901)) (node (lf 139103322218715) (lf 1004411577682149384) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615675) (lf 8560054943508725055508) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630814725) (lf 17248952545) (lf 8707908128071660404772) (lf 4630814725)) (node (lf 12953329821) (lf 14362894422) (lf 12953329821) (lf 12953329821)) (node (lf 51132458688525) (lf 131952670539816) (lf 51132458688525) (lf 51132458688525)) (node (lf 15369543845) (lf 1004410480989077554) (lf 15369543845) (lf 15369543845))) (node (node (lf 1946296333) (lf 3506491) (lf 9002893916859104002108) (lf 1946296333)) (node (lf 12550758539) (lf 100065222246416) (lf 12550758539) (lf 12550758539)) (node (lf 120410953392339) (lf 8855446063959214129210) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135039063399416036) (lf 6272523563778688778248) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 15944596496403) (lf 3178857) (lf 15944596496403) (lf 15944596496403)) (node (lf 134152365310100) (lf 7084387477402337886232) (lf 134152365310100) (lf 134152365310100)) (node (lf 15101239449) (lf 1080980466318344268) (lf 15101239449) (lf 15101239449)) (node (lf 16980549875) (lf 909804095509299212) (lf 16980549875) (lf 16980549875))) (node (node (lf 14698373275) (lf 89620398833688) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 102265050841116) (lf 516155) (lf 516155)) (node (lf 794719) (lf 1004417075508805644) (lf 794719) (lf 794719)) (node (lf 68727732084797) (lf 7453367392674450538516) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 4764803079) (lf 3260681) (lf 7305757423382114566186) (lf 4764803079)) (node (lf 1466531) (lf 138551552344140) (lf 1466531) (lf 1466531)) (node (lf 44535523139655) (lf 8855446054063609479208) (lf 44535523139655) (lf 44535523139655)) (node (lf 15503777959) (lf 129757338239032) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301723147) (lf 3260743) (lf 8707854098070271393852) (lf 5301723147)) (node (lf 892941) (lf 116557896908816) (lf 892941) (lf 892941)) (node (lf 64327672045651) (lf 981890277923455040) (lf 64327672045651) (lf 64327672045651)) (node (lf 1974385) (lf 8560036922513145774088) (lf 1974385) (lf 1974385))) (node (node (lf 10537312389) (lf 3375481) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558569) (lf 116558433779736) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439179) (lf 9150593980134220103758) (lf 121510733439179) (lf 121510733439179)) (node (lf 7986667575) (lf 7748515293456293724172) (lf 7986667575) (lf 7986667575))) (node (node (lf 86322065875085) (lf 954870333855924252) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 954848888547278876) (lf 1614019) (lf 1614019)) (node (lf 15101305041) (lf 1004417076045676564) (lf 15101305041) (lf 15101305041)) (node (lf 141304224719085) (lf 747687701855387684) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 548869) (lf 2105591) (lf 1062939679261130788) (lf 548869)) (node (lf 270359) (lf 13087719478) (lf 270359) (lf 270359)) (node (lf 12027736550504384708614) (lf 9298275991627431346204) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892515) (lf 1099000915631702052) (lf 1892515) (lf 1892515))) (node (node (lf 9740061028098951421958) (lf 3408159) (lf 1044942872669356088) (lf 9740061028098951421958)) (node (lf 57727112241189) (lf 1135026965952036954) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412305) (lf 136351656640566) (lf 53331750412305) (lf 53331750412305)) (node (lf 9150666052579048063144) (lf 1004418178912763974) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114908697043081) (lf 3293523) (lf 8117504252211544850506) (lf 114908697043081)) (node (lf 7583834153) (lf 6715317487938654404632) (lf 7583834153) (lf 7583834153)) (node (lf 14832803989) (lf 15033172044) (lf 14832803989) (lf 14832803989)) (node (lf 1990771) (lf 6936642381429482881036) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 8855419023669752184856) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767885) (lf 122608700391487) (lf 53332555767885) (lf 53332555767885)) (node (lf 13872528070710125199416) (lf 9003001976861882023948) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 1597587) (lf 8658034785) (lf 8707745998485074772004) (lf 1597587)) (node (lf 1318945) (lf 1116999922454822970) (lf 1318945) (lf 1318945)) (node (lf 981897982089117834) (lf 7600923341861002149928) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852564549) (lf 1004406082405629994) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033271307) (lf 3162419) (lf 1098993765584617528) (lf 5033271307)) (node (lf 57728185999369) (lf 85771570872336) (lf 57728185999369) (lf 57728185999369)) (node (lf 1080987069898670224) (lf 12482871354) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846250187) (lf 1062972121699680338) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570453523) (lf 3408225) (lf 9003074085033454960744) (lf 5570453523)) (node (lf 12685041813) (lf 8264898033328603856920) (lf 12685041813) (lf 12685041813)) (node (lf 16577650899) (lf 138553498501216) (lf 16577650899) (lf 16577650899)) (node (lf 2007157) (lf 8560027917512914272268) (lf 2007157) (lf 2007157))) (node (node (lf 3959660571) (lf 1008913528579162128) (lf 3959660571) (lf 3959660571)) (node (lf 12953559227) (lf 8855193845887406506012) (lf 12953559227) (lf 12953559227)) (node (lf 139103053766813) (lf 1062972116733624328) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599027) (lf 882786895388934164) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 1044926379994841126) (lf 13221568645)) (node (lf 15100813465) (lf 16107724912) (lf 15100813465) (lf 15100813465)) (node (lf 44535388872717) (lf 981877083783921704) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986815079) (lf 1004418177570586674) (lf 7986815079) (lf 7986815079))) (node (node (lf 5167620109) (lf 3408193) (lf 8707755018878469062716) (lf 5167620109)) (node (lf 352293) (lf 105562780467216) (lf 352293) (lf 352293)) (node (lf 120410819158163) (lf 9298239979323086733370) (lf 120410819158163) (lf 120410819158163)) (node (lf 138554371817700) (lf 6051198663690790535176) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10182981044251920580612) (lf 3342697) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772796967) (lf 8855274908481676066840) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159665344664) (lf 1008926169741606988) (lf 123159665344664) (lf 123159665344664)) (node (lf 16712114405) (lf 7231970430594467725324) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129505521685) (lf 963859940656201752) (lf 51129505521685) (lf 51129505521685)) (node (lf 96718788228421268288241696) (lf 105563585773596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1843423) (lf 1062972117002059788) (lf 1843423) (lf 1843423)) (node (lf 68727329366109) (lf 9002893894868871446548) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4765048839) (lf 3457297) (lf 8560136020396645777450) (lf 4765048839)) (node (lf 15369314469) (lf 1008919579315667022) (lf 15369314469) (lf 15369314469)) (node (lf 61028197523471) (lf 9298239969427482083368) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528037642341) (lf 1004413780195098684) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13892722831) (lf 3260747) (lf 9002902928456405270596) (lf 13892722831)) (node (lf 11068532865973654683660) (lf 138548129792016) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 64327135158293) (lf 1135012667535753280) (lf 64327135158293) (lf 64327135158293)) (node (lf 7584194641) (lf 8707628889501600137224) (lf 7584194641) (lf 7584194641))) (node (node (lf 1677910035) (lf 3506553) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136297) (lf 136349643374616) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 9298140914424935563348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130743) (lf 9002893890470824935436) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223348365) (lf 1080971123422527516) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 1116978477548535836) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 1062972117538930708) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 139104664527069) (lf 765702100364902436) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056431) (lf 7453331372673524531236) (lf 77978150488493595035746308)) (node (lf 86441664369572614215221262) (lf 963877534855512118) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575395639430) (lf 8264961092519480180776) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 1004406082137194534) (lf 1990851) (lf 1990851))) (node (node (lf 92919001325703) (lf 3178789) (lf 945864778902454328) (lf 92919001325703)) (node (lf 31338833174537) (lf 1135030264486920288) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192721) (lf 1116992771199696950) (lf 62128917192721) (lf 62128917192721)) (node (lf 1117024664621449384) (lf 1004417079669555274) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 7674566190327676371080) (lf 3424599) (lf 8707809069770579001418) (lf 7674566190327676371080)) (node (lf 1466419) (lf 702645109854011416) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 116562057658446) (lf 134705007206597) (lf 134705007206597)) (node (lf 8255332403) (lf 8707529812508821061644) (lf 8255332403) (lf 8255332403))) (node (node (lf 10330428896601853558792) (lf 878285499884830736) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126002723126591642) (lf 9150593950447406153752) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332555702301) (lf 1004379691844468744) (lf 53332555702301) (lf 53332555702301)) (node (lf 141303956283625) (lf 6936714443421567451156) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1409359877) (lf 8657838145) (lf 8117477209723059650596) (lf 1409359877)) (node (lf 6509830173) (lf 954870336271843392) (lf 6509830173) (lf 6509830173)) (node (lf 44535388921925) (lf 8265006128515753967656) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443580645) (lf 1004417077522071594) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403029131) (lf 3359031) (lf 1099005860212703288) (lf 10403029131)) (node (lf 128104447385737) (lf 92368640737296) (lf 128104447385737) (lf 128104447385737)) (node (lf 50033618231379) (lf 131953878499386) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584194667) (lf 1099000919389798492) (lf 7584194667) (lf 7584194667))) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 16443138197) (lf 6863008534118911098904) (lf 16443138197) (lf 16443138197)) (node (lf 9076798001593970114710) (lf 954876376337989708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676557187077582389332) (lf 8560036924712169029644) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537361555) (lf 1080971122617221136) (lf 10537361555) (lf 10537361555)) (node (lf 16980091067) (lf 7084369465202851627036) (lf 16980091067) (lf 16980091067)) (node (lf 139103053717661) (lf 1004393985764278284) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846315739) (lf 7231970434992514236436) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 11074183301) (lf 3260675) (lf 8707709970787567370278) (lf 11074183301)) (node (lf 8265006124671490523280) (lf 116553870311459) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 59929625468997) (lf 1134999473396219944) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040927463) (lf 1099000916571226162) (lf 16040927463) (lf 16040927463))) (node (node (lf 702640716170477700) (lf 3547567) (lf 8707773033276978577468) (lf 702640716170477700)) (node (lf 4093992997) (lf 7896071233846752313360) (lf 4093992997) (lf 4093992997)) (node (lf 133605361344659) (lf 116561118134336) (lf 133605361344659) (lf 133605361344659)) (node (lf 7449960527) (lf 6125057697579801018376) (lf 7449960527) (lf 7449960527))) (node (node (lf 10268876947) (lf 3457393) (lf 10268876947) (lf 10268876947)) (node (lf 100617327796375) (lf 864774696439644184) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354475966616) (lf 1080987063388209228) (lf 136354475966616) (lf 136354475966616)) (node (lf 16980549845) (lf 7748479264659274694668) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384569877) (lf 1080971123154092056) (lf 51131384569877) (lf 51131384569877)) (node (lf 140750441906336) (lf 10469605404) (lf 140750441906336) (lf 140750441906336)) (node (lf 1843297) (lf 1004396185324437524) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419804) (lf 9002920916466635718676) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13355786375) (lf 3293461) (lf 8707800044979138199594) (lf 13355786375)) (node (lf 56628540153895) (lf 981901280086278228) (lf 56628540153895) (lf 56628540153895)) (node (lf 131405666967755) (lf 9150422830154240180278) (lf 131405666967755) (lf 131405666967755)) (node (lf 13282160193960349040680) (lf 1062972120223285308) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1187857) (lf 3457357) (lf 8707773037675025088580) (lf 1187857)) (node (lf 11409866894) (lf 8855364976076177129488) (lf 11409866894) (lf 11409866894)) (node (lf 64327135043605) (lf 9150539929242110165056) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 7231970428395444469768) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5838659603) (lf 3375485) (lf 5838659603) (lf 5838659603)) (node (lf 66524816023577) (lf 981868287690899480) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956382669815962) (lf 8855419057754612645974) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577650871) (lf 7748542315054057996300) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719763613) (lf 878304193193394216) (lf 121508719763613) (lf 121508719763613)) (node (lf 11953940561512599404548) (lf 8043735265026314502172) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 942183) (lf 1004400584444756004) (lf 942183) (lf 942183)) (node (lf 9445872513900345131228) (lf 7453250307880231714852) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1335429) (lf 1958111) (lf 8560136017098110894116) (lf 1335429)) (node (lf 1826977) (lf 1116999922186387510) (lf 1826977) (lf 1826977)) (node (lf 43435877294091) (lf 102265856147496) (lf 43435877294091) (lf 43435877294091)) (node (lf 1876069) (lf 1004417077253636134) (lf 1876069) (lf 1876069))) (node (node (lf 92919001391241) (lf 3309861) (lf 945866977925742648) (lf 92919001391241)) (node (lf 2751766537) (lf 6198790635077291409424) (lf 2751766537) (lf 2751766537)) (node (lf 12396716473473078755344) (lf 8855419040162426601526) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7449960523) (lf 1062972121162809418) (lf 7449960523) (lf 7449960523))) (node (node (lf 936836693155217544) (lf 3391835) (lf 9003074068540780544074) (lf 936836693155217544)) (node (lf 12282388627) (lf 8855139800492854706200) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 138552290541646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 738667308461096972) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893333) (lf 878304191582781456) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311931) (lf 9298275989428408090648) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 1004400582565707784) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315284712) (lf 8117306064141126238228) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 2483134469) (lf 17249050817) (lf 9002947946860493013028) (lf 2483134469)) (node (lf 6509830161) (lf 1116999922857476160) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688581) (lf 11274911784) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906676933) (lf 1062972119015325738) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476885643) (lf 3277113) (lf 7748515319844572790844) (lf 11476885643)) (node (lf 1044928033423917192) (lf 8855193839290336739344) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 50033618214931) (lf 1135009369000869946) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389501005) (lf 1099005867393450088) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 3228003) (lf 14161240211) (lf 14161240211)) (node (lf 16443023509) (lf 8264961083723387158552) (lf 16443023509) (lf 16443023509)) (node (lf 16711950551) (lf 1135020364117164108) (lf 16711950551) (lf 16711950551)) (node (lf 13724936103172250566740) (lf 7674611223571009454092) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12550627475) (lf 878301993096364056) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472861) (lf 8043600157037493141532) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135030266232520860) (lf 1004406080392364044) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846119099) (lf 8117414150532183326740) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1105927) (lf 3326211) (lf 882798990016839722) (lf 1105927)) (node (lf 417827) (lf 123158389325900) (lf 417827) (lf 417827)) (node (lf 100344237589254090412032012) (lf 9150539916047970631720) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911047) (lf 122609103093816) (lf 16040911047) (lf 16040911047))) (node (node (lf 85771370446980) (lf 3260741) (lf 8560235109484052758588) (lf 85771370446980)) (node (lf 303117) (lf 9150449830861283524624) (lf 303117) (lf 303117)) (node (lf 8929206032956583854226) (lf 131954281152576) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1974511) (lf 7674584199774221926408) (lf 1974511) (lf 1974511))) (node (node (lf 10537345173) (lf 3277173) (lf 10537345173) (lf 10537345173)) (node (lf 135252212596902) (lf 9150449835259330035736) (lf 135252212596902) (lf 135252212596902)) (node (lf 67626206978123) (lf 1135039055815114828) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147507) (lf 9002857861673805905932) (lf 8121147507) (lf 8121147507))) (node (node (lf 85837127663781805736280084) (lf 878304192388087836) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 131951865233436) (lf 565315) (lf 565315)) (node (lf 12986944728738600452128) (lf 1004406080929234964) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 114852675792886373586534460) (lf 9002956945263654748180) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13355901063) (lf 3490073) (lf 8707709977384637136946) (lf 13355901063)) (node (lf 11342766215) (lf 1135023667417153620) (lf 11342766215) (lf 11342766215)) (node (lf 8781650092566125297806) (lf 8265006136212335362102) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905372803303) (lf 1004417079266902084) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 44531361882121) (lf 3539279) (lf 9002956971651933814852) (lf 44531361882121)) (node (lf 130853293572238) (lf 8855401004873196158992) (lf 130853293572238) (lf 130853293572238)) (node (lf 14295916693) (lf 8855446067257749012544) (lf 14295916693) (lf 14295916693)) (node (lf 141303419347153) (lf 7748515291257270468616) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12282175639) (lf 3506557) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 1134990677303197720) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 9298276025712291807322) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528440393785) (lf 7748569336651822268428) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121508719730829) (lf 107213658619944) (lf 121508719730829) (lf 121508719730829)) (node (lf 116561454579844) (lf 8265123215508996046876) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892581) (lf 1004406082002976804) (lf 1892581) (lf 1892581)) (node (lf 9335178535360133824700) (lf 801730897383931940) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 90117) (lf 974959) (lf 891802890870915108) (lf 90117)) (node (lf 8117414155484147122316) (lf 1116999921246863400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47834057990151) (lf 9150593952646429409308) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925351) (lf 1004423674189283364) (lf 1925351) (lf 1925351))) (node (node (lf 22541666230281) (lf 3490077) (lf 936856480001851448) (lf 22541666230281)) (node (lf 1384489) (lf 1008926176385433690) (lf 1384489) (lf 1384489)) (node (lf 62127843434573) (lf 117659958689846) (lf 62127843434573) (lf 62127843434573)) (node (lf 136904835899561) (lf 1099000917779185732) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114908697059469) (lf 3162451) (lf 7748542346939895201862) (lf 114908697059469)) (node (lf 925761) (lf 9150666003643397701648) (lf 925761) (lf 925761)) (node (lf 134704470319253) (lf 13825065036) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153054011731837136) (lf 9003001974662858768392) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14429642887) (lf 3441023) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393267) (lf 8265096191712208519192) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605901) (lf 122605479125012) (lf 68725718605901) (lf 68725718605901)) (node (lf 13872528070710259515448) (lf 8707809035685718540300) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1204363) (lf 8658067553) (lf 7748515306650433257508) (lf 1204363)) (node (lf 1826967) (lf 981891933633462330) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 9297996775047603634216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852630117) (lf 1099000915765919782) (lf 7852630117) (lf 7852630117))) (node (node (lf 756688309946753158) (lf 3522861) (lf 1044949469739221048) (lf 756688309946753158)) (node (lf 3825541129) (lf 9150269686876188377104) (lf 3825541129) (lf 3825541129)) (node (lf 131956429430990) (lf 105565599039546) (lf 131956429430990) (lf 131956429430990)) (node (lf 15906726091) (lf 1099000918584492112) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570224147) (lf 3277149) (lf 9003002015344788996178) (lf 5570224147)) (node (lf 133603213598867) (lf 7084306412609045069848) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104422856248672278) (lf 138553095848026) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315699) (lf 7674584201973245181964) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805780617) (lf 927848735286345744) (lf 10805780617) (lf 10805780617)) (node (lf 8389140541) (lf 7600815248872875294748) (lf 8389140541) (lf 8389140541)) (node (lf 123709890977949) (lf 1004413776705437704) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255332443) (lf 8707628896098669903892) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 9463472261) (lf 17248952513) (lf 9003074047650059616292) (lf 9463472261)) (node (lf 15100813469) (lf 14631329882) (lf 15100813469) (lf 15100813469)) (node (lf 59928551710733) (lf 136350717116456) (lf 59928551710733) (lf 59928551710733)) (node (lf 9003074085041038983332) (lf 1004411580500721714) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42333143965709) (lf 3522875) (lf 7453376421863937851452) (lf 42333143965709)) (node (lf 15772115115) (lf 7822239221555506102288) (lf 15772115115) (lf 15772115115)) (node (lf 133605092925651) (lf 9150593969139103825978) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135039063399416036) (lf 630578718380752904) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 46731190542357) (lf 3211625) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675118133396) (lf 102264782405656) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 16711852185) (lf 1117009263874179148) (lf 16711852185) (lf 16711852185)) (node (lf 16443662549) (lf 936825693676175372) (lf 16443662549) (lf 16443662549))) (node (node (lf 8043618171440365453450) (lf 107212584878104) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 8855274910680699322396) (lf 516151) (lf 516151)) (node (lf 778331) (lf 1004418175020449804) (lf 778331) (lf 778331)) (node (lf 70926889558125) (lf 7748515297854340235284) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2617368583) (lf 3293449) (lf 7453331375972059414570) (lf 2617368583)) (node (lf 1351717) (lf 954876383787122766) (lf 1351717) (lf 1351717)) (node (lf 61028331806791) (lf 9150593959243499175976) (lf 61028331806791) (lf 61028331806791)) (node (lf 1908841) (lf 134155384815672) (lf 1908841) (lf 1908841))) (node (node (lf 9731956875) (lf 3293511) (lf 8707908141265799938108) (lf 9731956875)) (node (lf 4093943821) (lf 123154966773776) (lf 4093943821) (lf 4093943821)) (node (lf 51132995624981) (lf 1008911876090331200) (lf 51132995624981) (lf 51132995624981)) (node (lf 7584211049) (lf 8707610875103090622472) (lf 7584211049) (lf 7584211049))) (node (node (lf 14295474325) (lf 3408249) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558553) (lf 119856968712216) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139083) (lf 9150666037728258162766) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130803) (lf 8117450174931155845132) (lf 16712130803) (lf 16712130803))) (node (node (lf 103914386186381) (lf 963877533110681628) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 981870486714155036) (lf 1630403) (lf 1630403)) (node (lf 17248821469) (lf 1004418175557320724) (lf 17248821469) (lf 17248821469)) (node (lf 141304224653533) (lf 6936723459416915230756) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 90119) (lf 2105583) (lf 1098968476816965668) (lf 90119)) (node (lf 270351) (lf 107214598144054) (lf 270351) (lf 270351)) (node (lf 1035945575865442498) (lf 7084369471799921393704) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990891) (lf 1004396186532397094) (lf 1990891) (lf 1990891))) (node (node (lf 9740061028098951421956) (lf 3440927) (lf 1062957271447273528) (lf 9740061028098951421956)) (node (lf 3825541159) (lf 1080987066810892384) (lf 3825541159) (lf 3825541159)) (node (lf 62127843434513) (lf 138550679928886) (lf 62127843434513) (lf 62127843434513)) (node (lf 1080992019110461608) (lf 1004423676470984774) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 114909770817677) (lf 3342675) (lf 8707800062571324244042) (lf 114909770817677)) (node (lf 7583637521) (lf 6862891440528599253016) (lf 7583637521) (lf 7583637521)) (node (lf 16443416773) (lf 16107044940) (lf 16443416773) (lf 16443416773)) (node (lf 7852679251) (lf 7231790286609372577804) (lf 7852679251) (lf 7852679251))) (node (node (lf 31337759285257) (lf 107212852977692) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 9150566928849641881624) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057749) (lf 122608834625599) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775554793) (lf 8707908114877520871436) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 7158066364012550996100) (lf 8658034753) (lf 9002893903664964468772) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 1135014320964337722) (lf 2214830105) (lf 2214830105)) (node (lf 1053955576127045770) (lf 7822284270745919422504) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852564517) (lf 1004410480452206634) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885804043) (lf 3277107) (lf 1062970465587003448) (lf 2885804043)) (node (lf 92919941079177) (lf 6715371526736136437776) (lf 92919941079177) (lf 92919941079177)) (node (lf 1080987069898670224) (lf 113262180548666) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846250155) (lf 1099000918718709842) (lf 16846250155) (lf 16846250155))) (node (node (lf 10134659219) (lf 3440993) (lf 10134659219) (lf 10134659219)) (node (lf 16443220147) (lf 8855193843688383250456) (lf 16443220147) (lf 16443220147)) (node (lf 16577650887) (lf 136355548954736) (lf 16577650887) (lf 16577650887)) (node (lf 68727597867123) (lf 8707601870102859120652) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6107144219) (lf 1080943082922598416) (lf 6107144219) (lf 6107144219)) (node (lf 106115557187741) (lf 9150341751067296202780) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103322218709) (lf 1099000913752653832) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599019) (lf 945837291111645204) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 1062940778772758566) (lf 10000375941)) (node (lf 12953329809) (lf 16644595832) (lf 12953329809) (lf 12953329809)) (node (lf 59929625501773) (lf 1008898681950797864) (lf 59929625501773) (lf 59929625501773)) (node (lf 7047274567) (lf 1004423675128807474) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000833945388945089052676) (lf 3440961) (lf 7748542341442337062972) (lf 81000833945388945089052676)) (node (lf 499755) (lf 864770298393133072) (lf 499755) (lf 499755)) (node (lf 133604958691475) (lf 9298276008120105762874) (lf 133604958691475) (lf 133604958691475)) (node (lf 138554573168868) (lf 7231790284410349322248) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10182981046450943836164) (lf 3244397) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 9150422813661565763608) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867253227672) (lf 1080983764853276748) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712114389) (lf 7305757406889440149516) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129505521677) (lf 963877532842246168) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197728417) (lf 864776895462899740) (lf 141300197728417) (lf 141300197728417)) (node (lf 1827035) (lf 1099000914021089292) (lf 1827035) (lf 1827035)) (node (lf 68727329366077) (lf 7748542319452104507412) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9597689991) (lf 3178773) (lf 8707709972986590625834) (lf 9597689991)) (node (lf 15369281669) (lf 1080977173353726030) (lf 15369281669) (lf 15369281669)) (node (lf 100949364644900102929465358) (lf 9298275998224501112872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528037642281) (lf 1004418178241675324) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171595) (lf 3293515) (lf 7674755369545411149892) (lf 1171595)) (node (lf 11476983951) (lf 927820693310636048) (lf 11476983951) (lf 11476983951)) (node (lf 64327672045637) (lf 8265069192104676802624) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584161873) (lf 891787497708126216) (lf 7584161873) (lf 7584161873))) (node (node (lf 3691192343) (lf 3539321) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 138548666662936) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 8855446078252865290324) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577880279) (lf 8707754992490189996044) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914654638229) (lf 1116999920441557020) (lf 103914654638229) (lf 103914654638229)) (node (lf 55531042086981) (lf 1134992876326453276) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 1099000914557960212) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 6936741473815424745508) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1106053) (lf 2056415) (lf 7674692301558441803812) (lf 1106053)) (node (lf 1319067) (lf 981891933365026870) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 8855256902879259574312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990819) (lf 1004410480183771174) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 3195173) (lf 1044943972181000248) (lf 84122371432581)) (node (lf 57728185999399) (lf 1117024662070427760) (lf 57728185999399) (lf 57728185999399)) (node (lf 12396716473473078771788) (lf 9150539923744552026166) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1925227) (lf 1004418179181199434) (lf 1925227) (lf 1925227))) (node (node (lf 936828446616682632) (lf 3490135) (lf 9002956974950468698186) (lf 936828446616682632)) (node (lf 11289920813158002606098) (lf 7600761203478323494936) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510330671253) (lf 117661569302606) (lf 121510330671253) (lf 121510330671253)) (node (lf 7718199347) (lf 9002677717688710758412) (lf 7718199347) (lf 7718199347))) (node (node (lf 10330428900450345598984) (lf 878287698908119056) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1548349) (lf 9298167903037351002136) (lf 1548349) (lf 1548349)) (node (lf 68725987057693) (lf 1004384089891045384) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018101) (lf 7231862348601457147924) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 2483101701) (lf 17249050873) (lf 8707773020082839044132) (lf 2483101701)) (node (lf 2214797329) (lf 1008913531800387648) (lf 2214797329) (lf 2214797329)) (node (lf 51132727140427) (lf 8855301938875533361192) (lf 51132727140427) (lf 51132727140427)) (node (lf 15638241477) (lf 1004418177033715754) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 3424567) (lf 7305793462074738245692) (lf 11476770955)) (node (lf 92919873962120) (lf 756683907336044560) (lf 92919873962120) (lf 92919873962120)) (node (lf 63227757764691) (lf 136351925076026) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727060930637) (lf 1062977062656868415) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013723795) (lf 3539297) (lf 12013723795) (lf 12013723795)) (node (lf 12684927125) (lf 7084369463003828371480) (lf 12684927125) (lf 12684927125)) (node (lf 15101255893) (lf 981897974504865868) (lf 15101255893) (lf 15101255893)) (node (lf 13724936103172250681444) (lf 8707610877302113878028) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537361547) (lf 1116999919636250640) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021021) (lf 100066027552796) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135030266232520916) (lf 1004396184787566604) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846315707) (lf 7305757411287486660628) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 8707755006783841157158) (lf 13221666949)) (node (lf 303139) (lf 116561319460940) (lf 303139) (lf 303139)) (node (lf 51132458639373) (lf 8265069178910537269288) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577798375) (lf 122608163455032) (lf 16577798375) (lf 16577798375))) (node (node (lf 702640716170477700) (lf 3178821) (lf 9002920938456868274236) (lf 702640716170477700)) (node (lf 2885984269) (lf 8043645186436697161744) (lf 2885984269) (lf 2885984269)) (node (lf 8929206034056162730178) (lf 117660629778496) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194347) (lf 6272631650169745866760) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537312403) (lf 3482023) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 8043645190834743672856) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794139) (lf 1117015860944044108) (lf 1794139) (lf 1794139)) (node (lf 16443547861) (lf 8117414146134136815628) (lf 16443547861) (lf 16443547861))) (node (node (lf 51131384569869) (lf 1116999920173121560) (lf 51131384569869) (lf 51131384569869)) (node (lf 140750441906336) (lf 113260167282716) (lf 140750441906336) (lf 140750441906336)) (node (lf 53332555735073) (lf 1004400583371014164) (lf 53332555735073) (lf 53332555735073)) (node (lf 114852675792889672658419772) (lf 8560226080294565445652) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11208351879) (lf 3326229) (lf 8707854088174666743850) (lf 11208351879)) (node (lf 10847144904496058220550) (lf 1008922877850550356) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 131405666967751) (lf 9297996782744185028662) (lf 131405666967751) (lf 131405666967751)) (node (lf 13282196222757368004648) (lf 1099000917242314812) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9346855575561) (lf 3359055) (lf 9002920942854914785348) (lf 9346855575561)) (node (lf 15973302438) (lf 9150512881256066826256) (lf 15973302438) (lf 15973302438)) (node (lf 14832804051) (lf 8855401031261475225664) (lf 14832804051) (lf 14832804051)) (node (lf 132507192074449) (lf 7674692286165279014920) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5838921751) (lf 3391869) (lf 5838921751) (lf 5838921751)) (node (lf 66524279021593) (lf 1008889885857775640) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 8855446079352376918102) (lf 1810525) (lf 1810525)) (node (lf 9150697582724241866934) (lf 8117477196528920117260) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914386137229) (lf 878307491728326696) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940565910645915652) (lf 8265096193911231774748) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 942187) (lf 122606552809508) (lf 942187) (lf 942187)) (node (lf 9445872513900345131196) (lf 7674611236765148987428) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1597573) (lf 1153058960071049438) (lf 8707709969688055742500) (lf 1597573)) (node (lf 1269911) (lf 1135014320695902262) (lf 1269911) (lf 1269911)) (node (lf 58829979623499) (lf 837761894768394280) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315726437) (lf 1004418176765280294) (lf 7315726437) (lf 7315726437))) (node (node (lf 6198790635083801870468) (lf 3326245) (lf 990902974870536248) (lf 6198790635083801870468)) (node (lf 7046766629) (lf 6715299469142098378768) (lf 7046766629) (lf 7046766629)) (node (lf 132506252353743) (lf 9298140897932261146678) (lf 132506252353743) (lf 132506252353743)) (node (lf 8255266891) (lf 1099000918181838922) (lf 8255266891) (lf 8255266891))) (node (node (lf 1204243) (lf 3440987) (lf 8707854109065387671632) (lf 1204243)) (node (lf 16308953267) (lf 9150287705672744402968) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 131955623329876) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 6936714439023520940044) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893321) (lf 864780748316999696) (lf 10268893321) (lf 10268893321)) (node (lf 4094124061) (lf 6862945485923151052828) (lf 4094124061) (lf 4094124061)) (node (lf 68725718491165) (lf 122604673761288) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056315) (lf 8560027921910960783380) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630618117) (lf 17249018097) (lf 8117513238520078680100) (lf 4630618117)) (node (lf 6510092321) (lf 1597516) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710789) (lf 113260972589096) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676901) (lf 1099000916034355242) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624369291) (lf 3359035) (lf 8117450201319434911804) (lf 13624369291)) (node (lf 127554691580040) (lf 9150341744470226436112) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020456222141603906) (lf 9298122885732774887482) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 110016824881924623630630988) (lf 1099008066416705644) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161436819) (lf 3260771) (lf 14161436819) (lf 14161436819)) (node (lf 103366039732372) (lf 8855256894083166552088) (lf 103366039732372) (lf 103366039732372)) (node (lf 15101255833) (lf 963886874261880908) (lf 15101255833) (lf 15101255833)) (node (lf 139104933028083) (lf 8707628891700623392780) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14698111123) (lf 878304192119652376) (lf 14698111123) (lf 14698111123)) (node (lf 16980091037) (lf 8855256896282189807644) (lf 16980091037) (lf 16980091037)) (node (lf 1135028616763703452) (lf 1004410478438940684) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9298289549712696230074) (lf 8560136008302017871892) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 936842186350592042) (lf 1006706695)) (node (lf 1351843) (lf 131954482479180) (lf 1351843) (lf 1351843)) (node (lf 100344827939109294114947084) (lf 9298113868637915480104) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 122609640030264) (lf 16040911015) (lf 16040911015))) (node (node (lf 85771571798148) (lf 3293509) (lf 8707809062073997606972) (lf 85771571798148)) (node (lf 892965) (lf 9298023783451228373008) (lf 892965) (lf 892965)) (node (lf 8929206034056095482002) (lf 136352327729216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1958123) (lf 8560027915313891016712) (lf 1958123) (lf 1958123))) (node (node (lf 117108525703317) (lf 3309941) (lf 117108525703317) (lf 117108525703317)) (node (lf 135252212596886) (lf 9298023787849274884120) (lf 135252212596886) (lf 135252212596886)) (node (lf 67626072629275) (lf 1135043453861691468) (lf 67626072629275) (lf 67626072629275)) (node (lf 8121147495) (lf 7305793435686459179020) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280076) (lf 13087506460) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 136349911810076) (lf 581699) (lf 581699)) (node (lf 12987084341976450695200) (lf 1004410478975811604) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245805) (lf 8707854076080038838292) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13356032135) (lf 3522841) (lf 1044938474622779448) (lf 13356032135)) (node (lf 15503532199) (lf 981902379597906006) (lf 15503532199) (lf 15503532199)) (node (lf 8781650092566125265038) (lf 8855301946572114755638) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132506789404841) (lf 1004418178778546244) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5435957261) (lf 3211601) (lf 8707854102468317904964) (lf 5435957261)) (node (lf 532521) (lf 8855419019271705673744) (lf 532521) (lf 532521)) (node (lf 121510330785989) (lf 9150593972437638709312) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303419314385) (lf 9002893888271801679880) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14429659287) (lf 3539325) (lf 14429659287) (lf 14429659287)) (node (lf 94902964506261946789871642) (lf 7822347312344609701912) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555816989) (lf 9150666047623862812768) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528440295481) (lf 8117504218126684389388) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6936696433977169445004) (lf 927848736896958504) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125357547602052) (lf 8855419025868775440412) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925349) (lf 1004410480049553444) (lf 1925349) (lf 1925349)) (node (lf 9445872510601273245884) (lf 6936777502612443775012) (lf 9445872510601273245884) (lf 9445872510601273245884)))))) (node (node (node (node (node (lf 155653) (lf 115457138689183988937637950) (lf 936838887815708708) (lf 155653)) (node (lf 8117414157133615890572) (lf 1135014319756378152) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027736550504854511682) (lf 9150666010240467468316) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990887) (lf 1044957720103157796) (lf 1990887) (lf 1990887))) (node (node (lf 9740061023700435124228) (lf 3522845) (lf 945863679390810168) (lf 9740061023700435124228)) (node (lf 2751782949) (lf 1080983770423492698) (lf 2751782949) (lf 2751782949)) (node (lf 44535523155985) (lf 123157516910646) (lf 44535523155985) (lf 44535523155985)) (node (lf 136905372803241) (lf 1004413780866187334) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114908697059465) (lf 3227987) (lf 9003002008747719229510) (lf 114908697059465)) (node (lf 925713) (lf 9298239956233342550032) (lf 925713) (lf 925713)) (node (lf 14832804037) (lf 14362001484) (lf 14832804037) (lf 14832804037)) (node (lf 1153054011731804368) (lf 8707908112678497615880) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14429905047) (lf 3473791) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 9298113859841822457880) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398229021) (lf 122606552866852) (lf 51133398229021) (lf 51133398229021)) (node (lf 13872496543863466164280) (lf 9002956940865608237068) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335435) (lf 8658067521) (lf 8117450188125295378468) (lf 1335435)) (node (lf 1826959) (lf 1008913531397734458) (lf 1826959) (lf 1826959)) (node (lf 99740291233316286277107722) (lf 105564391079976) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315693637) (lf 1004400584847409194) (lf 7315693637) (lf 7315693637))) (node (node (lf 756688309946753156) (lf 3244337) (lf 1062963868517138488) (lf 756688309946753156)) (node (lf 7046897705) (lf 6198808649475800924176) (lf 7046897705) (lf 7046897705)) (node (lf 123159329751184) (lf 8265006138411358617658) (lf 123159329751184) (lf 123159329751184)) (node (lf 15906726059) (lf 1004423677276291154) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422773267) (lf 3318163) (lf 8707908158857985982556) (lf 3422773267)) (node (lf 8929061901273685835922) (lf 92369177608216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248573974) (lf 131956428636256) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16309182643) (lf 7748371178268217606156) (lf 16309182643) (lf 16309182643))) (node (node (lf 720660063086346376) (lf 954870333050617872) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723839311901) (lf 8043537106642709839900) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766869) (lf 1004418174752014344) (lf 139103053766869) (lf 139103053766869)) (node (lf 8255266907) (lf 8117369114535909539860) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 10000343173) (lf 17248821441) (lf 846767993437749286) (lf 10000343173)) (node (lf 10805780625) (lf 15033983072) (lf 10805780625) (lf 10805780625)) (node (lf 51132727140421) (lf 138549740404776) (lf 51132727140421) (lf 51132727140421)) (node (lf 1892455) (lf 1004413779524010034) (lf 1892455) (lf 1892455))) (node (node (lf 5167521805) (lf 3350935) (lf 7674737350748855124028) (lf 5167521805)) (node (lf 15771984011) (lf 9150404794865009737744) (lf 15771984011) (lf 15771984011)) (node (lf 118211795902611) (lf 9298167921729048674362) (lf 118211795902611) (lf 118211795902611)) (node (lf 131957302051044) (lf 6936606350433440595976) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 83418980732527781374738436) (lf 3260777) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134153036398740) (lf 837753098675372056) (lf 134153036398740) (lf 134153036398740)) (node (lf 16711950489) (lf 1135023662652096588) (lf 16711950489) (lf 16711950489)) (node (lf 139104933028069) (lf 990868890009927692) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1286173) (lf 927848735823216664) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 9150422815860589019164) (lf 1581121) (lf 1581121)) (node (lf 778327) (lf 1004423672578670604) (lf 778327) (lf 778327)) (node (lf 70926889558109) (lf 8117450179329202356244) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 4764852231) (lf 3326217) (lf 7674692304856976687146) (lf 4764852231)) (node (lf 10773348921001831055364) (lf 963883583041880142) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 61028197556295) (lf 9298167911833444024360) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528037642343) (lf 1004410481660166204) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731956871) (lf 3162443) (lf 9003056046445689634876) (lf 9731956871)) (node (lf 7315365925) (lf 131951059927056) (lf 7315365925) (lf 7315365925)) (node (lf 64327135158341) (lf 1080969471202000960) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129722695761) (lf 6936741458422261956616) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822122132367603810436) (lf 3424633) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 66524816023607) (lf 123155503644696) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139035) (lf 9298276019115222040654) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130791) (lf 8560172032700990390284) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572230797) (lf 981891931620196380) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663171) (lf 1008892084881031196) (lf 1663171) (lf 1663171)) (node (lf 15101304993) (lf 1004423673115541524) (lf 15101304993) (lf 15101304993)) (node (lf 141304224653501) (lf 8560036937906308562980) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 155655) (lf 2105567) (lf 7231970443788607258660) (lf 155655)) (node (lf 221207) (lf 927848737836482614) (lf 221207) (lf 221207)) (node (lf 963883583311200390) (lf 100066832859176) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925315) (lf 1004400584578973734) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432583) (lf 3490079) (lf 1098986069003108408) (lf 84122371432583)) (node (lf 2751782921) (lf 1080987068958376032) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192781) (lf 981884780365316150) (lf 62128917192781) (lf 62128917192781)) (node (lf 1117020816129425576) (lf 1062972120894373958) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 114909770817673) (lf 3359063) (lf 9002947967751213940810) (lf 114909770817673)) (node (lf 7583834129) (lf 7084252369413516525592) (lf 7583834129) (lf 7583834129)) (node (lf 14295802005) (lf 16643981388) (lf 14295802005) (lf 14295802005)) (node (lf 7852679219) (lf 7748299120674179547148) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330320810210796666888) (lf 107214597963811) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1126003273486450842) (lf 9298140881439586730008) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332555767837) (lf 122609103093823) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712130805) (lf 9003074034455920082956) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1089541) (lf 8657969249) (lf 7674737337554715590692) (lf 1089541)) (node (lf 2214830097) (lf 12886237248) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173196812426) (lf 7896071247040891846696) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 6778560549) (lf 1004411579963850794) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033517067) (lf 3309875) (lf 1098999263142838328) (lf 5033517067)) (node (lf 128104447402149) (lf 6862945479326081286160) (lf 128104447402149) (lf 128104447402149)) (node (lf 131956429430928) (lf 119859250413626) (lf 131956429430928) (lf 131956429430928)) (node (lf 15772246187) (lf 1044957723861254236) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403094675) (lf 3473761) (lf 10403094675) (lf 10403094675)) (node (lf 12013838485) (lf 9150341748868272947224) (lf 12013838485) (lf 12013838485)) (node (lf 14430036119) (lf 138554572243056) (lf 14430036119) (lf 14430036119)) (node (lf 68727597867109) (lf 9002749775282748817420) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3959644171) (lf 1080953530431176720) (lf 3959644171) (lf 3959644171)) (node (lf 139101174472891) (lf 9297915703657241051164) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709890928797) (lf 1004384090159480844) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980599003) (lf 990873288056438804) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11074117765) (lf 3195139) (lf 7231970444888118886438) (lf 11074117765)) (node (lf 15100813457) (lf 16913031292) (lf 15100813457) (lf 15100813457)) (node (lf 51132727140365) (lf 1080956277062467624) (lf 51132727140365) (lf 51132727140365)) (node (lf 7047274535) (lf 1044957721042681906) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720907) (lf 3506497) (lf 8117477222917199183932) (lf 86321394720907)) (node (lf 352269) (lf 7600923328666862616592) (lf 352269) (lf 352269)) (node (lf 133605361377491) (lf 12885524544) (lf 133605361377491) (lf 133605361377491)) (node (lf 1957999) (lf 7748299118475156291592) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046451145187332) (lf 3285391) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 93696104730989123407757334) (lf 9297996766251510611992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136353804877976) (lf 1117012562409111628) (lf 136353804877976) (lf 136353804877976)) (node (lf 139104664461525) (lf 7453331359479384997900) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 33537050976269) (lf 981891931351760920) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953551008) (lf 8265006121918684200988) (lf 12953551008) (lf 12953551008)) (node (lf 1827031) (lf 1004392886789505044) (lf 1827031) (lf 1827031)) (node (lf 68727329235005) (lf 8117477200926966628372) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 10134560903) (lf 3195157) (lf 9002857878166480322602) (lf 10134560903)) (node (lf 1026913085091496068) (lf 1135020368882270286) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100949364644899552838074382) (lf 102266795671606) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13282196226605860044900) (lf 1004423675799896124) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1171591) (lf 3375437) (lf 7748542345840383574084) (lf 1171591)) (node (lf 16040419495) (lf 954842291477512208) (lf 16040419495) (lf 16040419495)) (node (lf 51132995510293) (lf 8265096213702441074752) (lf 51132995510293) (lf 51132995510293)) (node (lf 111225898279995991999184976) (lf 1044909887320424456) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5838675991) (lf 3187075) (lf 5838675991) (lf 5838675991)) (node (lf 35737953443865) (lf 927825091357147160) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029675162) (lf 9298276022413756923988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577880247) (lf 9002902897670079692812) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914654638221) (lf 1135014318951071772) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940565911115702338) (lf 7896134290838605381660) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 942181) (lf 1004393987374891044) (lf 942181) (lf 942181)) (node (lf 139104664395965) (lf 7231889378995314442276) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1138821) (lf 2023663) (lf 7748479277853414228004) (lf 1138821)) (node (lf 1319063) (lf 1008913531129298998) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 9150404808059149271080) (lf 1663051) (lf 1663051)) (node (lf 1597603) (lf 1004411579695415334) (lf 1597603) (lf 1597603))) (node (node (lf 92918464454789) (lf 3227941) (lf 1098987168514752568) (lf 92918464454789)) (node (lf 57727112241161) (lf 1135039060579942512) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716465226540220432) (lf 8855401025763917086774) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7315742795) (lf 1004423676739420234) (lf 7315742795) (lf 7315742795))) (node (node (lf 936836693155233932) (lf 3539287) (lf 8707854105766852788298) (lf 936836693155233932)) (node (lf 11289920815357025861650) (lf 8043483061248158040088) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134705007206549) (lf 123159127523406) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577896691) (lf 6125057699778824273932) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330428900450345582600) (lf 878294295977984016) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4362575931) (lf 9150666008041444212760) (lf 4362575931) (lf 4362575931)) (node (lf 68725718556749) (lf 1004392885984198664) (lf 68725718556749) (lf 68725718556749)) (node (lf 16712114409) (lf 7674584206371291693076) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 4630585349) (lf 17249050865) (lf 8560226089090658467876) (lf 4630585349)) (node (lf 4362346521) (lf 1080969474624847936) (lf 4362346521) (lf 4362346521)) (node (lf 59928820162635) (lf 9150449844055423057960) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638241445) (lf 1004423674591936554) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 3506487) (lf 7453367414664683094076) (lf 13624254603)) (node (lf 127554691580068) (lf 7600815242275805528080) (lf 127554691580068) (lf 127554691580068)) (node (lf 63228026200147) (lf 138550948364346) (lf 63228026200147) (lf 63228026200147)) (node (lf 8389533805) (lf 1062977062656868447) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161207443) (lf 3162467) (lf 14161207443) (lf 14161207443)) (node (lf 16443220133) (lf 100065759117336) (lf 16443220133) (lf 16443220133)) (node (lf 16711868629) (lf 1008919572671742028) (lf 16711868629) (lf 16711868629)) (node (lf 13724918087124272316500) (lf 765688906225369100) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12550643867) (lf 1135014318145765392) (lf 12550643867) (lf 12550643867)) (node (lf 12953559197) (lf 819740899189112860) (lf 12953559197) (lf 12953559197)) (node (lf 1008927827197329564) (lf 1004400582834143244) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846250203) (lf 7453331363877431509012) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13221798021) (lf 3293443) (lf 8707908129171172032550) (lf 13221798021)) (node (lf 319523) (lf 117660831105100) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 8855364989270316662824) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 122608700391480) (lf 15638257863) (lf 15638257863))) (node (node (lf 79174300680324) (lf 3195205) (lf 8560226102284798001212) (lf 79174300680324)) (node (lf 7315218445) (lf 8265006115321614434320) (lf 7315218445) (lf 7315218445)) (node (lf 8043744303020015894674) (lf 119859653066816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194343) (lf 738665109437841416) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295408787) (lf 3178869) (lf 14295408787) (lf 14295408787)) (node (lf 135801968320663) (lf 8265006119719660945432) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398278219) (lf 1135030259721961548) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298276040563618513108) (lf 8560136003903971360780) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85835946946058649289785356) (lf 1135014318682636312) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17181450400) (lf 119857237147676) (lf 17181450400) (lf 17181450400)) (node (lf 70925010313249) (lf 122605479067668) (lf 70925010313249) (lf 70925010313249)) (node (lf 114852675792889672658288700) (lf 8707800032884510294036) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355835527) (lf 3375385) (lf 8707908131370195288106) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 1080980471888609364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125297862) (lf 105565330604086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13282196226605860044840) (lf 1004411581708681284) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 18143082815497) (lf 3457359) (lf 8707800059272789360708) (lf 18143082815497)) (node (lf 15973302414) (lf 8855391997673941401616) (lf 15973302414) (lf 15973302414)) (node (lf 14295916741) (lf 8265123235300205346880) (lf 14295916741) (lf 14295916741)) (node (lf 141303419347177) (lf 8560136001704948105224) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268893331) (lf 3416479) (lf 10268893331) (lf 10268893331)) (node (lf 11511308769138242289688) (lf 1080947480969445400) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 53332555817045) (lf 8855446081551400173658) (lf 53332555817045) (lf 53332555817045)) (node (lf 2039929) (lf 8707773006888699510796) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 11274616867) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115943859833552900) (lf 9298113862040845713436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876579) (lf 846766894127480868) (lf 876579) (lf 876579)) (node (lf 9445872513900345000124) (lf 8117333094534983532580) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1138823) (lf 2105473) (lf 9002857874867945439268) (lf 1138823)) (node (lf 1269903) (lf 13087752250) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 8264979106917989695528) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852597349) (lf 1004423674323501094) (lf 7852597349) (lf 7852597349))) (node (node (lf 684626317392527492) (lf 3162407) (lf 1044946171204288568) (lf 684626317392527492)) (node (lf 31338833158153) (lf 7084234350616960499728) (lf 31338833158153) (lf 31338833158153)) (node (lf 123709085573265) (lf 8855446061760190873654) (lf 123709085573265) (lf 123709085573265)) (node (lf 7181262891) (lf 1004418179583852624) (lf 7181262891) (lf 7181262891))) (node (node (lf 1812111379) (lf 3473755) (lf 8707908152260916215888) (lf 1812111379)) (node (lf 12550824083) (lf 9297861658262689251352) (lf 12550824083) (lf 12550824083)) (node (lf 65426781003847) (lf 119861129461846) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880275) (lf 7231862344203410636812) (lf 16577880275) (lf 16577880275))) (node (node (lf 88520954912905) (lf 878307490117713936) (lf 88520954912905) (lf 88520954912905)) (node (lf 8389107771) (lf 7084306414808068325404) (lf 8389107771) (lf 8389107771)) (node (lf 105180088500219139439820828) (lf 1004406080123928584) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8389615731) (lf 8707601874500905631764) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 2483200005) (lf 17249018081) (lf 8707809048879858073636) (lf 2483200005)) (node (lf 10805813401) (lf 13826023502) (lf 10805813401) (lf 10805813401)) (node (lf 42336231399437) (lf 117659019165736) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547845) (lf 122607492333618) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3391803) (lf 8560172059089269456956) (lf 13624500363)) (node (lf 127554691563656) (lf 9297915697060171284496) (lf 127554691563656) (lf 127554691563656)) (node (lf 102158438002440724053245970) (lf 8855419042361449857082) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104396091627) (lf 5460866824533992112136) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134153036513444) (lf 9150404799263056248856) (lf 134153036513444) (lf 134153036513444)) (node (lf 16711868569) (lf 981901273039798348) (lf 16711868569) (lf 16711868569)) (node (lf 16712114419) (lf 846753699786588172) (lf 16712114419) (lf 16712114419))) (node (node (lf 12550627467) (lf 878307490654584856) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898730652) (lf 9150404801462079504412) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1135030266232471708) (lf 1004411577950584844) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2072701) (lf 8707709960891962720276) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543577607) (lf 3211529) (lf 1062942977796014122) (lf 1543577607)) (node (lf 1368227) (lf 136352529055820) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114897932) (lf 8265123222106065813544) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781959) (lf 122610311200824) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3342661) (lf 9002956967253887303740) (lf 1171471)) (node (lf 499725) (lf 9664299024) (lf 499725) (lf 499725)) (node (lf 1744981) (lf 138551351017536) (lf 1744981) (lf 1744981)) (node (lf 1958119) (lf 8707601867903835865096) (lf 1958119) (lf 1958119))) (node (node (lf 10268876933) (lf 3342709) (lf 10268876933) (lf 10268876933)) (node (lf 135252212498582) (lf 10201169944) (lf 135252212498582) (lf 135252212498582)) (node (lf 104576584825608357357961242) (lf 8265105228598277226574) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147479) (lf 7453367388276404027404) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663780156267462668) (lf 107212853313564) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 138548935098396) (lf 614467) (lf 614467)) (node (lf 106390194929471084095471648) (lf 1004411578487455764) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139105067180253) (lf 9003001981259928535060) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 7305658333200028598407) (lf 3375389) (lf 1062952873400696888) (lf 7305658333200028598407)) (node (lf 12282290311) (lf 1008923977362178134) (lf 12282290311) (lf 12282290311)) (node (lf 8781650092016033906830) (lf 9150449851752004452406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136904835915945) (lf 1004423676336767044) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5435957257) (lf 3244369) (lf 9003002007648207601732) (lf 5435957257)) (node (lf 335889) (lf 8855446040869469945872) (lf 335889) (lf 335889)) (node (lf 134705007206611) (lf 9298167925027583557696) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445818464107210014928) (lf 8117477194329896861704) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12282159251) (lf 3359103) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 8855364980474223640600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294605) (lf 9298240000213807661152) (lf 51133398294605) (lf 51133398294605)) (node (lf 70926621122665) (lf 8560226075896518934540) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 8117288054694580748428) (lf 954870334661230632) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026937276495052932) (lf 9150566931048665137180) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990885) (lf 1004411579561197604) (lf 1990885) (lf 1990885)) (node (lf 1056887) (lf 8707664933691781955620) (lf 1056887) (lf 1056887)))))) (node (node (node (node (node (lf 286725) (lf 2105595) (lf 1044925280483213348) (lf 286725)) (node (lf 270363) (lf 878307492667850806) (lf 270363) (lf 270363)) (node (lf 12027736546106338197510) (lf 9298239962830412316700) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892547) (lf 1062972118612672548) (lf 1892547) (lf 1892547))) (node (node (lf 9740061028098481635332) (lf 3359007) (lf 990899676335603768) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 1117012567442522202) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192783) (lf 131953610063926) (lf 62128917192783) (lf 62128917192783)) (node (lf 1117024664621465828) (lf 1004417079401119814) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 88520417976457) (lf 3277139) (lf 7748569370736682729546) (lf 88520417976457)) (node (lf 4362412049) (lf 6198808653873847435288) (lf 4362412049) (lf 4362412049)) (node (lf 16443482325) (lf 14630469708) (lf 16443482325) (lf 16443482325)) (node (lf 1153054011597586640) (lf 6051198665889813790732) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7896026202252887867526) (lf 3506559) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001394393259) (lf 8265123213309972791320) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605853) (lf 122606687084582) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710259417144) (lf 8707854071681992327180) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 1597579) (lf 8658034801) (lf 8560172045895129923620) (lf 1597579)) (node (lf 999887088542466190) (lf 1080971125435793466) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1053962173398212802) (lf 864783492532666408) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315693605) (lf 122606955462698) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 3326257) (lf 1044950569250865208) (lf 2885787659)) (node (lf 7046766601) (lf 7084252365015470014480) (lf 7046766601) (lf 7046766601)) (node (lf 131955422773392) (lf 9150449853951027707962) (lf 131955422773392) (lf 131955422773392)) (node (lf 16040943819) (lf 1044957723190165586) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570256915) (lf 3375457) (lf 9003074078436385194076) (lf 5570256915)) (node (lf 12685041829) (lf 756688305382555672) (lf 12685041829) (lf 12685041829)) (node (lf 14430134471) (lf 136354475212896) (lf 14430134471) (lf 14430134471)) (node (lf 9224480056519836713138) (lf 8117306059743079727116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 981891930814890000) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 8264898035527627112476) (lf 8389107741) (lf 8389107741)) (node (lf 121510733455517) (lf 1004423672310235144) (lf 121510733455517) (lf 121510733455517)) (node (lf 8255135803) (lf 846758097833099284) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 11074084997) (lf 9482761497348356702400) (lf 891803990382542886) (lf 11074084997)) (node (lf 12953329817) (lf 16107462768) (lf 12953329817) (lf 12953329817)) (node (lf 59928820162629) (lf 927833887450169384) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449944167) (lf 1004417078058942514) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932933) (lf 3375425) (lf 8560181066288524214332) (lf 42333143932933)) (node (lf 1053944578863022218) (lf 8855274904083629555728) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361361107) (lf 9150666026733141884986) (lf 133605361361107) (lf 133605361361107)) (node (lf 138554573168874) (lf 8707493781512778776584) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10182981046451145187346) (lf 3309929) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1499191) (lf 8043618169236979400728) (lf 1499191) (lf 1499191)) (node (lf 136354475983060) (lf 1080981565829988428) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980582645) (lf 1062926485121597452) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129237069837) (lf 954870333587488792) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362575929) (lf 9297996768450533867548) (lf 4362575929) (lf 4362575929)) (node (lf 778319) (lf 1044957718492545036) (lf 778319) (lf 778319)) (node (lf 70926889558077) (lf 8707745989688981749780) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 4764917767) (lf 3326221) (lf 8117414162626811232298) (lf 4764917767)) (node (lf 11342749829) (lf 981897981551394894) (lf 11342749829) (lf 11342749829)) (node (lf 43435743043599) (lf 9150666016837537234984) (lf 43435743043599) (lf 43435743043599)) (node (lf 66527500754985) (lf 1004411581171810364) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187983) (lf 3244363) (lf 9003074060844199149628) (lf 1187983)) (node (lf 7315169293) (lf 136349106503696) (lf 7315169293) (lf 7315169293)) (node (lf 46734814781461) (lf 1116998268757835840) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584194665) (lf 7231889363602151653384) (lf 7584194665) (lf 7584194665))) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 131951596797976) (lf 31339772715033) (lf 31339772715033)) (node (lf 120410684874907) (lf 8265123246295321624660) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130775) (lf 8707745985290935238668) (lf 16712130775) (lf 16712130775))) (node (node (lf 121508719730843) (lf 1008913529384468508) (lf 121508719730843) (lf 121508719730843)) (node (lf 1728707) (lf 1080949679992700956) (lf 1728707) (lf 1728707)) (node (lf 15101206689) (lf 1044957719029415956) (lf 15101206689) (lf 15101206689)) (node (lf 141304224522429) (lf 8707610890496253411364) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 155659) (lf 2056439) (lf 7305757420083579682852) (lf 155659)) (node (lf 516119) (lf 954870335600754742) (lf 516119) (lf 516119)) (node (lf 1035941177349128326) (lf 819747496258879528) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925283) (lf 122606687027238) (lf 1925283) (lf 1925283))) (node (node (lf 92918464454791) (lf 3522847) (lf 909835981346619448) (lf 92918464454791)) (node (lf 7046766631) (lf 1117015865977405536) (lf 7046766631) (lf 7046766631)) (node (lf 53331750395921) (lf 1080963973643862070) (lf 53331750395921) (lf 53331750395921)) (node (lf 1117024664621465768) (lf 1099000917913403462) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 720655664502898824) (lf 3408215) (lf 8117513259410799607882) (lf 720655664502898824)) (node (lf 1369155863667081232) (lf 85772107743256) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 16443416725) (lf 16912449612) (lf 16443416725) (lf 16443416725)) (node (lf 7986896979) (lf 8559955859918876213260) (lf 7986896979) (lf 7986896979))) (node (node (lf 10330428900450345598996) (lf 1597475) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126003273486385306) (lf 8855446045267516456984) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 68725987057741) (lf 122609640030271) (lf 68725987057741) (lf 68725987057741)) (node (lf 16712130793) (lf 6272631656766815633428) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 872488965) (lf 8657969217) (lf 8707755005684329529380) (lf 872488965)) (node (lf 4362346525) (lf 13087801408) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 8043645199630836695080) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906709733) (lf 1004413778987139114) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3326259) (lf 1062977062656868408) (lf 9597722763)) (node (lf 128104447402121) (lf 7084306408210998558736) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728595) (lf 123157785346106) (lf 1728595) (lf 1728595)) (node (lf 1941613) (lf 1062972122370768988) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3490145) (lf 12013707411) (lf 12013707411)) (node (lf 16443138213) (lf 9297915701458217795608) (lf 16443138213) (lf 16443138213)) (node (lf 16577650839) (lf 138555109113976) (lf 16577650839) (lf 16577650839)) (node (lf 68727597867093) (lf 6936723446222775697420) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107389979) (lf 1080943082922860560) (lf 6107389979) (lf 6107389979)) (node (lf 12685107357) (lf 6863008536317934354460) (lf 12685107357) (lf 12685107357)) (node (lf 139103322218653) (lf 1004392886252634124) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980598971) (lf 1098959680723943444) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 8560136018197622521894) (lf 13221601413)) (node (lf 15101075617) (lf 113262784528460) (lf 15101075617) (lf 15101075617)) (node (lf 59928820162573) (lf 1116985074618302504) (lf 59928820162573) (lf 59928820162573)) (node (lf 6912794663) (lf 1062972119552196658) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720901) (lf 3522881) (lf 8560199080687033729084) (lf 86321394720901)) (node (lf 892971) (lf 7822284257551779889168) (lf 892971) (lf 892971)) (node (lf 133605092909203) (lf 113262583201856) (lf 133605092909203) (lf 133605092909203)) (node (lf 7584211023) (lf 9002677715489687502856) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321931657363) (lf 3408241) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730988573316399126) (lf 105563317338136) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136354475983000) (lf 1135026961187029068) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980549861) (lf 7674692288364302270476) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237020685) (lf 1008913529116033048) (lf 51129237020685) (lf 51129237020685)) (node (lf 17181450428) (lf 9150449837458353291292) (lf 17181450428) (lf 17181450428)) (node (lf 1827023) (lf 1004393986301149204) (lf 1827023) (lf 1827023)) (node (lf 68726792364093) (lf 8707773011286746021908) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11208302727) (lf 3277077) (lf 8707755008982864412714) (lf 11208302727)) (node (lf 1368103) (lf 963886881576763476) (lf 1368103) (lf 1368103)) (node (lf 114912858300615) (lf 8043618185729653817398) (lf 114912858300615) (lf 114912858300615)) (node (lf 108807751488355205487820840) (lf 1044957721713770556) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1695887) (lf 3391821) (lf 8117477227315245695044) (lf 1695887)) (node (lf 16040419471) (lf 1080943082922934288) (lf 16040419471) (lf 16040419471)) (node (lf 64327672045589) (lf 8855392024062220468288) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192107241) (lf 1062924286098341896) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691175955) (lf 3219847) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023593) (lf 954846689524023320) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029609626) (lf 8265123247394833252438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781943) (lf 7674755338759085572108) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682637) (lf 878301994170105896) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953868503918561476612) (lf 8855364982673246896156) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 876647) (lf 1004396186398179364) (lf 876647) (lf 876647)) (node (lf 139104127525053) (lf 7305676355290286866468) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1204357) (lf 2023647) (lf 8117414159328276348964) (lf 1204357)) (node (lf 1319055) (lf 1080971125167358006) (lf 1319055) (lf 1319055)) (node (lf 50033081294923) (lf 7084387486198430908456) (lf 50033081294923) (lf 50033081294923)) (node (lf 8929278100447367282850) (lf 1004413778718703654) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92919001325701) (lf 3260709) (lf 936859778536783928) (lf 92919001325701)) (node (lf 3825541157) (lf 1135043458626453624) (lf 3825541157) (lf 3825541157)) (node (lf 12396716473473078771728) (lf 8265123229802647207990) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7315742763) (lf 1044957722653294666) (lf 7315742763) (lf 7315742763))) (node (node (lf 936836693155233928) (lf 3359067) (lf 9003002010946742485066) (lf 936836693155233928)) (node (lf 12550856883) (lf 8264843990133075312664) (lf 12550856883) (lf 12550856883)) (node (lf 134704470204565) (lf 131955220676686) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846332147) (lf 6272631652368769122316) (lf 16846332147) (lf 16846332147))) (node (node (lf 84122774184073) (lf 878301992559493136) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222026781) (lf 9298239960631389061144) (lf 35738222026781) (lf 35738222026781)) (node (lf 51132995575837) (lf 1004393985495842824) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249018089) (lf 7748371182666264117268) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1409392645) (lf 17249050849) (lf 8707800041680603316260) (lf 1409392645)) (node (lf 6509830169) (lf 1080971125838446656) (lf 6509830169) (lf 6509830169)) (node (lf 44535388921869) (lf 9298023796645367906344) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443613413) (lf 1044957720505810986) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3522871) (lf 7674728343549600366652) (lf 11476787339)) (node (lf 1044928033423917192) (lf 8264898028930557345808) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 63228026216531) (lf 1116994970222952506) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584194637) (lf 1062977070374420584) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013756563) (lf 3195235) (lf 12013756563) (lf 12013756563)) (node (lf 16443220117) (lf 8043600154838469885976) (lf 16443220117) (lf 16443220117)) (node (lf 14430150809) (lf 1080977167783411788) (lf 14430150809) (lf 14430150809)) (node (lf 13724936101522781798484) (lf 6936741460621285212172) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14698127515) (lf 878287699444989976) (lf 14698127515) (lf 14698127515)) (node (lf 16980123837) (lf 7822239228152575868956) (lf 16980123837) (lf 16980123837)) (node (lf 9298167940976811344028) (lf 122604942196748) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16846250171) (lf 7748479269057321205780) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 846770192461004842) (lf 7231862348606289805445)) (node (lf 352291) (lf 119859854393420) (lf 352291) (lf 352291)) (node (lf 59929625468941) (lf 8855392010868080934952) (lf 59929625468941) (lf 59929625468941)) (node (lf 15638257831) (lf 122608834625592) (lf 15638257831) (lf 15638257831))) (node (node (lf 85771571798154) (lf 3227973) (lf 8707800054874742849596) (lf 85771571798154)) (node (lf 499749) (lf 8855301925681393827856) (lf 499749) (lf 499749)) (node (lf 8929188018558074372242) (lf 123158187999296) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194319) (lf 6936714436824497684488) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321931657349) (lf 3195253) (lf 86321931657349) (lf 86321931657349)) (node (lf 100617260679318) (lf 8855301930079440338968) (lf 100617260679318) (lf 100617260679318)) (node (lf 51133398278171) (lf 1117024657037197388) (lf 51133398278171) (lf 51133398278171)) (node (lf 2023543) (lf 8707709956493916209164) (lf 2023543) (lf 2023543))) (node (node (lf 85837127537679366701088780) (lf 878301993364799516) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 123155772080156) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450695248) (lf 846758098034458644) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 114852675792889672121417788) (lf 8117513229723985657876) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208417415) (lf 3424537) (lf 9003074050948594499626) (lf 11208417415)) (node (lf 12282306727) (lf 1117009268907638868) (lf 12282306727) (lf 12282306727)) (node (lf 8191291231262545068174) (lf 864791189114060854) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13282196226605860028456) (lf 1004413780731969604) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1140957193) (lf 3490127) (lf 9002947964452679057476) (lf 1140957193)) (node (lf 15973269646) (lf 9150539902853831098384) (lf 15973269646) (lf 15973269646)) (node (lf 16443416787) (lf 8855419045659984740416) (lf 16443416787) (lf 16443416787)) (node (lf 132507057856721) (lf 8707709954294892953608) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893319) (lf 3441021) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 1116976278525280280) (lf 1531963) (lf 1531963)) (node (lf 53332555817037) (lf 9298239996915272777818) (lf 53332555817037) (lf 53332555817037)) (node (lf 66528440393833) (lf 9002920912068589207564) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 121508719730837) (lf 13087604776) (lf 121508719730837) (lf 121508719730837)) (node (lf 125358554259650) (lf 9298122869240100470812) (lf 125358554259650) (lf 125358554259650)) (node (lf 106994141370981130044981282) (lf 846766896274964516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513899808129212) (lf 8707628904894762926116) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1204359) (lf 8658067577) (lf 7453367401470543560740) (lf 1204359)) (node (lf 1826971) (lf 927848738104918074) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 8855274917277769089064) (lf 50033081278475) (lf 50033081278475)) (node (lf 7047258181) (lf 1044957720237375526) (lf 7047258181) (lf 7047258181))) (node (node (lf 756683911430455428) (lf 3211559) (lf 1062960569982206008) (lf 756683911430455428)) (node (lf 57728185999397) (lf 83572547584016) (lf 57728185999397) (lf 57728185999397)) (node (lf 132505178595473) (lf 9150666024534118629430) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040960235) (lf 1004423677142073424) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422724115) (lf 3490139) (lf 9003074071839315427408) (lf 3422724115)) (node (lf 16308986035) (lf 6715371531134182948888) (lf 16308986035) (lf 16308986035)) (node (lf 47834326425623) (lf 131955757547606) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880243) (lf 7305649320498383061004) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805780629) (lf 13087408144) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860061) (lf 92369446043676) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890978005) (lf 1004410478170505224) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615707) (lf 8117333085738890510356) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4630683653) (lf 17249018049) (lf 8707854084876131860516) (lf 4630683653)) (node (lf 10805813393) (lf 14228676692) (lf 10805813393) (lf 10805813393)) (node (lf 59929625469003) (lf 123156577386536) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443547813) (lf 1004406082942500914) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 3440955) (lf 8707746011679214305340) (lf 1155085)) (node (lf 1400875) (lf 7084369458605781860368) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 9298140900131284402234) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104396091621) (lf 6051162634893771505672) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1220629) (lf 3342691) (lf 1220629) (lf 1220629)) (node (lf 134153036513428) (lf 9297978751853001097240) (lf 134153036513428) (lf 134153036513428)) (node (lf 16711950549) (lf 1008922871206674508) (lf 16711950549) (lf 16711950549)) (node (lf 139104664576213) (lf 882782497342423052) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698111115) (lf 13087473688) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 9297978754052024352796) (lf 532543) (lf 532543)) (node (lf 1826911) (lf 1004413776973873164) (lf 1826911) (lf 1826911)) (node (lf 68727732084829) (lf 9002857866071852417044) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 2617319431) (lf 3227913) (lf 7231970447087142141994) (lf 2617319431)) (node (lf 1400995) (lf 138546787221539) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 8855419032465845207080) (lf 1695823) (lf 1695823)) (node (lf 16577781927) (lf 127558314950712) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301739535) (lf 3162439) (lf 8560280145480326545468) (lf 5301739535)) (node (lf 892989) (lf 113259361976336) (lf 892989) (lf 892989)) (node (lf 51132995625029) (lf 954868679756578880) (lf 51132995625029) (lf 51132995625029)) (node (lf 1958095) (lf 6936723444023752441864) (lf 1958095) (lf 1958095))) (node (node (lf 14295441557) (lf 3252619) (lf 14295441557) (lf 14295441557)) (node (lf 1107986125593821334) (lf 113259898847256) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608357357895706) (lf 8855446074954330406990) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147447) (lf 7674728317161321299980) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736230924) (lf 927848736091652124) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 927827290380402716) (lf 680003) (lf 680003)) (node (lf 12987084341976450596896) (lf 1004413777510744084) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 139105067180221) (lf 8707908119275567382548) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1122313) (lf 3391773) (lf 891820483057057848) (lf 1122313)) (node (lf 15503646887) (lf 1080981571400237142) (lf 15503646887) (lf 15503646887)) (node (lf 1712209) (lf 9298023804341949300790) (lf 1712209) (lf 1712209)) (node (lf 136905372803301) (lf 1044957722250641476) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 82209907356971112272592904) (lf 3293521) (lf 8707908145663846449220) (lf 82209907356971112272592904)) (node (lf 925737) (lf 9150593946049359642640) (lf 925737) (lf 925737)) (node (lf 121510330785941) (lf 9150666030031676768320) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153054011731837160) (lf 8707800026287440527368) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429642899) (lf 3383707) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 9298086838244058185752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 9298276029010826690656) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528306077753) (lf 8707800028486463782924) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8117414157133615939732) (lf 981891932425502760) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1026937276495052932) (lf 9298140883638609985564) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876163) (lf 1004413778584485924) (lf 1876163) (lf 1876163)) (node (lf 1007735) (lf 846766893926121508) (lf 1007735) (lf 1007735)))))))
set_option maxRecDepth 524288 in
private def p36026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cd61b68b34a49b2d3c63a83671849135e1f384d6a497039c8b8524984b6011c91285f901b5491e12d865723a2004c1405245845e0e5c0d481d8a48706fc0718226a48320a42e290230962245c48c897f12ea249c48785db0412148a91fc62f0d1922164688884a04706bc3d384b10ab93e5e12281a49f273e5c8118f9309c640922efc5c10bbd0ff602483fc99ef17342e485468dab195c34646d38daa1b4c30b4cf3925625964b3896498171704118858d0bb52c7e6798c0b16460d9458f4c0b86e20dac6054cf386e60da41b78b32985b30ac61684b1185d33be6778cf3096233da91ec6570d1148ee21d84551eed47c632091f0a4733f7487e84e7224530561ec803f029247cc1f944d78e4a135a596cc151659487690e8bcf072a2f1286ecdeb1d56139c7414fbf9f7e437427390c089af04ec26b5237a46e300c2c48be8a46f16342cb8d52a46b0f943568616a467181c0108280a463084c10d81a498fb011c037809a982b31f41b68363182931f661a836718f948be10c8223034948b602a83fe965b2cf4596836116b148ae9109224a45317342e4854aa44f0c9401582c1037a0e3a912c06f0501488e2e585cd09a5488632f865b10350c4e12c8312a43f08f40d2521d87360e84653521b87ce04c426b503b8f5e0e327cbd03b1f2e137c7cc503b89da139c81d521999ce2fa41cb8cb6a35720d48d5521787ce135a59acb3506c22d3a90ac64b00c219cc0439213928e218e4928862a4230f8c32a840e9edb3db47bb84611f0143a687490f308c243da1e8c247076e0f42907c6ad017a0b1a906c24107993cee79d8f37059e3d5a79dc2df05963cea89ec2dd2279482e30f8672a4131b7436d861687df0f641f7520795ba03045e85203908a0f52900d20124063d8c21d8f86a407480490184391ecd481630f83f2a40710fc900cf751ee611447ae51ff889a112421b90ee9d8703ec07e8ec29ab3352c6ac85791aa13c16771828f1e0947f6220843d21f547ee01d91f98c4a0fd246dc92511b521c64928870a3ef0dcc39a51f587b2114c0e79183234e47ce46e8873918a21ca8f8c05501b5451e3309146a3df18bc32b87a8a3db20e43fb51eb908a093c1e951e981ce04528f3c3b923cb20e41e951e3904a0f228f0c5c1105a12442ee51df84960f4a8eec3d9088e18941f851db8f5220cc40d51d987c6173c2e6841284db093413648a992da22a208cc6b50d6e3552089c119042e044a8ebd1d721ea18a488f51d78c46189487b51d58276136a1a5c3c30695474e42e88d4a3a318d406d51cf806a0fc28e6c6352397013406d51c9816a10a28e3c5cd0306471601581b1044d470e2e085dd03ae470649491bf92ea21fa3d4c7ab0f52185a8dec24b04db039c08b40db84b609b206bc0d7002a036a8ddc0b50855451e12e9146a37320fc1ea51b7a37243d48db90eaa37346e421e843b1efd46e688584551edd46de221843b1ebd11e62e780ef08f146d605a842ca3672334497c931125d46c6025812b005546be3d381af06f946b63db91ab8da6206a8d4c5cb0f72206a1fdc05307f50816073824b021d080e10182130409469e27891a5823e052a8d1c62104c9468632780690811467e042919d912621764b7885ca3371b6438151998212034a8cbc253112209928cac7af1035464e0fc80d8a32324344bf8874a31f212c469518d8bfe17e4207518b831205228c4c0d103c207a4113494b92be252a8c3c1ed020e0342429c85312b21cda8c2c771030a0d6a472c8e512da234a0cec027002a0fea0cbc19d032e089a8c1c629007e13c41fa51818dea1bbc40d517f89d204840a5517d846208442ed888712fe249a8bdc14b22f3225c437c94d10dd1e2e3c58791103545de0b6875d03261e1c8bac879126225a28b9c217042a0bdc40a835ca2e31b6417b516f878605ac3af834d0f0e22c44bf8960a2db45b416d82d91d8d45b675f82e11db9029605980d08147029400980a2a2d71a1c8b3c78f0f2e206a383c3e522cd1c06380880b0e0d459e35680bd08553e9e7d383351f5d04b6003800522cd04ae096812b044d457e454896d12a922768af889ca2d32f4c23cc6df08f11fee2e786df08f91fe63fc88070ff5459e3868312a2cb173c23c48e3924a238a46fc96d11c9212e42588dea2c7001c000864d04e5458646f915f92da2502440c88111e3254c478451787c2145a8aec17b044d241e429890680130024000915b8c96101a4a1c673109f213c4a148ab90a622aa8acc3e10a1a0fe28abc3e10c820fea44fc96f113d145e31e851691d70f8431983fa8a2f145c1fe485790ae23aa8aac50d22a70f841fe515192da22728a7c3e107f521a632686728d9724b44a98868830705fc0c1802a8d8f1b2c2fd86c6830306040be802aa29b05dc0ba802aa2971eb40db856ca2931c0c3178704a28f01ec1405145917625fc4b85143811e0254015514185b60b641648f3aa27f410c1708f2ca27b0b84166906aa2771bac37490aea27306cc0db842ca26f203440583e307ca11f289ad135213e11548405135888610f484551338c3a1dfc3985131900e06d41c6512fa26244bc684849115b944c66858d25091e2b92897c48d09063452896c80d00e601dc1134ec9809e0ffa75ed12d1d7a00bc0198f069d7b44b476480391d7944b60188037007a3afa895c23b0791) (ReplayFast.packedGroup 6 0x6a4982530b836206cc015530984de0aea983c1b9044d4c161cf92e4a60705ac0c953018496479297fc76b10354bf63d9838d0e3f1c7c40d52fb84824be642183d2a5ef19cc97ac84f11254bce40582f6a5e3215c44652ef8f5a16843fb52ed83520e5c0ed52eb8b26208c2ee52e990220e3a973c1a925cb1e841bf52e3908217a279cc2d91e714b8611d88310bbd45762e6915ca5bf210c38252dd855e069296dc157029e00aa96cc5050a8d4b5e13b835d044245c296ac93d12221492969c84523c54b4649785d6a4e7177c9398192a59f013c1fc52cd85e20bdc36d82c6a5970994964c89b11b94b1e04c8245257e4b1611081a4a5871e9c20b855ea5170f249458192a5831ee42b852bf81324af6122810ea577012c06943238f6606e41918390a5731acc410859b03561e7c20b87d7253e157a95bc91710f94ad68df8888a5671f5c4bdc88512f54ac60d787a706fd4abe0d7855ea55b059c113432186420d5a955c17906b94aa6411858f0d72481690285dca54f090c2d785e8a54b198420852a38356161c950c79f0abd4a7e4628978a53b08f40ad81fca53707043dc856ea53321ec4905297919a24bc2ef529581ce0bd2949d1c103b54a460739284a51f06a40ed528d83b647042ee528b90f22332944c6c924d14a1e0d5879f09621572942c6d905e94a0e36f82f4a503195c91252438caa1a32920c6c90dfd48ae48388d8a44f1e7c2ae52058fae47f64ac8928a3f7236c44651f990b2249a8fac24107a901ae035806d044d47be3178688a3c7091c1ea51cf842224fa8e1c62924c946ae05280d101d60bc28d3c6d905e5468e46189328c471f5431187d690ff08c443f519784c2489a8c4c629232d461e0259188a2fb17048be465b84ba196a8b7c75d2481456e12e922aa25708c48e145db9052176a811c36b22dd2b5e17d8ad6965b172c92149898b86408a4c3c44323f9261622a91fa930700d490247ab8f5646aa4bfcb1f165925d612e91ee92e70efc8f1496f87b247e24b6c3d9239d259e01f91f492bf210c381495387b6456a498c253234524960219186923f00fc8d345dd8b821772202c3db080910261ed8408869b0f0c1a6427584aa09d2139c25504e5108e1ee8422869f0f0c1a7426584a6099218ac259062923461df912a87930efc1e443f187b20fc21f6c3d907d90fd61ec83f4897b0f7c25e440787b6101a25dc3df0975157e2e1855e88d7171c235488b91a2222a467c8d1119d230e46888c2916f234445b48a391a2228a43dc8d110f508464988210910724c444148f7926223da462c931123d21e649888788023231400848a7918a229a44dc8c51135219e462886690cb231443248af918a22ba42ac92510a923fe49288fe92132494484495192a6254247ac95311e924464b3891092b325d44b9491992ea2462477c97511dd22f64ba88bc927725fc49d485992fe216248bc97f122d24364bf890c91e725fc47948bb92fe22ea458c97f116125364a689589247253449148b9929a22e247ec95f11f9239e4af88e6914b257c45248fb92de23ea49ac96d126921264b68848920725b44814805930a20124c0c989100925f64c08804927f261c402493d9306201249dc97d100917de49d85f6927324e42fb4937926e17da49ac9350bed223e49f85f6911b24f42fb4211911a0842445c88f0421221e445821090b3221c108401190b2004242ac855002121464288010909b213400848499092004293fc0530a26454a1bdc3c106f50df61e0837c86ff0f041bf455d8b861572290c5c50a41148e2e285228a4b1714292446d8b8e11b2210c3dd084110961ee8424897f0f7c25f527d8b82176a2ebc5c10bad17662e085d887ff0f841ff524d84764932924c2ab2491491e156924687fb0f841fe4c7d855631f2901c24f2405489612e92249d930f84764522d87c248b291ac25f2469478611c91e0a4f7092c8f451c987ca47228eac72523a946d61f291b4a3070f648c1518d80e246328d7c3c1235d46ee1f291baa3430f6c8d043fb87c20fea93cc04f229d45563199154a29716a48a5515980a6456223ec5cf08f915a62e5856887f30f841fc43f787c20fda217c3e5085d10a61f28428884f0f9421344778b9e11da23ac5cf08e911ee2e7847a89a70f9c269428184ba0a02163c25f058d136e1f384da89ab0f9c26a441187c61042298c5cd0a610c961308324881f0f8c207440b87c6102a206c3e3081910ae1f2842a885b0f9421644d987ce13622b8c5cb0ae115b62e5856c8ad7172c2b5456f8b9615ba89cc3e5227117a62e485e888270f8c20952338c76472a911c3e72445483e12f920e8c2b185491951e78482479a475c04f11d5145e0298516a4ef1b64382487f8b82176c494897510fe0f040d4917d03b6037405f810ea4eb063c939c92b10ef259c43b465b8502196c17a488991120842938c03f07e549be0a5926da3e60fca935c1211829244e49889129167259c45952698db21bfa933c245022d499639a926387e6236c4ad5261823e305292fc24107a5497612383d2a4b721c44ad43ff8c720ffa92cc6bd0d7e185a209c07b0cc2104a92bc0ed01d600aa92ac58d0462207489681a703ae470460543f387b20fca929c01b0bfe036a928c769249f05e41ad524d8b8220c42ed4ad785fa0bfc56b4b35a49a2cd459283631819)) (q (ReplayFast.packedGroup 6 0x2e3a585cb0b169a45a45b5c48717b12d361188b431a46164c93e8927125222ec4ac8cac968708c40d5857b163b4a4c93e4b0b963a08dc60185df124e24a445d91bf12b22d0c5a68c9b161631ca5a6c59325ce076c0d58c6e96872efc5dc8af317752c7658e8b0f0462164c9758927125222ec8df92e703b606ac5a34b1d971a2c745a68b0b84624d72422d37101ce092c93d820508fe01fc9b7884526724afc1ea9203079a2074403880b101a20fc4218393076a0ea417b924904de0abc5a58b0b1a522dac6018c8a961711fc5a18bd7257e01fc23f8b0b0f422c3c23f823718064aa45da4b0b975e300c5854b43a57e01fc5fe8caf18da2d0c601c36b21552ff695f82bf0f424b9c45f88bb10ee25c45fe859317892ff63eb87d527021dfc9cc4bc580fe15cc2c38bc5170e325c115836b26052f169078095011e097c65e856f07ce306405c914296970afc5a58cc31af635fc60187a125ce1ad445d897126ed2d2e5e28b4b16362e545cc87a10462164c9c94bc5a41e025404782bf04be01fc11b8bc5181232846658a9702d606a42ef892b124e21dc45d818d06fe050c9b08d6d197a4d1426482c522852f1611b8c71178a30143d086b50bbe481449385730af222ec5fe837f034e15ba638c2370b264bac4958927125221dc45988bb12b24b9c6638c710d6a4e3c0b5818d240a1ca409f87ff06820c441a74c6391764b9a5a2c36b02d61d7c1a648458496039c102936f24f64dc49c288091016203441f8843108a0bdc5a283cd0752318a9ccc2e105b63ca29c0c2e105b63c629adcf4705b24022631cc630d8e483c347806f27020b1c301828126b6086c1ad8327023234949ca866b187d4e5682082d91f154d6e113818526b6128a9c0c06f002a02e411380a1094605e48a3847c823304646be86b91aa1318e63182ff1af532f6907825f0ae202e40dd82c70c1a00aa656ccad196232f49c08bd8995b1ad457987d70f4232b29c9c6b524094e3e35a87d8a7070614298537b8af22c72972c79f24094b4611b8192a26f1d743c150ab82d64dea65ad201130e43bc22a9114983304e409a8226968b0814073938510160bdc0378845108620fc403881d04964dbc93d9371226e4e5c1da83a9241e2d14251847d0cc214dc2084b45a41e0e4c34780e705ee01bc15f847f272609fc6648b45215615cc60c92d11181306623f868f19922d1465a8c19040e08c458592e516394df63d092a8996b11fc3478cc9168a08dc60c4cb3983e31a49738ba8983311fc251847d082213048c285710622069c1bd8cb3196a32c465485dd125a2544359920510021bb43358c18a15715a4603c4c10a9d2d162dc8b45046e4e0c60385df124e22ec7a2cf4517ff163c2c8857717fd3d169c482ff1ab1301e11b86c70bba249c45d8c0727120dcc85582e11e89301e603937d2401332602480a0980f1ae435b8d77180e3324064935ca70306a41bf4b458d8e4e545a29381271e1adc5cb53819f0e449485582a527012d169ca8b1127322d129c9d20f228e4e4a9cccb7904621e849c79204a71b0b8481f53838d8e4e0c5f48d5b0b264e329cbc24b07994d1690782c7004602e459693450ae14e569ca858f0b262c429cacb790b222c729c9c47d09454e460b181faa71f1ae435a8b74a71b355c65b8b771ab61ad43d0839d046e481289bc24b01ce4dbc89b920f27170ea41e65137a4f60814073938510160bdc0378845108620fc406824b26de097c2a384a30aa205ec23e91370126089c8a3918501720c64015538998a2306c9738ba0a70b092c1ea5383a4024e0c9c2938785fe2eaa9c2c0c924014e0e0648c04a7030324583537f802a0074050537d930e44529bdc82924e708dc9394cbd8f421e7c65e537981ce092c9b793711afe0ea466187a1076a300c0d48393057e0dfc9ba88bb1af625c435a882126ef4d343eb537584964dce42183d4a6e30edc980536f85ea4db640583d4a6d7004c00e80d8a6d31a043805367836a089a9b2c1b5071d4d863d387a11af1358e40387b30f6e452430b4d61973215e45c54af3905a1ad43cf85790fad12469b08d7a8917122c6bd8b030912358a245caf30922122c6b04af395fe121c579447b8dbe03bc23d534182e64d020f5c1eb02554c9e99383f0a6c712042478adea6bf4d7c9b0cd570902358a9afc48d1a194d760d487a70af60dfc348d33503b51a3e34785f90d214d6e208847ca6b303b413e82f6a6af010c06853558b8205b48fc85dea6a7017c13a53438dbe4d0a9a8c6ab058d4d3e3cf87d6a69b4d34601859b1aa54d362c9858f17d14d2e022809ca69349f48fe87d4a40b208c9025347a4ae0bda2b5c3e707ca15aa9a2c4c1030d4d0e07782f6a6831d841a5533f88f2483c94148f9911623e299ec1bb044d4cee42285e8a6730f54404880b26554cde4bd81daa66b220c46052b383521e8495981da910f21dc44353338c3e0fc2998c1ab0ab94cbe10e856ea65b213c49b532984ee0bcc178881526514bc69788424a65709dc17b932984420d72941c0ef25054c9e3399325909e2352991c07f04de198c15d52e384864b8a990c04f07fd4c7e035809aa63b47f493e531b843a045a98cc04907f1075e0a181d6a62f24644945315a5920fca953c837254d4c4e42191dea62306c40d99142a61f0334986c0cf238d21464558850a60b) (ReplayFast.packedGroup 6 0x1842044cc78c7a0ff2661c03d029245e41324cbb8c96482a65cc527243532ce31e850b07f932be4a68896995b01248a74ca18e1a1cd264dc63307f9325e1e087a1127531ce45888c698df18142078c6e98e3097c12e82f298df133c2984c6d9086478a631c4b1082e15f48874c5b90761a1437f471f8e461c7a629c7a10fad30462f084a49813030c11681da980b18f493c4bd79082093425085e88e9b1cfc3a69208977f09ec30b4bb58d4a1b025d5c9070bed14963ae816d0a492e9612383cc972f00cc14e862b1693021c8ce82649653474c1f74b2183821ee42b64b1990464d220d8c1b303620236049808d00550df60d487a106f92c2e127933a960f208c2bc85dc917b15dc20b8481221121fe3b081730699211612591b883ab092c07381d526dd20862c981da8ef705b43ae852283ab1dec0ea937526e2480c08c477b83aa092c8dc937501ce21140598bd71616097c3bd83d524060f344048c61151a0ea416386030bf61a9463991cb247a2c1a3ced01b05323bda3bdc1d5049646e49ba80e7108a02cc5eb82ed16160afc12f93710f3a0f5490183cd101220341c983b507524de416386030bf618343528c73239648f4637887f26b22c1c60e877b18c91e763ce88bd10422c623bdc7a1078220845d38c1118a64b9c3af877a9633075412591b926ea039c42280b317ae2c2c12f80bf07aa480c1e68809076a0ea49bc82c70c0617ec3068c73239648f458c8ba7183a08ac401859b18952c661b98bae917b0754585937124060bfc632479d85fe0754585920316511dee45e85c7192d075612591b90f3a4dd4073884501662f5c585825f017e4dc41ea83cd101220341da83a9058e180c3068c73237a11fc3bd81d5164221fc58c8bad0d6a2ea2590cb2f0d6a2caa58cd12d034e004c40e8b4d027e057c92a912b0b26316a0eac77b108a097c0598b0b0496039c5eb83d510120f341d482c70c06183463991bd08fe46e49ba85fb247a472c1da8393101a20743ce82ed057e02fc9b88baf163221fc0099359225a2d340d3813f164208c40ea91c10bbd2c8659086b518120da45df4b21980a0da45dd4b1996921ad45908b1896930bfc5cb4b2184624bac35a892718c62d223bdc84504be02cc585824b01ce2f5c1ea8809079a0ea416386030c1a31cc8dc93750bf648f48e586a50ef62c1e5d58bae8ef71dec118824b079a0ea41ea881d23721e745858845017e4dc45838b2f16422e8e2c98802960f211412f80b31616092c0738bd707aa20241e683a9058e180c3068c73076a20345da887e929f18b41f9487f96962ee4140477b908a097c0598b0b0496039c5eb83d510120f341d482c70c06183463991b926ea17ec91e91cb0d4a483c1da8393100e20743ce85c1057e4dc4636887f17562eb45cd8ba9160e0f043d08ba5129e31bc6388ba30ef6325e367897c98e7010c0378bfd244931c612583cd076a2c2c9ba8ba907aa20748de847f18de1bb43678ba298df0ea490783b50496039c42280b317ae0bb4585847d01b2451c0258bb982f206925d2c7a1117a25641bf87d715e6069c2b9856f174921fe857900905362e7a348c1a9073e1a42401c39f25651e769ba879d10fe08dc4228b0b057e02fc5fb8c6f18da0e9c40182ff177131be125938a98db4e1c6024c218af23532348c69125cd2ee66028cc70b264b9c0d4869097570a9414b90409007208c6108bab18ce164c35a92b28f3b21fc41182370496039c42280b317ae0bb458582bf04be4dc43ba8bf726ea0f541e6880907260ea490782c70d26180c2fd860d0d4a472c91e8bb926b22ff40168043009e46f423f85df124e24a449688bb12b225443ce8373271232cc2c786b3240a1f64400877f0dd91e7641185df1252256449388bb175e4e24659858f0d66200c84f908b201248143ec86690cca0f748c482530f3a24d25d7cbaf054e0a648034baf9dda0a6c76a48039046163c24686b324fa24ac496896512a21e1c40186ec90ff2ebc43f8bf7876a483245bc5df168a22dc4994baf849620741ea487f846e174412580e7108a02cc5eb82ed04de2c2c15f825f017e4dc45d791b926b20f541e68809100e203442183930752483c16385fb0c1a472c5a58bfd008646f423f8c6d06b646141a0816704361ca42ef892b124e259445d8c6f18e62fdc43f85730ade3d125fbcbad18e22fda639cc23197631c61b9913698df30246ad8ccb0b2221fa636c393046e0c441a88227034e177c4938929117646fc1bd8cb9178e16440ed4bfd830200ac18c835a97af0bdc40583d3178b0ea49664baf96162114059825f01ce092c5e283d3100e202c17b8615175e46f4021806f244a00ac30182c703720c741c64baf84962f141e9883f26e211fc5d74bc59616211405980e707524b34163860317730a045dac01301b12ebe69782370bbe24ac4598b4519152d2e059825f23612c2e12583d5079a211442183b501ce202c17b827b07522c2c406880716952d368a681a4969702cc16385fb01b201348b582bc9617092c1ea880701ce202c17b8279108a010c1e683a9101a02cc163860d04be450c60c8cbd02124cfc99c9249013209bc1da8393108620fc40e9203017e4dc45858b4b26be4de2585c09900fe483c15f8b0b195e34a43d08bd703524b9c45f88c1117621dc4418971178a1f5c0ed86b50456))) (q (q (ReplayFast.packedGroup 6 0x2c4458a841716252e162e485cd17071dd42a74b738b9a172ca284b5388a60fd25a3c149167f496c39b4b379d5a203459b8b3f10261fd41dd8b470b962d4c58a859116e12d4e2bd857716212d1e2e485cb162e2e1c2c28b72967f3ab42e48b3f168e2e4c2c18b72968f15e42bb8b78967f3ab42e485cb170e2e342c78b70966f3ab42e485cb166e2cfc9bd8b47170e164c5c64b478af6161c5c94b3f8b9217343a88b3e966f397c7568813044620342e485cd0432087c40b8b371cde0f4c0ff816306620d6c1c68b39167f1d1c2a54b398b962ce45a98b4707322e3259bc2230b92205c2e583bb06560ed41ad8b39170e2cdc5a98b8d06ca162c5c5874b17012ce62e485cb167e2e4c5aa8b390afe0d945c1874b17212cfe2bc857516b62cfc5c283650e96358271bc5cb0b9e472438394451b8e38dc16a8eb6a8d7204c406927f03ee145c31c87f29a2747cc0a24d059a2617346825467a8d21bfa689d4670b9e17346895467a8ce3a5c2e685cb082e3472a34c225043218e46569279021d519e2e585cf084e10a4a3185fb002a453c73f54658a2e39faa31c5cb0b9e4724a228dc708aa3adaa30c4f109ce3ae4a2c8ea6a8bf17342e587090e16370ca2ec13109b551564a68944a89f17342e5811b0242047c6e18db50e4a136aa25c7e90b6550f62e685cb28a94e466e3943d1b72204c4068219043e205ca258041006a00fc6d78d911b5a068419c832d1b6e0f4c6e58799071a1dfc91493912439512e6e3944f287a36e430f8db728960fcc46e88d510e6226c427826510d236bc3ba877f1b960ce41978dad1b6a047c60a814b0312074491485071b89512e6e3861f101a205c26e945b1b5a512c91487750f3221a419c89491b5e226c132544ba8b636b426e85cd0b96512c6d7833902a2372c26a84e51b85516e26e84f109ce372c6e194598e32488aa25c4dd0b9a098c132889910c6512c6d6833b09ce135c6e1545783f616d2a2ac13109a9514e6e18db528a30f9c8ea543da87a513e1528db6a88f07dc2db543da88e187ca28944f28795146a23861f07e2513e46e88d51136213c4348db70efe372c19a82651b5d513646a884f11ba2194325806127395126a248dbca89717342e78189034236449d580871b7a017ca24c4131b61511e020803f1b5e0ccc6d6543da88a50f46e2944109ba14241f9803f1b5951162e585cf28871a8c21354418b92172c3f785b2a87f01c420648698c3e17342e78cbb1b7a104c4348db0a87b10e42298dbe97eb2fd42bc8bf0825b18a44aa895b1152236c09683f28e231c443d08314a877097412d82b4a54b01ec9525439876240ea5b5cb6b17a54dee58a937b162d465641a9194a86f4c9433853c798324f1a9c7c2a7271d50d60348272a7d702a422093eaa86702a409081cf088215540a5886b11be240c21285f3097d24266628909115950c625e800d081150ae2578573285550be0e6917ea85b1eb42b4542b8ad215542208d3ca8531a9436454278d4a1b12a12c6a30855508e356842ca8431784251541f889e2bbaa0ec551282e20ec40d541b8016101aa0cc5b3036e16f2a0bc5510ece1522a0ac377058d504e41b8550a8230a849c3540f854224c2a06c64b00c2101aa05c64b0ce550260c485489217242ca03c873029150163a787f2817702ec05e838ea7071dc49c1489f913e224aa01c39f0e6d500665f8782a7ff0c4c4548890998b04a438984be997f233c4b54bc7997e33142bd8bc681570c54457888e80c7498c39b401184aa02ac0318010a7fb062c60a53fb8f321dfc90e53f98046005c06a4b4980be0a1c5a453f7804603629fac7ef0d914fce3bf8734a7e313c41f95299a532064a9f7c4e707e54fb61e38c32a7d7155421253e980460c929f3c64b27c54f9604292130ce14f8e3758670a7c3192c33853df80de4ee29eec12102914e7e9cf8264a7b707cc06c53d998ea4f5e1b58cdaa7ab1e5434353d38bc207fa9e8d1d307e54f3e3ba8734a79b1bdc36253cb806a0fcc8e98084a793010498a53c789ee485a9e2c18918292386471888c90a7214c47053c3855200d446e88d510ca213c043836b24154f0630186c0a77f213c90553bd8ce24eee37086c4a77301140d0809ca76f05b489b93b5a2ea063a9d9c6e10ce14ec635191baa75f18dc3f48754a75b180c364526189e249829d3c041274e09929d5c061010d4ea601e818b053a2d229d3c893109e32ea98ad31504c94e9601a939aa74701840c58086a72700fc1f9939311a94e8646d83f2a73f226446d83f0a73b02141828670a73724c432588932727213c9c7c6e70ce14e2e44d8930a713244c49f5387806624c29bcc69712694dde009914ea6df1a742115363802e454a9b0c55517c54d762308aeaa5ef188497b893095372a6c1b28a9c9adb047c6b64d15a6c634542428ae2a69300f40c58d6ca68b1a8c8da533b89ba454a981c63324fd4ace2378706a52715848da525580e210428fbc0ad0d3a10928d8c63d236146260279188a3631444764519d8c6632b28aac05322a94626317914ea2f333fc1b58c7aa2d3127c08b512d80aa42ae32091529dab1c3408f8ed5062622b4454887112aa05241b887349dab0d941b18ed49e8b1c3408f8f45062622b4454887112aa427e8fb81489e8b0d9c1b48ed58292496c39a4d6d829245e44984d2f8c96) (ReplayFast.packedGroup 6 0x17242e688170bdb1e642a7455d8b9645fc39b81c5166d004638688730c520f6448f811f0e6e1cd411581ab0e220c5418985870aba0e7c0b5891b124222cc461888b168a004497341458a1248a2001ce371d2e17b434a89671cfe10ec0a28ead1cde3a9c2aa84df0006239c75c870b097e003c002842511ca25ba473ce6f1d4e05147568e371d2e15544b38e7f09be17b40018cc51c9a2e4c1988de6800710ec34a8905120e239c46c8425000625ba5c9c9671cfe05147568e6f1d4e137c71b8e970bda10ec01f8121172539be0a28ead0bda38dc74b89671cfe10ec2e685cb07ce47547268d691bce00fc276811f17272e4c4b74d6989f250f20a2cd6911ba21cc4b38e7f1cde379c01f814509ba4f72737c5090289371e03891d89ad3051426e85ed12ce39fc71b8e97087625bc01f85091bcd341602f8848828b17b471b8e9712ce39fc21d86af1a0a204c40685c90b9616cc2da81c51ad2371c0fa81f91bce1fcc01f946128b225bc69e8ea711ba12e443981449ad30b842f649678bda1abc4b38e6f1ad2496c1708dc6a4b7204c40685c90b9616cc2da81f90fe53ade3cc8cf69ad339bc59f8ea712ce3ae42f686af1c6e3a5c409880d0b963ab43f884e10aaa1f246b44e6f967e3a9c4b38eb91c6e3a5c2f686af102620342e585051d5a1fc421f85550f92353a59fc4f50b96173426a9223162317f49b149678c7a2c4428583fd0a2e48ba485c5cd0b9e50fa2f6cb3f12ce17b42858e7e8bdb259c59f84dd1c6e3a5c27b850f0a0e3a9c6f38ead024200fc21c85551cde0fd42f6890b097d39be59f896709ee3a9c2878de7007e048426e8b92971b15546834967967e259c756850912ce3ab459f84f31d72379c4b38ead171a39fc3148b3f09ba49ac7534e058bf24eb25c6c505167d259e4b38dc71d6e2e3473f8bd58c7249e25c6c573167e38dc74b8b1107d210e40af8e7f1d7213742e685cb1bce146401f918307ce475446e8e4d10e6047c0a44b3f92ce371c75b85cd0b962cfc75383e723aa50f426a922328b239346f3801702361c242fe8eb9171a3ab427791531cfe18a460a4b8d8b92172c99094070b6616d473f87bd038a18a439b925b123d2cfe4b38dc71d6e17242e58e051d721c2c5c68ead264216cc2da8e7f0f7a07140fa862909ca379c01f8b3f02992e367028eb91d6e38dc74b85cb0aaa13845ea86391719381675b8e5f1c0a3ab272fc5c90b96512a702ceb70c6e38dc74b855517aa138c26f94651bcd2f564b38dc71c6e3a5c2e59279171b34f421c8e7e92cf3adc71b8e970b96259c5c68ead0882381473f8bd528b23a9c2aa84df1a792f565ea84f71d4d2f565c6850f1d5a38dc74b8555162202fc10f929d0b96379c0e78bd49c0b142c5c686371c6e3a5c7568441017e173410c821f0b96454c28b80171bce07f426a81cf26c23a9a5c6c7e90a0e2e3258ac7e90b92172c28a85b292cf3adc75c89671d5a2c5472f943d1d4e51b473f84e51c6e3a5c9bd8e050c5600e47379446a8db18e493f5447887a0fd2737c62b287a3a9c38585c90b9623644a6873705c61ef4a238e6ea6f750f4753870b1c6e3a5c58885c90b9601441ff8e7f087a00ec31484e507ea23644a687370f7a05642db4e5f8a122c56a318de726f6397c58a5463817e50ce2e48219043e172c2da944103f5501e2e685cb09ba13c42748e7f1d4e0ffc00b84d4a7bb13cc9ee8ea6a6f738dc74b843d1cfe18e48abc50507ed397e2e485cb038a07342dc87ef1cdd259e75b8967006e00ec6f391571cfd259e75c8b1112ce455c72f8ea702be50f272fcb1102be38dc74b8eb91cfe13ac72f51579c6e3ae42808ea70a1a138474b8e5f902650aa280c5012879259e6f384ef12ce39fc31c8e5e92cf13bc0e78e371d2e11044b391831c9a23745b988731d4e04840a24e5f9bce38dc74b8b11286648bc7538d6189ea0ff2689c5cd0b96173c21484270046182c26d4b93a80e23725c8c3330fed2e362e485cb0b652e2e2e585cf017a1ab42174b818fda16da5bec7ed0b712dbe2e485cb166f1ef42dc451d8a3e14742338465239d2c5626e85090a0a13cc2838de71cfe3a9c75c803f230604846894b118b962cdc2e48b110f7a16e40e285b309ba1734284850509e6141c6f38e7f1d4e3ae401f862902421c2c0a2887112b64f3c2a74b1380aa455a588cb3716223adc5b78b1316fa2c52589cb6f16222cdc409880d16f22c4c28387f296272cdc5b78b790fda14245898de696df2c4459b8d05102620342e485cb0b6a16cc5c08b7116de12c475392230e322e1e1dd87f2970317242e585b30b6a3adc409880d16fa39fc5bf8e970886371c0fc91b10fe52dfe2e585cf0852109c00a85fb22a52df6a31843b1d2d2dee240848716e92db65b6848d16f92d1e4b2878696232c4459b85cb168e2e343f48eb922b2142473f943d170213947534b47a88a3a5c5888b370a1234142e7943d16f612c47534b118b96173ca228e9716222e345bf841716f12c466f394451d2e2cdc2e585cf0fd21fbc75c8b11168e4c8473f84f117022dee5b7841716f52d1e75c8b3709ba14142798e7f1d4e00fc31481210e162d1a589c4dd1d722cdc5898b158a0a39fa589c5cd0b9600fc314918311ba2364439894d02921cdc08d81210e12136c7534b119cde379c10c821f0b96173c6e381fb039a)) (q (ReplayFast.packedGroup 6 0x17c14a802f01eb0fc4469915104e5003e05f80030b9a086410f85bf0b9e0b4c0078de51bbe360c0fe8deb07ba02a4220861d0222376c01d84eb16a6234c46e88d522a2237c4328867109e049c0e984250bea1a6434d81251bba104c4858dcf1b26017c07a82951092482c043827502de1ddc3bf877d10f6063a092cdeb1bca376c275861d00762d4c46988df088202a405f8219043e07f40e984250d361a642fa85f308420f742e685cb08ce05c468e84eb0c3a00ec5a988d30806049442441719bd637946ed84eb0882172c25785191a7904960b884eb0c3a00ec5a988d9124625346c185cd0b7e172c6f183e723aa374c09281cb0eba1cd20e5c523122a2444445893d039617542ce41d3824e13ac30e803b16a623644a688d310960f746c185cd0b7e172c2aa85591bc60f9c8ea8dd304b21c3465087770efa24d434c841d127e244c0e985210a46019c20341d38b9217342e78d5d0af62fb2093c5cd0b9e19343258dcf08263772091cbe90af6354a088c4410b962cfc5c68de281c31a546f4400f85a6003c286944a801f0ffc16980031ad219241ec861f0076114c00780e11d263a6c26f870b07ea234c079893504a609646ff832d1c8903ce2e685cf0c9a192c70b84131d090386229803b0006187c1ec8d690b9a16fc2e780a90222363c75580e109d6260c46988dd11aa212c8a888df10ca213c21284230ab20a9c0798e890826386c326805f04e503ce325806108ca03cc204411188a600ec26f93eb11ca0fd2070cd690221003e1ff82d30c92000c6b485ef001e3a4c75580a90d321a6c0708111a79e3692070cd6901ee0382079c673010e1ddc3be93890ef5038622984eb01c200ec30f83f511ba219c07a88d5109e363c2df80cb03a6071c73583331c020a846c493cb0eee1df402e91ce81c3187c02d80f327960aa472d400f8be60ffc169864908a600ec001861f0b7e137c1fa88d311ba240c43388e91b1a3a6c4838da301c212fc007800d0246049c9d686d1022203d428f80f327960aa472c451f91f211aa07ac4530076072c07a80ca822302fc112821908fe03e40888adc81c3114c01d861f09be0fd44699151109617bc2e685cf01c2503474284131c2e11b602f829504e503866c684530b7e260436885570f4a114c01d861f09be0fd446c894d11ba219c4698903109617cc2bc87310eee1df449d893f124e23dc070846d0ba6147ca1540e18416038474b85de8ba723dc10885d308d5241e16988e91d360ffc32480030be6241a4c0c5c91a1121ee43d8980a85717cc2f794309d2f114c01d857b1d2d4f3e0d088c2920f114c01d861f09be0fd446c894d120d3a5e24480ca9b13187c1508672920f1cd40d08b8491d30b4c1ff864908a63a5a324c0031cee3a0c324877f1ca9215e2e685cf0c9a192c3e2ce13082639d2324ce831ad239ec270870b000618746c485bf279e37ec12986490bde1cd44ab884f053619ca324c4e10aaa1c2c30e83dd27d623a442b894d120e223439884bb097e191c324864b0f7e1f140b892d4a79f18749e7832d1c814f3e270870b198a240c4aa8734a2b301bc0504d3b8b9a173c71184131d1d259e2e685cb28b90ffe1ff84b99ad23a921ffce9505a60ffc0018eb10972143473e843d0c3a13741fa88d9129a1c2c9e782d307fe3a540018eb10972143473e843d0c3a13741fa88d5109e259c3bf8e5c9a6317242e793cb0ce2294607886e10951259e00194070c3a19cc4b382a71b4d259e2e485cd0342153a25cc03b0a1a39f21ffc3ff007600bc01c8e7d1b4e380c32083fc87ff3ac4a1e8ea50e16000c30e8e9501522944a2383ff1cfa139421e85cd0b96173c69d8d3d1a620fd425c841d12ce234a1ffc05307fd294605483dd1d62000c7578443287a3a9430e85cd0b964564a3a8e7d1b4e13944b68d3b1a7a2944a1588d2a897203440b8eb6a88f094c12c8e03065a392aa03c5cd0b9e19343258bf19c3a104c74542d3a8962fc428b940705a550ae25c884928563a2c03094751b4d50ae02c85cd0b9e10324b3c8df07ba108c424893500b2100ca2342d38672380c17382d305c63abc71a89671cd9501ea03881328ee50aca3354658b92172c2c09464a8cf5164a33542b89be50aaa3bc44128b202fc40985c90432087c2e58e7b0aaa50ac6a4858b0b1a353c5f182010fd63a0419c82e71bf551d62e485cd28e706842a4546786720b647005407a8b202fc7498e951cee114c26f94071d32172410c821f0b9634f469f85790af635145f087eb04012fc6a2c80bf0432087c2e58de51bbe07f46f1855528ce2fc426f8ddb28e3331ca37d22f1209519e6ef8de528b2378c2aa8441102650ac2e485cb28cb16346a4544b8a1e512aa30c29f1261515e1668dd0a897512c16e8dd8a8970cd416c8dcc998b155466254478c8a4764745540785ce0ce46ff49678c6e239e3f594288007239c4b380030b9217340c4874b0a9d4f762e585cf23914eb62e585cf1a654dee2e485cb0fd216e2973d1b10b92086410f85cb0a2e515a75cc7ed0b653ab6034864f080d3a9e08484a49d2f15547264e7f809e14141ff925a9cdf206440685c90b9e1294a3384a29c9b172c6834e378bf632b26f3c5c90b9a14142a444fb8b9a172c27d8b9389aa488c00f860523b1259e0018189120b17242e6854891cf000c0c488c3901a) (q (ReplayFast.packedGroup 6 0x372c3bf945f03a6144c6dd8869128224d409186951b662e2c6df41d38672372c0b88dc300a2074c6498349065a36d20e9c4e5215636ea0a2c1a1028903866db816f1b92000c40c880d0432205c1ea82a50dfe1b9c07082ab06721e646e5877f18cd038637381711b8608942e682190b96043c2848cef060203820b7d39128da36ea091c2570c364de2088c813101a048c0888b910222048c0b7833903a63aec75887cf08cd074e0e987c90f9a0ccc73841d39d5e1f2c1998e6c82df04440918819101a1bfc001881706721e6410c880d07aa05bc3738ebb1cc21dfc1818d0082df074c2e485cb1aee05bc6be41d39d5e3ac472e86e70efe36020b7c5771ab10446091800f0006204c40685cd0b96173c6d681271bd2379430d816f1bd61fc43e491c91bbe0f7434a843f14be29846a785551bc647546e9870d1272252c088416f8246003c6d68de51bd2173c2e591c91bbe10fc409880d0432087c19a81ff1bb21fdc1e987cf19d20e845f54123801e086410f81231b5a01340b7833503fe376406c80b3059637420b7c00f0246172c6d693451bbe0f749198283009a379400181270c76203440b8deb0c3a074c1938dd31baa1e6412c870d0efe05bc1dd86c70bea1b220b7c77f0c3a0f7409385c901b248dc9a680b3226637440b7895483a7003c0918deb1b5a01346f288130432087c0ff8dd901b202cc6e8838f0b3a0de46e941239026203419985010baa0ce43fa81230666000c4068817288a39a474d87cd0f3239643bf8d5a8247140419980031026203410c821f102e0cb41c683d30f32048c6dc82011b9636dc3bf92188247203440b87990666204c3fa85d50a0218ec131800308061b2430586a512ce048c23682cb1c75048e2e584eb02461dfc0e98e530aaa1f346a741238b92172c6a6812302c6350a2eac5010666000c409880d043e205c7368339065a1fd4758838d0f3239743bf8cb7073a356a280c3330c76000c409880d0baa0f742808dc5280e511c9198339065a0a0c3fa8eb11c96397436386c90c3a1c343bf85f58dc21a4c996866e8a030ce41998813101a1fd42ea84390006205c2e58799080636ec6dc8dcb1b6e14043e6877f1b8615546bc44038c761b243528403264251a40b180d68bab51141998003102620342e488170b963a5473483390fea3a6c3cc8e590f9a1dfc6bf85d38aee35e22cecdeb0006204c4068219043e205c19381ff1bb20e3c6ea83d327f50de6409880d0b92086410f85cb07261f341bc81ff0fea2f1a2abc4f728b1100e199821f10260e3c001880d102e38ac73e8e6506720cb474187990fea390472a87cd06f21dfc665400f801e51142018557001e2e2c16a8dd089fb13f4a2c455788060b64007855717160b546f745578006100c007859d0aae05c45c585d30baa0b5471945d597161c2c19c82d51c75174e5c585d317160b542ea8e270efe17d22eac61b0a1217542fa4649a64a482a2eac1711c660f642e485cb09ca261446c894d0e621ef43e585b703ee38a22abc59d0006186c5c5855705aa38d471583d91ad238cc26f898511b22534324870b0ba919265c585f5867238ea2eac7c90e61155e00183390aad174e16a8e2a8aaf2e2c16a8e3b0efe389a201c00f000637a4201861f0b3a3a02201c003001e37a416c8e071a263aa45c58e390806172c2e784270d261674740803b0aae234c1f984e508c9155e12b85568b3b14345bf45598e161cd2201c5cd0b9e193432584028aaf0f7c49a87130e16393c1988eba8a43128c6f0400f85b2003a25ac4a31cf11076284947481c317342e5841c801f003c07084b50e521424a25451f8fde16e2288c4a31d2113ee2308eac896b003c07082dd08da0ffc19c8df888db3824233c3331ce5119619c8eba884b1934236441d95ea2bec2588af888073a342098e2087ff07dc2e485cb0a2a2e02169c75f1275074e755877f1cb5072e35282c682e313fca1e416f8d3a24d2092c64d0c9603d66f684131bf903860078ddf01c203d40928ddb0076000c30f843d07e2235c4a588dd10ce02a405f85c90b96173c0b785b50b6650cc0e287bd1bd2032c34a8a510d7505be0928ddb0076000c30f843d07e2235442788d9129a237443380a9024e17242e585cf09ba141c2798deb1bc61c2c0b7866d0e621b843de84a90b7203c40e280ca82df1dfc6ea41259cde03d207cc5c90b96144475c92e681eb378421b84610b9e340a070cddd01c2376c07a8de90c7217342e79377081903d61738b131b9903860078ddf01c2173c2e68ddd0826373c12a83dd0006049c30f803b087a03e41f888db28c637a434a888d0e12488c6f184b501e903e60018ddd1bbe10f401d861f0b9e17342098dcf024e13741fa88d5109e0a3c4858d9300be4f2c69880f91bc1044637386ba81eb377c00185cf0b9a37742098dcf024e10f401d861f07ea235442786e70ce20a4c6ea40e19bba086410f80bf01c207ec0888ddb000603d44858d9281eb10f401d861f0b9e17346ee84131b9e049c14a805f01e904462e785cd0826373c12a80a907ba000c09385c90b9613ec6f185050b6651043f68de91bd6186c34a84430e164bc2070c0030b9e17346ee84131b9e02a409385c90b96242c6c9802f024a376c21e81110c3e0fc46f588d30a0e237c2db84250fd20382092c5c90b9614142da41118c3a) (ReplayFast.packedGroup 6 0x225c4a68907118634ec26e877f0ab12bd6434829f0c420104132889911b62bd40208dc70b92172c2e7933323923a142188ea71d0d2c5624880f310d20a7c3108dc71c2a01bc12e866316a6003c2018731008a04bc059802b07c239d402082651132236c9998b8b1d0a10c421c8e871d1607d458a4b539b8e2e2c742849101e621a414f862116e6215c01e82651132236c57c93ef1ce92c5602180b323312be624880f316e6215c4348dc70cc62be4483870b1a752be61f0829f0c4200f41328897129a22441298b7310ae0f7c70a825d00b224d434986951d1a18e430b871b1a761dfc528c4e90e6912466e38e1500de016440c82250446205c188835b05020a0c1558dfd05ea18842488d3b14a2047c01e82651122155c42b871314be2bd616c873094bf2e2c74283dd016622a412c8935062a1a4ca0a4a519c2a0aac6fe866308060cdc4c2c2d71ccd124670a82ab10d2206440685c9102e173c33187290efe1e641a0833d027e003c39880b303e64d5c0848e870e0a1bac24849398c420a6c3e792f504c903ce2e685cf01e51df609084e9097a052425f87350e6e05b43be879f25a924de1508264924713c42738d3b28b2215a48ac04722b123e62e685cf1b16104c6c346678bd617c493283f30cce4b2a474ccaf04c9223e42e886c90f7399c2098e108bdb07d42da40f39c86104c70640598c9a192c43485c90b9a01645b980f3111a17b409f8031245e215c09088e890af17342e78e1b08263a222f6c5ed00b2198c19884028bdb198c2f6840310f6057ca2545ed901a205c331879901e6049e2e485cd027e48bc2a740f3901a17242e688170cc603cc2f680f3024b17242e6854f0e961522079c05916e6192c4858e89111e049c09280f30242193443485eb0cc606240a4886f10e223644ad88f91a76241c1f98856920f142c46148f98bd617c49f948c3901a205c6638eb6824b192c32684dd09ce13a442b8cc71a7503ce079803d0249223e0d0887a81e71934325866301c200dc01f873110ae190493c40598c9a192c3228223102e0d6c02c8127111e3854079803d0062049447b8da081e71934325888f1c2a088c40b835b0c8a03cc09288c311ef0aac91248c380b2230c093864b0c9a21a44478e43023e17242e6888d11d315240c5864b0c9a17ac2f884dd27fa052442b88710a16256c9f98d3a911f191444740f38c9a192c434829f0bd6099444c88db00b2230c40c822505ea2e2c07985eb101a17242e688170cc6153c2a4879909ba142c2838857280e10e41fa48c3824e088c40b835b0c961934322880d0cc60624917890b1c2a390c9128283055604946b684dd19ee1e64a2c8cc71d12139c42b40598446205c1ad864d0c9621a42f586450cc604fc0e98125053e21ec0c481a1111a00cc132889910c6223c70a808700b222be15e8280911f17342e7840a911b17342e78da10826365a43dc5c90b9a21ec287854890f7198c46148698b9a173c72b84131c1d1cc62e685cf28911a6e8a8885a8beb0a241508d96824b17342e781248a07100c070800f0006172c28185f51c0236bc9a28517162a37fc6fd8e030c3e10e426f83ed11a6240c6628699866237c20b7c403001e05bc6e245f5880617d431b851705ae0b2473288e71c5517d62fa87750806003c00185cb27224d1414d80410c42099444c889311b6213c1f8867301e62c5421c94068beb100c2e485cd0a1e151a281c5032879167628b840381c2003c0018dad1b9a100c6f4859d0c4217d46ed80410d32235442786370e620b246e846998b964d146ef83f107e610e426e8e5f1bc917d628593208b3b37ac0078dad080637a400180e11b9a188434c8ddb008216742fe869b0bea0fca34dc4dd09ca488c6f1459d9b9a01046f5859d0b964d146ef86210b9a1a6c1f883f3087213742728de51bc651041f391d506851a6e2e593451bbe0f743108253024e234c46a8935109e1a743988dd08d3339bc6f5859d0b96003c6d684031bd24d146ef83dd000603846e6862104a6049c6f086991bb618e434d8937109e1f3e310829b27c51cc631081270d4a0a6c9de469b880637a440c880d0d261c1436246998b964d146ef8621008210c41f885f591ba226c2eac29b04c902d62e585cf016a10ba201c0e102230b6c6e640e183a6000c08880e1080617546f491b11bb6187c27e8de3024e172c2e791c91bbe1a5421d83df0c7e0cbc6e98dd504b21c4c094888f111a22bc46d831312da472c1a48d930556373a2ead1b11bb6187c27e8de307be18fc09392330fd20cbc14186c70d92374c370869304b21c4c99686708b3b17342e5870b0e1a119e6f194511ba5100e00181d301c2044440688170f3237ac6ea877f0b92172c2e791c91bbe100c6f4846703f216d42828ddb08763432233cde91bd6204c40685cb0b9e37643f987cb1aca35e420b8d5a880737ac6ea877f0c3a049c02685c90b9648cc141840303f20cfc5b98de30e16119c2d986c709ba1b84280c73508db515433744678c3a049c3de85b10e664c844ab93bf1bb5100e409880d0b92086410f85cb0b7203643f780b31bb20f4c1c7921c86f307d42e485cb0a1216d20e9c11101c207d42e485cb0b6a142408841238dfe128a070c111001e36b4001816f1b92186c0b88dc307be088c40688171b6e03841ae8db104aa193414983390f32))))) (q (q (q (ReplayFast.packedGroup 6 0xfcc46a884f031248a43ba8cbb1c1e0a7c1978dec911b104c711855d05a221ec70986630b7e187c1f988dd10e6234c48188691c3617dc2e485cb097e30540a58189038a22349148e1d11571d1c2db488d8aba0b442e4857b0b0a34fa209c55d05a221ec70986630b7e187c1f988d9129a21a470d85f70e16305439a818908251576168887b1c26198c2df861f07e623644a688dd10e621a470d888d1c3a141c711870b0b921572446c87b1c2621a470d85cb0b9e223470b8b8b288a47247058e2105aa36c2446c5cb0aaa10e4683487b8cc639bc4348e1b10f6141470e80f31c32223470b8b8b27ba382c6d8944505aa3882446c5cb0b9e11842aa84331a6521ee16880f30b9e21ec70c8b7f1c2e1184688487b8cc639ba434c2d10cc62cfc709861f0b7e2cfc70985cd0b960f9c8ea8e0d0bee172443484f71c461c3460a896724c921a659f8e130b9a17242a3945924461dd4711870924c917de2e685cb0242047c70d94511c1916fe01f804101c237b2168c4dd0bee5164434862101e617242e682d109ce396c14f887a85a31374434803d0c420b442e485cd1caa0a7c13285bf1126213c31080590ce517de434826305a204fc2e685cb0bee3a0c2748e7b07ce47541a045f790d21884131825305a2137409f80f307b601642e485cd0b96173c27884ed21ba3ac471183e723aa13549118e510236008c00f86050e12182c2178e9b0bee0c4c1a38281050621ee2df93a68bef22ac2fb86951d7651041a1486985a2198c43d8869111a37ec2788e08911b137409f82230b9a205c2e588f71c26223473d48f789ba04fc11185cd102e172c27890dd1c4622361f391d5244603d41ad860511ed21a643d82d109ba03cca2c8e7b1c02386c30f803f0c7e124472d813f1b4a48bc434487b85a2137407984e709c613a46fd8e131d0639f41fe887b0c36397c740487b9b3e00c409f922f1caa21a691482a903161dd490a43fd8c7e1242168c0f305a2190426e85fd244618f4446863924b64c6447c42d189ba0ff426e80f30b9a172c168887b1d9221a447cc8f91b4a13a407c8daa91f304fc75e84dd11f2380427494711c1123e631082a111f24eac42e8893126d23e6150862109ba01640c482651126213c209867290f721ec26e813f28e222364468eb109d23a92446c4ef09c63aaa43dc4dd0b9a172c434d36309a91f162e48219043e172c8d881fb0b6d1df672e8da70d3b00c49d142d189ba48b207ac80d0b92173440b922f0f32152a079c0f301ea0b4430f851700aa18648a982d10c3a34ec30f87c485a30b44446866301e603d407088f90efa21ec1f089231a761a7426e866301e603d4070890705a22234018814910e2256c39a877f10d1248e43d850b0ef921ee28b877d09ba0b44446866301e603d4070887b11f3062c434487b920e30523bec66301e603d4070877d225a248c28b477d81e603d4896851707b20b44446898311aa213c02c85c90b9a1df42a58775054e482a3bec66301e603d4070890727891dde2e685cb172516fe3ba854681eb17342e780f488271dd491440f381e6104c331944a81e70b4444680330c4224dc26e80f310ae104c69d870b07be0b4444680330542188447c80590b7e198c4488899112e224c481887111b6253442789830ce219cc28b86e30eee14343be840288270b4444682a10cc62614201841304c6203410c850f10d20f5415e8c2b066e0f1c43d498581e6215c09f898509ba139ca388516930b0b4444682a1120e4d2443447c58a16145a079c0f30aae34ea079c5cd0b960f9c8ea80f30f8a261426e84f109aa488c5888516930b0b4444682a1270e225c4a680330e1a18842e485cd0e6a35b44b3c7750312153a3e2c6631ad2100a398c6930d2a02d470b45178b9a173c3e244138cc6003c39884030b9217342e585cf09ba50f442b89670826145c73a84df0bda3a2a28bc663001e1cc420184dd287a215c2e785cd12ce104c28b8d3b09c213947458e7f1ce9259e33184dd2896198c20184dd287a215c00787310b92172c4b38e1309be17b470e496789ba18f476449078242047c48388570e4a03ca43dc5cd0b9e21ea2acc2a10c424d2400693a885a3242c2ac8dfd05a23a1c2e485cf05b23a9c398455992161562168c90b1c2a206440682190cc611fc38286eb05a2399c1e989671bfa0aac43482a527d9259e485898505a3242c16883351bfa01643318337080600f449c49078b9a172c08d812109b6215a304c1f325750b4616886071a761a7448586088d3b17342e5870b0e1a215c8ea80f28c1315646fe82531c2a01bc69d861d05a2182430386050c060164331890714a2003c2018731008a259c05a88571d0a0f7c49a869d1c5a02cc015811b025e297c0794a518ab237f469d861d027e00f4434877f053e09941a0889716e625345288856920f18744488907007a099414f8868920f2554448861d05a217e433184030536011413280411cea21a43bf933b0e69156670a82d10bf21246155804701b50b463318dc71c2a01bc24880f316e6215c43482d11bfa03841558047065e34ec3bf855923e239d22acc70b0242187c01f84e70e6a256c050887123150b4624880f31b8e198c58a8e2d15ea39d42ac873127ba3a1457c840306520b4473345599b8e2bd473a849101e621a414f862116e6215c331803904ca) (ReplayFast.packedGroup 6 0x103a58ac075044d2c461518bae960f08fc072822695f319341394af58562474252fc5cf01d2089a528c235031d272e12e83e30cc21ea24e4c57b24f926164e489cb0c2d24de49b84510876433249bd0bb087e42d2491c6ad017a16a421649078e361d5247cc0b3058d23de40588110fe1230e1228b2d011a172c99e48ab907e478a446c24d0942045243dc38d04360d5a434c23d258e026406780cd16991f160d586988efb08c40ec47318472122458346998462076a2fbc22f25d917564149136892310d420cc4611a6d102674d8b8b1c750ff6386831286cf15e45bc43318242047c72442538cc60cc420484911d02140c204833109223a041fe8dfb0c42155c73d836705a204841298dbb05c639943f584190b3b00f48bd8264883317242e581c5039e39f428385b684a70cc41fe84091bf600f42ab8e7b09223a0431b836700b2094c49c8e7884a700f409082d10c42094c07980590a1a367c030841910b625049ce441981e601842e593451cee0ae412e83db1096240ca068849015a107c20c8e2b097e295c62486a50e122efa286c5c90b9e3a9a259d38b1291124619883fd08120b6c6fd44098a16102409f94708813198c2ce43fd8cc6038409f84910cc6038416883670662155c15c80f31cf604841fe8d9f006239540c593a310c221bc0a4436786620ae4331840901c20b441b383fd054e367a1b3c3390cc603844098223101a17242e68219043e205c659850b065e0cd41e9922f06b60e342a587470f8a07fc25982a91b3a369c59c81d106ce2eda259c5c90b96394c72e81d117ea2fca204c331081212cc09f8491053637ea259c663001e12cc6db44918a1651c2204c29f055237ec6598d948663198c30f8331081217543988491053e14346fc8daf001e00dc0e682d1024249ba286c61f0cc60384168803f02420fcc46988dd115221cc3be832f1c7e14346da44918e62175420483310c3e0ae433185f701c218fc168803f024221ec1f988dd10e612446ce850d1b2117de3988409066203cc30f86630d32003c28188691b5e37249d285f68d33187c168803f02420fcc46e88731136099434c48698cc622aa398c5d50662198c4348335111a17dc455833510d21024198861f05a200fc09083f311ba21cc44d82650e6122ae2e485cd0806143ca39488d81e6187c331803510f6003c2818daf2736372243dc03501e6187c16893d1274517de30f86631b22365400780370bed21a619a85d5053e1024198861f0cc636bc007803705a204841f988dd10e61cc60a585c90b9607145be87308efb04843898c1506ce0c4a398cdaf039e380a34ccdaf0a1a37e22eac3310baa0b646db45f785a24c522eac3311b6e102430f8663001e00dc168812107e623744398df3066a394c286c1cd0295102619885571b86396c331800f006e187c16883f311ba226c439850d053e1022286c03704ca10267008335065e39ac72481cd23490cc6079855706621024168803f0a1a187c1f988d5109e01642e485cf054a19c49f386e10b7f128c74e450d8662155c72d44098c3e198c07084030a0635a47548e011cb6010414f939a866316fc20480f30c3e172c19882830baa0b4401f812107e6234c46e890310e6226c0a58265038a381c9a2937b0a19175630f85c90b9a198c20185030a1e381c0208265274e22643ba88630a9606240d093ab1b510cc62df840901e6187c40685cd0432172c33185d50806140c28783370662381c73083d31c9e010414f8c2d0e2604a413293a706ca4ffa2eac5bf0812187c2e582d1007e04841f988d311ba240c439889b029607142ea934526f617dc132850d9bfe380c2868cc5065637c22fbc29b054a37ca2eac5d51c0d16fe204861f0cc6038431f82d1007e04841f988dd10e605240a58189239603cc15c866301c200fc30f82d107e62374432833511aa213c02c85c90b9a0a0c15586730ce21dd4370854b0a0e1d443be86c703a239c22aec8291685143670181d11bf1102620482a509670a0c14d8df30c7e472a204c61f00b2198c20480e105a24e4a209c2ab013d1026079861f00b2198c20484132726100a209c61f2792143c209803528ea3652209c61f00b20fcc46e88d510ca213c3398775245251d40c493ab1b291026079866309ba0b4426f8403081217242e5803500823654701814503ea22aa204c4df09ba187c1ed8059082614344258409126a094c12c86988813137c30f805909661c4c2048061066236646f88e4b028a1dd49d3450d8b92172c44882650bda380a209c61f0d261a5405a939b1bfd0ae607983db00b2198c209800f01c2100c6d88ded1ad2094c3108e1b0a1a1574707829f0662383438982b91c2616fc28182651c42224439889348573198c20980e11bda100c0078db11ad2386c286855d1c1e0a7c26e8819101a172c9ee8e6f23624c846598e171c321bf470e8e21057215543728c5e8abb388c27284e11c2639fc70e450d8a1a198c20980e11bda1884707829f0aba384c2df93148abb198c20980e11bda100c707829f0a1e003c6d88819101a39bc9908cb31c321bf471082b90dca315a286c6630826100c0708ded0c4203cc40688171c461e64707829f0efe4e9c709850d11860ae462c441385a217dc43d8e130c3e30544348e1b111a1c4c70684131c46157416880f310f6384c33185bf0c3e)) (q (ReplayFast.packedGroup 6 0x44ce1678feca2531ad435b8d0ea157415485550dd85fe309285dc4811a153b6e69686b91a1525464a89033205210e481f4ed19da20a3c76d50ab98820bec66c506da3a6022a834cd8d2051415617f83031849411607e82ed1fa9410e7fb82cd1e55409617f83051561407e06a8e1d81d638727efc3b501ad22763268425113a19c27eacedd1fa70b3c7694f0585c20b3c78b4ec985da3ae2639c82b046a31ca75cd037059e3fca75bc30506062b223bcc81110161de264ac16d02d63252710c21d1c420bc275ac0790a5a1042759cc4105fa2b92756cae5060233623e0c7c115ae2ae274bc6b70192105c7ba469b80621a6a746ce971d193a9e36f84a29d2f1bac3748fde9d1b3f543738fd29d0f08fc742c4a3022d39fe12684a29ce30f549c28247014539be40588150e921e6272bc38106bd2ebe5d78f2301ee3b62729c829046e177a724c1e301a138e672486e91c71392682086eb206d11ce239807b081d38ee8dd90329c731b9c81a4da1802a3682639cb4518e60f22716c80b102a1d2434187989c5303f49e548e39142238c8d04e21870a02e49664e1f870a0b1a5a3c3c9168e232a619c235186522b69d088ac9c3b02cc1784e19a4ea177a70bc23b1865385612080d69c2708840874e11a49a46cc4684c3390624a5c468487ba42602123bcc5ab0fe1135e77780f71e8d0bbe0fc80d684d7105c88a40bb854e3c12036c5ff1022202c13584d705be0b3c43d8d6520323ffc7f5863101661fcc17682ef0ef201b416f82cf1fd60bb47f1828b01751de616f83cf0dd20c0c18286b50ef23844809487b859e0b7c170880b079e17ec40888150c7e18d43f9879920f63d5483488f905da413c1458e13186609a4707836518260c5c43d4c3384d230ca709c2df05c23d541e786e906060c1435a877921aa384656d810916f1382e073810e9ac7141c2a84805900a177a61ac75f0f0d25464a89025087e407a4a8c43b08a240c2402c92b0ebe2d1a376c0350dd91f1e03892108f830c0417e8c328ef30c0c18286b505fe2af48ef8c368ddb02148e9896c89af09ac2ff8e0b12a21bb426b82cb1aca3fdc05982ef05da01b65bc804310320d1419e812f228600ac036918689af09ac70589510dda40241e3904310160f3c40887f30bfe17ec1658d651fee23e41768fe70dbe0bbc14584d718651bb631a8269215e0f1c40a880b0f3244a47598eb5079e20443f986cd059641d417690550dbe0a2c6148c37186a30cc3e387c10ef2309c40284830dd92546318863f20811f3607382f089af0b2c7fb8d650166204440c880b06060c1417f8d6324be06d46138707155e30dc614838d2066033c11f87cd082e089c81f8c2f030615c42d384d6925b24b4376c9510dd9382e8718635203509ae331826b0dce0b7c1678e0b0c7e3ffc7f582a505da0ad405d4e0b84d60b3c16f86e70cc6204440588150fe61e64705901d1ffe3fac3bf82a5163e319a705c2690cc620544058799059e0b7c37383cf1c160a946198c6706ca0dc43bf8c13165641b40bc82ed06b9382e16782df0dce415c1769045051e36226c1d01d0efe3ffa135c80b079e198c135863d0c7e40a480d8d6520120b2c15283c71fee0bb47f382b518661bac18290371b1a2abc0848edc84d7202c1e78663102a1e64135901b2012410c16582a5078e1dfc7fb8c35163f0bb415a426b84d23844165881110161fcc1e7826b1ada0a9470582ed20b909ae3208663102a202c3cc88110fe60f3c2ff881906060c1417f8d831ac62abc61a81b526ca08fc07382ed071a0b04113813304d60c5c015914d00da2c7c825908b1b1a3bba708c663102a202c3cc83cf21ce41f43bf82a504d2383e63383031869382e14782a5209537e67a6843b1e913766073823f022d374e6e9901f08863c726e9c45508763c826e8c43d1ead36ce05980d49a871d7c4588d429b43007404e4d97842608740874d8fa202446421e8f8c817717ec408880b1b1231343f98d6505be0b3c31e900d1fd610ec22388f9202202ec8094d8d806a1a6e02f84250d3602126c5c10908e3010c06a40bb902211c405d842a9b13313435c8c689b0f11c48dd4d838606358c92f8c37073a305a6c0c70d238535e6038840e9aef19343388941128e454446d916307e135b663483a3186535a6a1b83f09acb359416f82dd1e55359678d82e12035358e18183051aba0f4c1258abd074e2a926aecc37074e2e726a9c23f021d353608f83fc9a8725843c14d378c3e4ff2698c557278d34764088d629a2308dc9aa4cef8c3a4fca333c0410ccd332e30d938e998f15e49724cc58c3e4e9a65cd399272920861188820939308c44e447c58af61f1265bc03d04c932be30f9270994300dca174c93848e0692637c1af2585317e2c092868bb717042ed4be98c5a2fa262cc59728c930b64758e6e86fb0e7c1be44f989f232e25fac23125d5260e1ec898291a320c44684af5808e2bd20e9c13f03a50f4641c83d097db172c8a542b98572387a5f4c04107e12f1e16b82c920d12efe109821d02292ede16b82c920c92ebe07d80fd1d7d2e4e30f896c97232ebc14b82a51db52e36623848918952e062b0842c96ff1944329881a8983169c2604b7d8ebe0d2a5bcc2b30c6a0aea5a9c0b3015e0bd2260c4c10adb06dc2b64b4d8c0e17fc3434b3f803e05fc6374b398cb2) (q (ReplayFast.packedGroup 6 0x458c01c86c70606064245ac8190726388495691a4832318bc31b922301322d3c66d88270c7218ec3178637243a336c63a875f02d64994073824d0132023c03f88111032202c82c8cd10a6616ac66987f5032222d443f826f1c42089c1d8818700464b320c8c91310f2148c0c884af027e146282ccc7519b6499403f875f056a41641378b45116a22c443c8961032213c43c1526586d60ad413b8c74a4b709348f492a71c3a036282cc2b520020bb41649058a46f16ac2a652139d5a0c0c909913519ad484e909830319ad484e8b18039242648b63178637244720544058798a427026403f9212a43b18ec317921984ee0ad2909c3030c7618bc15a8277169e0c0c66d8c0318e9477e18b9438a3ab05ac5be517b86222df28bac23107364a3a8b1d0ab007218ec31782bca27725644b15077846e22da83ac82d0bbd39fe20b8cd4832b16842b7406d8c0217fc98740398c02202c73f93850c02065473f806d013200e4837cb671d4f0c0c5a7406d8072180403682c905b6065436f8263057a0acc318826f04f20bb483b8ea7167241745cb806120dd3f56030808487eb01041fa4f6b80c21b2e43d93e08073202c3008e7f270a1b2c03682d905920b6c131819500720ad4176827720ba3364799c363190d00e62fc86df04c6202c9c28f331af20a0c30c8633055e00e4131880b270a3ccc15787cd0c62023c07386010bfe17ec40c81071c3a23e45a591430372089c09983409e670af4159868305da09dc82e8c8719b20d946954e3b8256061a44fc389044d1b2e30081951c5a0c0c300806d05b20b2416d82d704c639fc0ca86cb057a0ad4176914120ea042437590708d9718c431986cb055e227c3e680e7011e202c9c2826318ea4f5c2ff85fb10323d1c83e81071c753b8e3af836b0f0d227e04a808f050618042ff86190bf220541ae8ee30302104470e80399e663dac01c889e8d9703c414182630c320acc13786df04f20bb47538b390d9641bc7ea8264a26b0c0c24386df199d24b6416892d0bbd44ce2ca87d8910f221c0c75069906249ca822c137044d3f7e89a8f471e7e10ec7a04c07980e15427eac061233d3b260c991750f0500e602080391ecd39fe0368e7f1d91227e60f889f04c93b9e07e8ae49dc706141ae4ec98dbe0b6416d8ead240644bc2558f7e9d6f01041324e7f9cfe3ab2753cee905da3b8a73fc80b18ab47d406b46cb8066010477340ff8d9603fa60fc64f28692ebe31883449747043c73f8112832b42ac0ef8194963f06ac99b934e840f17842b741df90164e120eec1dd040e077a31fc79f12790826408880b280906560368b1f0c7e0a1416d914105b20bb47994191832a08240c84ab9841a076231fc6df0f82202c1e7920307aa08a412083930f820ea41db8ab90c7e0b6c16c8305155a2adc55e882d17452ea62c98bf52382077a55ccc55157231a460f8ba918c20b6c24487a10b26481258fc7c11fbe1f04405925f01ad18fe17f8305154902ee03d86df167101b62fd880b00da02ec31f8b1f270a478c1348baf1e0a368470ac3a9058d2ebe4058e14963f02ec5d7863f04d23b24756808f01322c7c34182af1d6e3c1436f8ea70e0e17847ea4fe799b60c0c6954fd58c662544686cb5d199a0dc46864ea7817618fc5d782691d5a023c04c8b1f055e3a9c75bcfe7163e1a0c14185f923d2093473886df081e45ec471c64f00d2238c1394e718a36153a58fcb1f1e0939be2a8854f09e614c25d7c63f017601b41348ead011e04040838baf0c620abc2ff85fb10321f3471dc8f91696135a5d7c0bb1d5a042431f809904d238e415a827705da2ebc705ccd9190e0d8c5b34c6786060c145674c1386060c1456c4bafa0122de61678fe8955706e48a146418086458c0218db305e118fe05d880b1ce242aa26bc38106810a2e152828b1fc911ce41591a4817701b42398b791c16202c9c292030dbe02ec31a916d1d920a8c26b8ab909562eba26bc2a3060a2adc55a84870956452a05dc80b1c164e1430c80bb22da3c1465c8ec905460bb47f384250c9a45444a08e6f09ae1dfc89f863d0ce20c14373906889af2aec1828c668177202c9c286df07aa091c10a9203102a190431f8799155638ec17684a9102a202c9c283d5042a091c3cc8aab21460edc26b8b0501761ae457744d785fa362426b4aab95563f5417e8b2b18ce0dac75b8c129fab2ae4581837315412aae18282ff15762a641b58aab1d6f0c9c1ad4e0b96f2382a71dceb71e8e0b3482e4e0b9c761f04705824d1d4d3b269c090089d6f0b841678f349c77044c3e08b7996f20bb41348f0488e7202c2398e1587aa4e1470a4473a1560a0c5bc913b1c7617e423986350c6617ec30c86df05da3f548998eb700c23ab407886ed094646ec2f089509c7718d43198ec9208a0a0c2fd86190bf21b7c13c82ed081e3f548998eb700c21bb422384311c7544ee13482bca14744ec85286e721453bbe03b8280817742bc777908b0176363482551d39a8246ce1818cdea08723e40598e0f875e036267fce0f05f60bfc67f4f059e0a410a8d2c2352515468628283f8a26744cc8144eb79fde0b3c8174ead9d6e3ab2724c0b11c91462e8c59028a33340a4795843d2065462e1708f1ca2f73c7c170902e9fcf3f9c1708f148f831f0456b8303060a2aba8b1c0eb01a9452e81b82e11e45) (ReplayFast.packedGroup 6 0x1efe87387bf21c130062cf8ad325722b2a3dfc75f0786204436688150b0e1efc569893d098e22cc8bd8726965b209c39787d915952bfe0ea8aff03221b645969203171d2bfe36c819118022bfc9018d7a95ff075457f4d178bc23f6a57fc305180206449018afe9803202c8fa92031a2e064440581d50ffa30025e2c81f1789300636c86df10161b3482c8c011abe35f457e92e70456171c40f80df193a0f3c1e1875f02d60ea48e78cc0a0ab0b6c16c8f109a2f07545964bc58456050c397938a965b0644901830515c5077e05e842a8323064436c8b6703be3a9c0c8c6d9165a34ac596830319b6202c9c28191165b2f14596913505064bb482a86d90dbe42ec68b50558db2415263dc36b06e231ea82ac0f1190e0dac82a52eda26a41c49768bc4a26b1b640ef90aaa0ab1a6c6434b2d978a41c418181df20aa2cb41b592ed18e92cb68388bc503be415489a830305fe03c436c93550db61b7436f8815165a174497852ed8f12039c40a92ec965b2cb463a53a3945e48220efc1df178b1b645e28eaca70301340524bc58dbe1b642e8907126aa1b6c36e880b102a2f1436c8eb30dbe1b642e8907126aa1b6c36e880b102a40945e2cbc50a9d22de45b82df0596417245bd057059e41f234dc23724ca24ac4b2882902d622dc34d8c02a27b0b3c7f54f3ba27a3cea9add38126b53e8e16d82c91f454e8619382bc869b08c42ee892b125222cc8df834d041a1a62596c23724ca24ac4b2882d16594cb62d3932ca73b131c18f872699e71d043934a0786d633ca4dec9bd06d6281a51bc99706d6264251aca37135a0c0451a4a3786060c144cd499d933a28dc18089b0933b0c0c182899ca7371944345539982f2493c0d2832d05794e563f486c8a72705440d2539184ba096c159538f82b221a265fc22f074a25cc65f933a92fb171c63787a712f92ae61158ab9079149be11a882b1022202c0b5938b14a21ca49374ab99196233443b888315714e2e0b5875f12f54e268e580db008e044a9c3c221022d4b96110811499e708dc9328cf325c918fe0b9863ea5cb20a4972537d84260f4a9bcc17b0a8d4cde1269337009602545d1473f9022202c2d8873f0fe14dde34f86c2a6cb06d41d7831707191de63a88778a6932044405934895732ae40c74b879022202c5c35363992e1e841cf935f92e21f524bec91912f94d563288686a6931fcc9a0c69f0d89156e2ad846aa67b0c7c1c6533b903e1cbc3c14dd1a1a2374485f53398036009c06c5337903204ac0b2424f849e46e2996c4c70ad94bb613b92ed06b147168a691c4a64b16bc1dd87f6a6470d7c2a6526fa4de1fca990c74d0ef14c760da9438a63325940b98729226d3a1636f8e84986b09dc61a53159022205426187430e4d4bc62a7835f84ee4bc40c28d7906be4bac9c1530f898e1c9a978c27705753a1612280991d0930d618d83588a47202c40a8522965b05ac59690770d371a6c61a52ed86360c5c904802725994bae13083e70e4a185a5e2d1e3079e0f54a1d8215042e2f1429883e70aa2130c30b51cf8f4206a48e752e7a67209dc8b94bc5881e007413c8bc4a5cb41dc601932318691ff61db83ce8ec3010c05045238e7a1e620b9c76102e6204440a89111166148a3c4c25f04ba1f32266c4cd0b69148e2919341095e0c4439347858f121ff43c252d58db24b2e36d8b91a0e21b12588cb11172141c636c80389d7341c475c528f90464a3a961c0c90bed4ab61cc87a10e5e1f5294bc80b23c54a3e2c785d68bb308c42ec8929019246fc3e24d199a1e120468c507185b641c2916c23702d648b2838d071059240da945c3a31c2d2d7e5ae848116bd4a1e11f80d8a4eb1204667527387460dc44b95271a63a314a619c37118653f9627985709dc30a6c1428ee0851b0a9c14682991fc945066c58f049dd30b247745133903e1cbc89947d981920e9c0a187d89e0b4504782526f90ee0e4c46583c892f74ed43c147d98d72166c0ee897b0fb1499641485dea46f0e4c1e7522da4ea1762911c317230948760c2835ea42713cc2de51c1876a4bea8d2c48126f92e362e8848f1719416682c8c60a2c705cc2914e199c3a4b32041c08318051a6e34d8e18a0d301fc15b505985fa2bf2036d1c124f900e601c806d10160f3c7f4c3b70d8d3df67be877f1f01325664a8f1905923cd264ac2d9059a3fa2596c16b104e300c96886eb10f225a461a48b5a3ce1b1a0c8c30515cd05fe411858b24f901b68559163032201b4756809916cd01b601c922d234a0644036830115c901b68d281890322458c03f80390c7618bc31b88111016039c036824d0d8e05fc59688b5246e1fd245acd2b072620ac23988b504ee3252596d219193d05fe31b921d0a66327c12685f90dbe35e40738095011e01fc5968167043605fc82c84731a55327e1b88363193d41662ff85fd1022202c1c9839507421fd48cb85af071a2f0a596c6010bfe17f440c88150a6230648a18b2d09b101b68d2819122c600e436f80e7011e062403f86370aa2153c90e806d1af64d7c64f836302d641a2036c37120b2321c0b58c0308e611fc1d0806d17b141661b88811101632740b5847307260e8c1d08d7d20b230028d2c19119b146468c88192a1bb164c1d28e10a0b316c43fa41918606064486e406d847e01b408a491386ca30d20c8cead2426)))) (q (q (ReplayFast.packedGroup 6 0x4dc8a14c0190560f225fdd34d1afd174e9a68d5b269a174a5f7c13102c92f163a887f496af2d5c2b84bc381d211da5a3c82b168d2d5e2b784c90b7901f6072807c96772cec1b28b569777327c8bc4bb78dd212425cec23b17392ea667c8c7319392e76118823716192e36318935496fb19642054b2d842a384a590c16d02d6320a45fd1af02e622fa57fc215270d2b6e5aa822b17992b561188ba895a7120451d4ab38c4a1bb2545c811102a184439384cb00551a9e353842a916f02c405782268faf2e3445b8ab4840f064410387d70db24a5c3e048c7a04a3aca45bc481156501d603a840e90ff3ba476e47d7840e1b6440593852155081e0c886d91016478c75686d9032241c440a824501322a2c9aa9399040e0c0c29d82bb0db60bb436287d71a56026415d826f28760c0c4158c8714920d9443f938f116e22c45ec8393118e08bc1e447d78606347a103c191151641c436c86db15a61b149aa80990a820af413380e7257e0aec13c826d0db6361c23f87890dbe202c12291e3102228bc6678ccd19a24e3c56686b7179202c42cb82070fad2b4e40591e319b12a2e0c886d915152b461b2928a959b45349c9802a954f1fc419a87f69517039c7424a358eba4d8a0f0c1e101b128ce109931a933b335c93a8ccc92e7012c06c88f780460592465c8810fde3ae2440cbb720260b2c7f94821967239ba3ffd2790a311f661b58bc48f7f0dc42c88e108f0b0ea48f547798b5a2f5a3a6c5af17ad1cfe2d58bd68c7f0854972459f8af606ac8be456d87ce2c84544434b8b224a32135cf8f059e3e72036c59300da20820c8c19104d61b645b3426b83222bfc75341918db241c4135834b0c7e1e240c893410ada2924990456d8db209ac69586d904d641c431f834b03224d043c48aff0ada20ac1b8874d0ef2346c3c2859f0b5e1cfa3c2c6d926aa1b6c36e86df102a4c8a2cfc82b077e1b6436f881110161b342cf8be717de2eec3af87410fe623dc1d885730b422f0c4be8bfa8b3f0dc441581430b3e49bc64747798db22044405920914ea296c2cf932513d1167e1d081430b2e2ae20c8c26b0322167a1afc01d01da4b321a5c26b0db234ac8388aff04d61b641a5863f0ada1e241af874d1a5a1b6452492090a660dc41d1823512e6232c41586d9102a347c98c8c35190d1d3636c90aa86bf41c436c8aff04d615b417d93550e9a34b436c8371105608d436d86dd0dbe20541d18973119623244b289590ef21cbc99d91370ffe1d7c3ea8595191e0d7c6a347798db2346a3a6c371046a31a462b8d6d12e623244ac8c4d1b1244ca2b6c6d919b10d2e1358aff03221b6436d86dd0dbe41c440a8d7b151a2a2c6be8cf9103e48241d182fb06e208d463083c9119625942b688b3103e1b6440a8c35193a1d7c0b5834b26320c4498a8d728b3f1b64692456d903e35ac397933b226e1e143af8d730cc60d7c64e426b8db241c42b6859f26821de4135473f8e8223da135d0710db22bfc2b6826b0b3e4d049aa881110164c9436f86db0db241c49a090ab01ce0c0c99b8cd10e7e0c0c16f82db05c20b3c37386b71796050c7dd8f9b1e1e3e8402690428e7f33345e481430b2e2b6a2cfc26b0f1215b41818aff03221b6436f9071146633ac90492d50aa21d3439f934911ee2f341c985730b4a08ac67a8ce30356105c35b84830192076c440845a84d715b4182830315fe064436c9071133a28d456a826b26824c82135caff06060c1460986d920e228d44ce920903222b5436f8acd0ada1b6c567859f154e16bc96a88f70e322fb45698acb084e1adc2be826a8b3f0c0c1828acf20e21b6451a899d2412209c36f8acd0f821b6c408880b102a08ac0a192d50b3e1fcc47b85a105de2b2c56984271d2d167e2cf87290e364e2c9db8abf15a209dc90e459f86d630d455f456d86062bfc0c886d920e2202c9bb859f0c7e1e2411f87bf0ada16b42f4847f19ba0c0c35a86df199e333436d86df102228bc904932d19aa160c3eb456d95fe0c0c66e8aff0606336c838859f0c7e064457f83030f7e1b7c35a8ccf0f124e8c36c9377199a120c36d86df1022334439785950fae168c2b68719224d1f5e2138cd5082e44542f0910a8f7f1e2436c93770db61b7c4088a3319d633f490486b50aa2338c241932d19ea105c21384a3221518fe36c8aff1d59167e18182ff15fe0644838863f0f121efc3eb830319ba1e2483886d926ee0c0c36f8811102a28bc9048bc90d6a0e9c2cf83bd0e860c7c39384c7199e333495c8cd48b3f333c666859b257243842cf8cd48faf1b7c408881519f62f345198c3119d633f441383a72412171c35a8743186a31e41b5816b0fae1e843cf8ca5273a33d23ebc75f078620443668815127624f44b888b30fae2df42c38311261e33d23dfc63f01ce41c436c937706062bfc0c886df0f7e1f6467f8d01179e33c435a9355266e2cb23eccaff06063374838819115fe0bfc181863f0f7e039c36c93770dbe1ad43ec9355266e33445e48b2d8286166456dcd171d191f664138b9d18561cbc3ec8c268f7f33ec5e68cfd19da209c39787d919c518fe83886d926ee0c141818aff03221b7c40886cd102a304c3e0899d146a2b3456a8adb154e209c90485c70d6a0e9c5968c670e8630d455f83c30ebe0dac0b58c010f7e0ef418f8727262a131c568863f15a5) (ReplayFast.packedGroup 6 0x3f6c7e384391f9d1c8600e80eb050245c2215c70722f210aa38ec7210e3a206a8dbc76b10361c8429851af81d6468e1c39350a33f13ac2788f98a2f718e48a7517981d60bd28b9c0eb058d45be908865500ea01ec8b84c55908631528a5c6570501451640f87a1260a44ee8a287d491fb23f446b51378e2e1c5440d416182a6058492b51359076466a885c62f0d0d43fe3b287630c2d43de41f91f4a17720ec92c87630e761e62045c4ad267d0226045800101112236073888ca1531a8c2174b7d8cba206a0d9cb7f0d0d055e95282f70dbe2df20a7c157029e495c11381b325b5425e638802b24ae01bc17b506d850a0a5c82450598afe12c489147d38f0244ec3e950538c0a1a1a821c5f9278140962bf872f24713f16038809e9f771a843614faf9022201c381425384a6000a0a6c68510761c120a3c62d09ce04846614005829a00140a34fab8caa1a2a365c0610dce186c15386ca9f434dcc10b91708ca319449ea4f338aea45ba759c6f11d6536363168d8c89ff07d427f4b9d8f5e2e720cac7ad03291ff641c87fc986b1db461a4c0f86d6475259fc76b167d14762e3851c81570964055437388920dca1b4cc0f1e660da46734f3386c20dbc648436986d231da644c04302123cca606cc0d19120da41b78c74991332241b08cda98571bbc6154f33a54e03625bbd1b7164f3ccc223844f086a3d721b9cb2706e62ddc673437386de0dcc5a84f9b849a17a25bbc36d16ed3e3e08487009edf29fc54284b114e93cce7998437089243c2799cf6708623dd2787c07116713c060238ca89df718e46564d678b0a16446b34ef9a02a139480e4ee98c5a01049cf4d818c5200fc27892630e7132ae01d8d80995318ec06d4483995632a42418cb097a72f4c5ec848317a130366128c4306ca3032770c4f522a500e632880389dbf1884627c06116d52ae60a18ab8981f313c6138365181d3b46056936e9d9f403421e90109d9b13ac8e14ecb876e4792759c63926813a9e8a68f96851b0a347708ed09d2f18a49354e87824218a42728c149d0b14143fa4b27964e313c1b88c269c5b3ea47d784e51f55280e09084e7182927ce27291c293df280c4f7836513e53636312861f2081189e31086270c5a43fa6bac035238535ce14a8d8c9ae335c427884e7215135c684684e921092fbe5f78ecb1d9a13947674bef97de13c42738f0097df3bec2748ef8970f0a1c5c344ff809613fc5f74cf3802e4fda676c70b0e6d326664c8ef51dae0a2476f4c999932406414a8fe299330a1c150904e91cb2394211403980721a2a0b9c6d926e205cc8554bc18ea22f02630cc3b090230fa615c6510c5e1a2a5e0c7470aa11d062a8854702f614c2104c81110161fcc10487410da52e1e02f8b6b8066467c1324b3192da00d48364b1784c23182553c06100be414a4dec70b119700fc27891c28e4b1c2c399413b8e4a04ea0c8cef721c6406c85f803517264b24a07417382e6081c3428c9882e705cc04c8d711022202c465874703221fc2465c173013235c455381918dbe039ca10926682e7039c36f880b270a35c44088173012a06443a38c990fe61fc457a82af076250849668e1d24b647a48b9935b104222fe6158b3106063cca410d14b05b63dfc16c914a899b1b94248417381ce1e2436f86db10164e146b8881110421d1c7168c99170e1fcc3f88393076215cc5d188f9017e4ce48dd87cd26524824156942104da133429a84f30b4a26f418888cb18560c0c45f8831249a05cc5b544cd84da2c5c2668548962f09b45198cec8e9f09a43a7864290432c5c07386df1ae220547438ba3154e128c9b58aff10412c5e6b8826d0bc22a9e408880b0fe22a9c58b4b8d97822f241cd8ca2962f2e3415e4adb962e2b6a553c81110162a9a660c57b1a792f061d083951781327612d826700552ef69bc81a4973b0ec41c74025804a2ef256dcb9d15b52c2660c84d4804b0dc458440198032009406c49d39372274a5a1cfd709ca3f123bec1ab0af61df245fce851ae6327466088bf1ae926f6408881519e505ce4958b4302e526e64dc8371137935c66b886ef1932081a746c62f0d893a1664e8363171d35c634f82071c5a1b1264cc80b102a2e22615ccd91856335a5c4c7470f3105ce6b88c9917120d8c0b94b17973a08d41178b169c271544262854e977b2ef41b18b1a96af2fd48d19304943306ec5ab49d39432274a263c4c70b79362621e90969b0f08341bd484d909e21326bfc5a50fe10d2e11c834a9afb1cbc2c58b18930f480465a898708ae114c8784d6d904a0e64637929f18a50d2e061834a9ad7105c7b74d5f80d209d26a3c5090aa1347e3a083429a2f15f44be4cffa1ee178487e4cfda23e17848934bc59022202c2d58bc499f308e49324cf58996133c2a54cf192b21f42630cc61005533b62b885b481ff03fc2ee4ceb83da094209dc13b09b1329668a8adc968f056490f4ac5827e0d0255fc75f06ca2d1a551c04301392a6e5518a9b06e20dac55f4aa395b22a8c1b18ac4993f220c0ee4b5f874a1efa569ca4515a628f2598cb5f16c92c265868365161128e65a08365166126e64de83651371286651c83631431320e28c855098d3164c9384c678c6e1b02630c81902664112555c1bd1555315e12680e9093a0452615c48d19992fee0c2854e8ba7174c5fd4c1384c2)) (q (ReplayFast.packedGroup 6 0x3f82798cf31050a4c62798cf3105363c529a8c6d71e1d4d3634f86a110354b460b5836b25a14d261808c30a66f04dc0155317a62e0f4a936c6d924d94c1e17593070395409e40483d495b3482430b86a505e92aee56c82fb1575227e1a8889e9fb74c2c11f8227022a03340c04d8d8d3e1a9494a46a78b363f6a313d3430d4e189a3a2c2c50db64a52313c70705e5186e3138d8d2052186c813473b8e761d1430b5335842e0bd2852d00505b64292998cb5326ad4cbe1268114a65b4d0c3835325885a0e32991c44900760fc295cc83b25714c8617b917120e24dda98cc28f1e514c5e10b82f6a62b2d4c06a530f8c52187c85853058e1a0c526bbc61f1aed3f868368fe1051e401a97fc701040e1b24936c8350e0941b614d906ca4872d4c06c5191839602dc17b518985fe3ba28abc297210718b49e4504582da46442924f8b81ce0bda7a0c09d008e0ad2758c6a511f13abe1e1875f127d3a960bc8eee816b1c3405a46a9a4da0012324c6491725158e08681a31b4110b63548563085911be23791d49d3f19fc87f4e95a4b64a0c21444bf920612fa745c63322ad39f622f940c9cdb09dc17b4e5d83520e7c0ed4b1f8b0e2c7a725c83f24b938ee2e692fe9bcb14a43b948f58e3e0c92105c4170f4e06bc6378de5123a082c47a846a9c5b0eec5cac23f03fd2dee5dd8b9491170f0c0b5888a96db2dec5b64e038aee105c6f2c5dd262e157a6e3c4a525bd371614882950f0d369e42183ce9b131ecc99e434b891e0d2a6b8d04323dd270e6b88e2c9383270c4e0802a95670f84559841e8e2704a43894ccb9f161dfc7c64bf18cfa1a0c30b4bb79c76089a594c60f0c021b2257dcafb1e7e3d0c2188f4095f72bec841843721012bee2248d8895e3339c63b836b16a11a2630185fb0d112ace30685ff0d8126be30185fb0d0d26ae42086d91035239e0be904511cb1da41ad431986320d5a369c633248512e636986fe889f126c971441f96ee17844c342759f1e2a8a05ac64d06920a4c339894122a222a413a800d062500f620f8da7007a380c40c822511ce26ac4728eaf0972113c00186eb1032203423f8705083e369c01e8e030b9e472c2fc85fb1b8e02d474584911d2926ae40c803d1c06107c6d38047044a32a4473c2ab05ed239675784b9089e000c3758819101a11fc38282250432371408a80fb283d107e01e8e03089e038401888e500fe4c140018059097211fc40c8225101a08642e585cf0e0a045c37582a701fa2bc44d589af010a2bec42d88651092252420f8ccb11ce3a52227c44f097211fc11285c90432173c08a8ca4889f113c73e8bb7097200f47018af51b4e239401a80fd15663abc91982831bca2ca40424ab3897200f4701844f1cfa2edc57a8da701fa239431a8ab30506472a5dbc4b908922fc46e2444f897211fc40c8225101a08645db93dd288a3714757844f022a1c0c07d86e915dd2ede74a8e4b1d5e06fc74584b908fe206440685cf0e062eda725cbd5037e3a2c25c84610432089425c847f022a37142e780fb15bd223e381912e89733a7c25c8e4b1cfa00f4701888f01c200fc001861f07e623644a68e6d04a63972736c819044a09bc17b44b9807a380c44780e11c9639f426e84b909ce46247584e5d9d6239749878cee9bcb00f470184dd09723ac419c94591bca139c752488f9c9639f47368de5262a223c26e84e723135164752488f9cba39b46f2930523124c646d388e50546062c0a4888f010d4c6601e8af51c054c567368de5260a392c73e803d1c063ac431484b915ea39749fe8da69cdb00f47018813101a0ce419987f51cda4c5416f8eaea62b1bdc3635189807a380c7258e7d006a2bd46d34e4b807a2c4c70141bf8b9a173c0df4bf18b96173c21891c91d2912e627884e509723792473d4451d5d23962e685cf00be01845f8403da632239401e863705ae239c7364e358166362a01ec03d11cb0b2471a48ad886223945f4403d807a0b646e2403d9d624c849829315261e02cc45693251c9600f4454831506ee4c8a01ec03d0c562244132829b05b6000c8c48eaea64b02cc99248ad81664c5473e88ad1c964c961c0932383964c62456d3211d624c14987931909e200f431581cb06ee22b418a5321a62a379416c932091d318ac4748ceca6433714059931b80964f6a98cc2db1d5d4c5616b8e6ca60b048408f9304a61f1c3438593059c962dcc75252f18e1612fa976d20309494b9642186fea5b703bc8ea52d58b2608c458c52c18afe262248cc5812661243e48c890e9007166c35c8802a5731b4c3824b1d84622c720dfc655081506ee0df81baa56f18c4343529f86ca25dc4b2933a997f0d9465f41bb837600aa94bccad02254a3623a8477102a088429852758f5a15c2938c47508ee204499747b583824b023d8c7b10f6a185a47bc01511ed1dae329876b0c2d49be44d9410920302144328900853f0a7c65b4b8781fa2e1a389c713062549ae41c83cea4cb193402f88d3278645449a94413808e01bc2094ca5994a345468484891a05498e3b4881a99131b640a6488d90824a44250888d233645241368b53191250a292dc0bd2845487624f80e722e2475603d91d4a40319fc33c8616a3cb1d9c3cc51d58cc2103a8b9c6d922e245cc17951cf8c0617ec346517998de4adc6044fdb83524c1499a8c089f8f) (q (ReplayFast.packedGroup 6 0x15f454441e793c2079c109820314e609045eb89a525f20c0451842418482096a101c2410406079c0db8a710b8606d451083c1043a084c0d387e3134a08e4100882f1462479c53c857902b24be44e38a7518be47e48f0482f8fc623f23fcc3e107ca261c52947e38482079c0da80270c1a0b1c948825b8bfe18341f083e5163a294a120c1e7036e29c40da8a21043a17fc013860d07c20f941208a7304b628c452982c70aee0e5449b90e1250a1b1212dd2fb03ce08741208a73036e29c41f183e504b611dc53188bd14a5096e0f3821d04b609041f183e50e9b1fec254425b848229cc0f381b714e206d42ff80270c1a4c4c53a8a530d8a0b1c35b857721c20b2c839424196722f5c53a8303048108061f183e501be096a0f3c1e714e60804120d1eb14610806529856b14e2080453c858315ad080662689c703ce29cc12181ff027e08043a687e304821fe23f1c23507c60f9c3f142418bfe18343628027003609023a6c1e714e60804013801b105e29d4120c74d01a9079e62689c711a229bc51091df2872283c8f38a310482079c4188a7683cf1ebc2ff860d03ce1fe253bc7290e8e29dc6a18faa94df234453791e7146129be2b58a7114de2bce2bb8a5294df20c42b58a710f4e06bc1bb83c1189a271c468823718be08042e18a6f24fa249c48b8859255e2bcc40581730fee269475880df2506298a62fc3e307ce05ac0b6837294df1e9c0d783c1046e170c1f183e7101e204493e8927122e4abc579885902ce05b42988a6e95e70f8c1f280dd08fa298c20b8a5291a315ac5388a790af2234453b90f715ae28c2468cc5f144215ac5388a790af231344e382370bb624cc4678af314620e641b888d095e724a44ac8c5f144215ac5388a79073a2bcc8e08a7498bf15ac5388a790af231344e3823718be28c487b8a770bb624ac4598fab2262497a7d5c311062e303c5074c5f8ad629c453c857915ad313611e815903fd2ce6013801b01a92b5e53c85ff0c1a294c36483a30d724382120c37106c60db453b8a0f13fa1da418b827706b108061008241146208fc47ec30113491f8e394874714ee0dc49c593b706e7283c9c18a6e84b71fec53141e78fea20d4362417f8ed20d6c10a91b881771e7c62f881f0e5e245c9af409f84820ed40ff4071921602ec9a88601167201c441d881b15ae492c0bf407180e20f8c05d935118e21f8c073860116723134925914711fa02840238049243a47540f39205047e027c9c2883510864cfc12d83729c2b163c7084373a30a0e041b98d5d05ba0f1c78c43739e36404c7ff837320191f8e05181a30fc52ce632e93551af2451c9a147e3813e2ce405d425b813e02ec038825b0fc6492c10b8b39a6e61b4a423d349156d1b4e55883011849096e3009147230a02ec9a8935525b63134638825b23aa079c04f82d705b20b6c91181cb267e1b4c7ab8f67243a028c194818920aa149c0a38f82813f211c70a80bb26a247540f3809f052e098c9ad4b05847a4d9a369c0490da64d8c7e2409f81764d4470a91d5013e242c8a3935515ae206c37d933f0c0231340c281e7108e2bd45828d6495af451c9aa9351189a1aac59c409f81764d4470a91d503ce211c03893630e024b9404f841308de01246e98ad715b9374e6e991989c2b211c05d934324961f1c658c70124d2315e42084a496734d44626860118e22ce2626d1a725b60bd259cd2db228e061412d82c707160d6a423c0bb26a2242c42386030cba19848b991951c092c161c0835a960718749f841e7a686451c9aa928301de1804638807107c61d8402181e6908f35e49419343228e4d5430080ef01764d44638825b0d4a211a57ec48f19992b5e1838ccc958f0e646be4601a54a4d0ca1f40bb81761a3c32a92550f8e4d0c9408fe101de4a0c7d5860104b617ec423d223058d096e03883e3002a4dfc0f3c8fd1f8905fe29e80a281772b1c05180e702ae01c43f19147030a4d548ea928301760284024804503aa4dfc3b0825b02fe242c91182c703964cfc90786ab021a206c52f8847068a2b5c4c381e70fce0ef256bcad71899211e56380a301ce055c03887e3228e47549118761250602ec485935526fe0b1c355881b18ae07544234ad78606309a423cbc10f26211a563c07107c62b1c9a180ef25060974952914726aa23f43e0807107c62b1c9a1825d01de4a948a39355250623f4911920301152b1e038840f23aa2ce430187e305e603ac07387c11c2a2e9247ec2450126457405c9337249d096e03880471f8a039c12d87e3a6862ce417b425b80e2011c0508fc501ce055c122915d04b60f8c8ea914725064d5405c8bfc8fbb1f8c3ee881a86f718dc56c417f82fe028c185c1d521550a2e47e849482ff0a2c8ea9283057e4a948a3818526aa4b6c12e890b07c6068c9278227113e069c09b80b9011a2b5c18885370a7614f48f18ba50ffa20741c9830b05fe2b1c692823919620dec460892f02fe34b2563cafd16062b1c582837b0f421cbc2c5913a8617346c1858ae0a72740641478fe2a71f47ac256538790520d2a26cc71d09b14e1638187050caa48fa9bcc4dd0aa14dbe86e8b9ea6c7127c38053558cba1dc492a4b1d8d8a261a1cdc1a90b220e6c0648b1ca6a73c0414553198732314a902c0e9093e0452836c593046248127f0c65d0ece4952145d06d0516) (ReplayFast.packedGroup 6 0x282208ec2371046170426e83e107ce04fc01885190ae649f4493893304e604740a5886b115206b452181af14121d7c60793050f0506b61eb83e507ce1ed42d389d91316275c0d68d05168909ce48b8573006213741f283e7244e290c3da85a713b220144eb8c970f0e303c4458b450c8e047c02d829504e6052c43888a083b717442a741298e5204a44ea8a97046e20a428e8507036e2a240ed927d0aee29820edc92b12ca15b41b881da8a3b04a454b89d50e5227b4283851d015515b641483e307ce15b228ec829046e0f8c1f383710a3a15b63c185d50ebe26ca28ec96912d624bc46789c9079215b41cb8a2a825304a4283851c900b0f8c1f3875d0ebe3e2228ec7290a3a208c2e883e307ca0f9c2c98a77136e27ac2b58569046e086c407853113c61d74055927306e2500228ec0ab07ca0f9c11d83a3249a2c6449489330f361e7c4ac88cf0ad224244e6412982521ca428381b70a3a04fc41183e307ca201492685d724fa28bc23f8239046e0ed44c8931317862db2402c1b7104624a44998959119e201411b8909145e0ed404f81b51abe1ad46a187d5073a4bec5134909874649cc50d8a86900b06dc4e6879f0faa0e741d189bb145e06d404f41298a0e04a40b18805036e208c39489090af22a1c4e6823714f60dc40554a7b87c60f9c9db938b12f729ec9c18a129213009c3068fb9075e0cd41638f9905923e7a402c3a301551c4667889288a3b15e42c78a5682531ca42e884dd07ce143c28e8393065625ec4028fd71f4a04a46eb879f12121c426ebd2d5163208dc4db497b90460f8c1f283e70ad615a410d880f0f3614c41ad92d513c6275c4db89eb02da1d741b5823712f5147641185d107c60f941f3913b1f6a3ecc6eb8fb71f72164c53b89b70ad615a411b81a704360874407879b102214c423e89e30a3a277a89dc8230e52174489d8805074e26dc4f282370f3e49f4494895905be1f4289dc3e507ce1ed42b585690426201c89d839920e544ee4ec83a520e70f4c517506da3ce28ba813c3e307ca11fc2438bc314793c0e1f183e5094612b4757c0e908f9357e3e88d438f421e7c5114cb5877e02aa5faca0f14d12b5e18680aa93e3037c4f84a9594c616b44ef46c18dae1b02540ca3f0b5a276a53ec0290042009c00d89c0946f47ac5174a1b8f3e20943ea4a178c5a3ada1acc76906b1281602084e511d1167e411859e860f0c1c0554a0187260f1c51789ff907e0f3a4fdc6cf13e3283c52749d18c9e357a4d9ca1b27062a024d8c3e507ce49d2417c3e307ca20ba36bc3e307ca1b5c24d8474911b1b64446499981a20e041e6480594ee3c0c4f647c5858e4a422d0c5a1167102ae05580c183aa28ba055ca2f15ae03043c280ab17ee0c144f44785804e183436c8da726e60ea410b8d42845b2fdc4eb41db97ee28ba060ca2f15ae20b406040d1848e05e4813835a818302ac507920301a2030417e8a00818315cc06082fd13f50306060822d09120bf41f283e7140a0e9c5fa8929237e39743e289f10f6a27fa068c0d1240602ac5078a45147a08b40ed83a7018215cc2448bf5125246fc72e87c50e630f941f38a1d0f6a290a0edcc6d25ce210c90185ff0c1a286c54889d509121b2436c926918b6198c54b882906d62012068c0ab0ae6283c06892e7060a03041f283e714d62a5450b8999074e076c54287b52406289c54687a120da0b3c5ab41db8786037c2e3822d0356076c43e91bf10b224a40b5873113a24b4c54640d1838a009c00d80d10f0926662428a5a8f0b494c2ff860d0d86009c1f283e71e0a0b1c3da8785038a16e2416c7fd145d075e1168a69144a273c53985c701be0f040d4882d256a075a416c3e307ce05ac0b687a3942a4e0c53e469994aa222c2eed383141505061f083e5083d02ae0559203135102ae05589b11086009c3068cb5015626c40a089291b4e2fdc4c983e707ca1ed44d383ad136a208c4e4414197ee264c05589b102820f9c1f287b5134e06ac2b991bf0d3105061c98da681572fdc4c98231141e268c2b9882d090e177449491bf015626cc41f8141133248dc1f383e50f6a269c0d585730d3105062b98140815702ac4cc882d0ae62fdc4c98231141e268c24385dd125246fc0a0c14122e902ae416857317ee264c1188a0f1346121c2ee892f0d9e171c05582ff132a4b9c757899681570f9c1f287b5134e0ddc2b9879f0f4a1e8c4da8839075a02ac9be91de8d331a640a0c0c9134102ae4cb882d04621774495896511660f5c1e88991146e48b483b8ee3181e0504326866901552b5e4cf8a2f17ee2b5a549d073151e20b45495073904e20a45464fc5858e0bca7d5c3b507992b5e51780270036034c56b4f039e062a427c4c9d72706278a781c57b1511350e16382f4996b0b1c629d285042e0f5259cc3e507ce50b258ec5ff0c1a1b2256bca0f07c20f941828ad70bfe18343fe86c895af261c52d895f8db24bb44af4a7794ee161c2c98a8294ef279c2bc89e494df3e2407b8f029463058c28c45a38b4606da510c39f18a5283e36f83e307ca03bc23e4937843608540ff48fd87c60f9436b847c91a30f841f28cb514b120be36b84748fc7203c3a0444f83ce276c12dca3b036e090c97c844f04830f8c1f283e7147a290c2be8417221e12c4520853b0a724e0c4e9909a836f06dc2b542038b2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47841698a548417082c507848c841702ac549853304162a1418689a689030f8c1f3875d0ebe25ea0b3c167091a171c54983c11496001c1f183e7015612045298a5914b627ec52b8f33047615d43d38a550bb60b4e9c1892705a6282a240c0ab02ce123454985331486082e2ad85770902082a2adc3c11496001c1078d1714e514ce40086cf151a2a1411d8481035e380a246ca930782292c0038a6314d229ac5338a4f0b823ccc24685750f4e063c2eb875f125624bc49f896501561b8c4894167800e0f8c1f38167102a1d02292c7e308d30f941f38571283215a21dfd16128150e962788f7103ea3f2a1bec53b02c908b62728f80818f0f941f38c628107448487d84e5224d001e52580830a6e001c5204083845a29141f183e7074a4e0c041847f06fa283c2524083845a0f8c1d283e507ce4a340638ad30dc24e0c522882906fa11a449589bf133e28244b2836b0ebe020c83b8ee318061e0c30e889c86fb03c44df85331ca5031e1f183e7074a4e0c1168a45018e15b41f283bf251a14941be80f1105215b40148021004e006c2998e530bae27342bb89c08a6724ac4b28829137e28241b5875f20ee300c6e2869a8a4b20a42e0912f08d2267c4938239137e29245218cb5141228f4479816b0ebe1b3c06f88590ab624ea28ec3b70fe911a67298cf913210efe11680c7095a05cc78143a58a9e08b600385331481076e1f083e5130e2962003c0070a8229140ed8007018e08b44cf856d14861504013801b07ca28ec06a80c5141e12946b58a3c845b267c2478a3a83b7001c2a083e307ca076c23f822c86fb409c52441db800e15040ed8a4484e70f4451741db800e031c2b683e107ce1d441d283d102be28bc28c85731476290c4ed8193874217620b3c3e307ca3aba003c9bf018e001c2b68a42800f031c3a8816d0a3a1d742e283e307ca059c003837d04e620b41df882b06e211cc0c99045072621d443b88b103b620dc2d58bc50fea1e6c3d7893d0a4a216406e846908fa287c1cb89de8a4b06ac2d641db93ce32d44d481ab03b621621bec007018e188c2ea816d0eba17143de84dd105608d40c98ec9208a45dc43a88770c3a24343bd84b719da255432583bf07ae283c4c789350f4a24f43688a3c800f1d742e280c70f7a13741eb837d10ea21e448689690ef6149425b80610c8e03c431185d5077e20ac3c18787054e187432585a50e6e25544ad895710c6213c04293e1000e1b3c49a87a5127d191e486877b096e14943ae87bd09ba02ac41583710f061e1c153861d0e6e255c42793e1061a267a1bec167018e05b428e85c506fa02ac139875107c20f9c1df837114a204fc28c85730b56279c4d48a590356076c44491bf074230221bec0c70ea205b428d83e107ce188c2ea8a51027e0df428c45d58baa031a311c3710bab4dc451745d181be283c4ef45ad834e06bc4ec943923be0c4460789d68b4b187442989528adb169459c451d818e0e962d883e107ce1d44518437d8b56153a139c22b0466264a116cbc315a5031e0638541018e057c522822d149a02ac5258301133e091404c80e71772499c504847f15a108de04c8f96845b2934522823713ee292c063823d04e608b411d8fab145d09ce1b780aa845b031c29b8a41045a031c411815f148615e493e892b125225944ac85d50e5228ec35c9253269e0e4c1a2423793b60e9c1f080c702be0f9c52282370a32494c2dc83e70bfe009c30683e50f6a0b1c36493391e0908de2c982310e522c643d0879f0e6108b62d381b682d3470451740c7818e05a4522420f87c60f9c3ae875f0f4505a60b48a4d041e14cc4ed8b4d09ba18341eb83e107ca0f9c2d181630b5a14646338a491496263c5208a431476160c3598fc7224a43ec89091150cca19a465784b7083647ea107c20f133e1de44ed420f937e03c436b80210036027451e84dd07ca276c54085a302c6290c51d84170b063f3477e818b213505a606381c502d22a440948a60841b0f9455941db81be2fd20b4ca3b018e05a20d6c84109421c0a0b4c1c502522a3c40f89cf0456071409483e707ca166c0b485b90f6a2894064880282d304a42ff860d0d924ce446841298bfe18341f083e50d92047699c841e818f0f841f283e70ba204a4526811d038a26fc0d680c70f6a16e428c813f02d22a1c5af80aa818f06b44df8a4d023a164c411823124fa24a44ac91bf124e22ec0e284dd03b628bc1d290dd0f7e28a43d08e5d06fa49146eb8623018e3b520edc3c5015506b64df8a4d023a02ac86e837114b9063e1f183e7141a4e0c53241699046164c118927d125246fc1d3877c823b26fc08e8a4a82cf1744738411d846e293441181290ba217041f083e307ca0f9c08e887510ee24344958e5324fa11fc2b9851902c6201453b87b50ad615a493889d90436203c4ef8c970a62118c29289e2823b293409483e307ce04749c181da823b04741b5822d13a5047611b88230b8213741eb83e107c60f9c0c785190ae649f4495892712ca047448b92d10326275c4c68167041a083c0b681690b4e28445058a130a621e7c95092270eae24ec20d81ad0f061e1c32384bd0e5a2eaa0c7c13f02c6063c0b589d6823b08dc41188b3023a28240b5875f1dc62d140c78783052a017c018917f10d6454457c41ad8e1e1cac3c1411d916608dc08e818f02d6) (ReplayFast.packedGroup 6 0x15a40ed85e101b22efa0ebc3e507ce201c2f1856882cf069c0638a4b000e0f941f381d70ad615c42b9881103b609340b3820b14c2294c3979145057e4a52105c1db0bc207140638027003603641054241838a031c094420b800e17fc30383e307ce0834089863f0e0a14c4105854c83b7071430885ff000e031c3aa8a4b004e0f8400d83e307ca034c51d820d0dae076c4d289b513461cbc2f08f6d21d210f4224910c83b7031c10686d70bc2030c2b981a90c2217fc00380c70eaa292c1f083e516ee1abc2f281671812220c4bc81db14f2207c51041db87ca0f845bb86af07c60f9c8998a6d090a3db47bc84e51ebd075e0e286110bfe001c06387551496008401383e100360f9c0eb80d303b609045308a53134216643978a6f277248e2120c0270036071406985ff0c1a0f841f286c9130d076e0e283e307ce086c29881a70b96031c2b9856510361b34094824083af031c2ff860d0d920f8c1f3821b0a62069c2e581db0ae6159440d86cd03ae09060638a4b000e29845298a55103e1cbc2e28a3483af001c2a685ff018e181c0eb84a114661c04105c0990d19075e0e281d683b7069c0e28a3b17ae031c0ebc0270036036410641a7818e001c1f183e70a49059e1c9839720e50476525800714b2298452982311af903fe00380c7038a16f452583e107ca076c3fc8987046229841cf8d7c818f031c1f38bed023a4ce414180ff1362087410985a1000e17fc30383e3022a043c3a085470d1a202440a93831e0618549a986fe823b031c1f38bed004e006c06c80ff018e26c410e82131672168400386110bfe0f8430383e307ce045408785510e82151c04c81a1101220549c189fd0d1a0f5478189ef0dfe4ebc4e140ff818e2ce42b989b1034e0f9c5f685a10782292c07f89e713ba264c414823924fa123c49985d1023a082c4db411d8b820f8c1f38d1111163e2207fc027018e006c4d8821d034e16841e08a4b0052008407f811d14b226844148231181627c4499816703ae2704105c3d104030c0451741d78b820f8c1f38d110d31059e1f183e508fe122423b8a4e823b031c59c8573136208742d083771496001c0b3811d10522a4c47e81d6823b031c4d88213023a3b2c51741d79352030c0eb41679496059c415827282cf0f44517811d818e1684180839b135103fe0638b390ae626c410e821b034e16841e08a4b000e29cc52989a5040220a4118834b091e030c8be80ff072e44ac62f807f145e04fc64989c6818f28ec0638167048204741058a0f094d082e24e8a3c823b0904521820b0b0a0714063847f02ce0f841f2841718de2474478824908b61abc08e42498bfe18341f083e5017e1b1420f42418416290c06381672406128436b8007145e0e5c1208a3d0b0a105c6378921110a491409f85e103b109062c281af14c645e44d2420b82ce09041058a2f23ce276a120c00713c216bc1dd81e68417059c4ed85af078a283c12041d987c20f941f390ef221e139c7e640c79486059c41b8007004e006c1f183e5254e082c58585e91f3628bc10b824901a611dc1b980c713c2277c4c9857d082e121488440c79616001c2c280c7134a298c06184851ef5031e51783970b0a292c30885ff0c1a181c0ec836f130a031c4e2436f90560dba1b9ca4b1056001c0148021004e006c52989dd138216041cb836f86e22ae2105c16704160dbc52d80ab111a0c044d0436f86fe082c2b98167254e290c3d385c30782292c00383e307ca0f9c50780ab078a20ac1b789e914d6076420b8c6f14fe3dbc462875d2206441c231893e86df02ac1bf857302ce4a9c52185c9000e184401383e100360f9444686d901a62ddc3f793af0fba0dbc180899286df0ddc013860d058e292c05583c5141e1844303822f072e07641b98773119a30041b79329060226520ecca2f072e08bc525882b035e0f8c1f393830a76274c1e488cd110623140ec8c6f028627121bfc20b0ae6059c9538a43000e29d452989e10dae298c6378921110a4b0c055420b8ae6290c525800707c60f94413837f0416156c36686cf08ea298a105ca4b000e0f8c1f3820a8ab7294c1e0897d141e298a1bfca4b104e15cc0b392a714861e9c2e183c107c60f941f3837f13ba20142ad893f12fa23144ef8989251a278a2adc3e307ca1b34367847513bd0dfe1bf80aa845b3d7c1168f78891b209c1f183e713f624fc3ae875f0bba29521bfca4b0ae6059c9538a43035e1e9c0038611004e0f8400d83e5045e0e5c24680d30ab62ddc3f793af06e62304466837f18020afc186830906ca2654994899686e70e5c3d383e107ce0dca2adc30d134112362b9816714960934246855b017e47a22adc397045e00a40108027003617dc8df8309119209b44fc8c0101320dc44e0448d87c60f945e18397045e15cc5218a4b091a02fc2fb887d237e245c4648c6f131230041b2818e891b059c12691e886e7220c4629245123204fc2748fbe82cf059c1b9848d0a67269c18080aa891b0ddc1cac0270c1a1f121b9ca45105a001c246924d124e245c1b98c6f141e0e521b9c007091a292c1f183e714a63ccc52a938306e6282a246c57515e50e56525800714c63ccc0c7837386ca0e5470842d38962458a105c75d0ebe0dca0b3ca930782292c00383e307ce059c1058a5314b2296c4fd8a5713423ccc2e085750f4e)) (q (ReplayFast.packedGroup 6 0x1b407f81a707c20f941f3816721da43cc2748fc101be3d7406482dd216a0ec41dd89d882cf0f941f38167222613c47e580df1ee2115488887ef05ba432a0b3c3e107ca13942738fd101be3ddc0b387ef05ba434a0d3c3e107ca0f9c877910f09ca445a07fc083018e0f9407f81d906720cdc81882d7219903fe04183e107ca1fa43f680ff21e20b7c85a40ff8fda1fa404183e507ce03fc86582df222103fe06387ed0fd2020c1f284e701fe3ed416f8fce81ff1fb43f4808307ca0ce407f90d120660b8c06f8f7481ff020c1f2845501be3c841728f4c81bf07d499c40c3810606bc063800707ca064c0eb85a1034e030c06f92a722121fa407f40df83260f841f281e701be178487740df80da037c1d88a1c83cf0f941f385e1221d037e0d786d7018e28f4250899f01be01b439885c3196a292c00383e307ce12c42738a41270614ec50489bf046605ac1b585e1110e06ac22741a787c20f941f381a70bc243bc272910e834f0f841f283e7034d075e0c98083018e292c00386110bfe1d5406181b78e5e29320d3d0eb09ca441a061c3e5221a178488b408380da04a40418193035e1b5c0638a4b000e18442ff83e101861d540a0872f163a33f421d8cfe82832a2420b8a6c818701b40d780830dae06dc06380070c22030c2d781db0282075c9d78417034e27920edc5af2671075e0d786d70b5e277c06380070c2205049d781a7819217840d341b79446105c50f40c38762064c013801b035e2f5c00380c7036e034c36b844f0186105c51e40c3934e030c7a983a1015506de1d9825a832706bc063806d000e15cc2be85970176113c59c8a2307662792041c0c7000e020c08ec573023a2ce405d408380da020c094c5530e61020e50781b7018e01b4525800703ae20a42eb892b1222020c50f8a67025216d42d987af076608f40da8027003605649b281fb141a03543af82d301ce45745324129949620a406380070c2217fc1f081930eaa29b4397879f025243f20c9c06d143e0f441d88a2f0326277c0da8c4c8107292c41485d7125625940db81af00da105c2408a230406284c0ed808313ca079c3d7883507621fd4394878307a20d9451741e7949612040d780c7151232fc51793750a65020e0368a23018e001c30885ff0c1a079c3aa8a890d921ae404141e7836a0ecc62641db9426292c2408829018e001c1f083e70b6a16cc836836502b21e0c39489c283af2a0c20b8a68836f001c2a841af831e29220d3c3e107ce08b205dc1a70b2a02ec4f6418f860602aa08ec5890afa2a0a041c3e107ce020a07fc835004e0f8400d83e50b6a107c2f080d302e61c0a063c007147d01b60eb80ff0d7203fc0eb811d000e01b40c78a4b103e031c4f085a314e2160c0d781db036e17fc30683e10d920e7485f41b78bfe18341f083e5036d076e2ff860d07c21b2487d41af93c2168c53885830bfe009c30683e100360f940d781e7076a1b245179115130e35b421880d514c6127488d41af93c217fc30683e107ca06bc0dbc1f90d92107a0d7c9e10b4629c42c187a1035e4abc48b8971263228da0d7c9e10b4629c420b8a0f1529063e063800700da075c525881f01fe0474539858f0d7229cc4f0818f145e0ed40f385b308d2201c92f418fa63247f4926416987ca2c7488c41298b1e10c421d8711251d047607f81d7149616540b4812901560474107881f023a4ab494f8a1482cf363c91d90f308863da2094ca4b018e075c07f81690252168c30885ff000e1d540c781670155063e2ca872f103e1e841f083e307ca0f9c3ae87590eb61d7c2408a11131a06bc0db81db0bc243a4946818e82cf1654397881f078a4ab44bb896526760d944dc8a130a76059c508416982d201b410185a313b5080e1f183e72706001c2a341db87ca076c95089170bc225c488684470fa1076e2ff860d082e10ec218818f0d8233f20dbc3d707c20f8c1f2911721fa441420b841b07d62384202416981fe075c2ca8a4b0e5e18442ff8007018e1d5430683e107ca05a488b90fd08761b24893416987c60f9c9c181d714961cbc07f86110bfe001c063875507c216ec2d98169041a07e40fa8fbf0bc60e6492f8a2e82d31b5c0b480ab111a0c044d341698b2a1cbc40f816714ca31bc48b8971255a02aa0b3c5950f420f841f283e709624b0487c9113122e10ec4b887d081ff292c0eb881f0f4218442ff8007018e1d541e083e307ce059c0db85a314a6295c39785c30afe03fc9c18a550eba4164960891b122e23142f085e312ca25c4246893f0f021f4452d86cd0cc61abc37e40ff800e294c0eb8167036e292c2d18a5714161d7c07f8a550a7615fc2e1881f0f420f0453e836b267625844b1893b12b227ec956816914b506de03689dc82cf29640eb80071496294c055811d8f4208ec56340ff85a6243c96040bb8ae606dc101406d838a18442ff8007018e1d54525802907c2006c1f381a702ce16ec0eb87a1073e01b452b8a53023a409405d81650a762952036c1d7073e1e8406381c5000e059c2dd81a70c2217fc3aa8a4b03b609040eb839f1496207c3d081a9000e29cc1188c6900da1abc05f80fe83b7207c1f083e507ce1cbc88b912321fa1f5421e84e7193e25e20ebc0c71499069e0d3859b0b2e29e20d3ca610b32294a0b3c1a7038a009c00d83e507ce075c0b3880f0ae2) (ReplayFast.packedGroup 6 0xaa41df451d80862a8c0158107116d12e609084e70979018e316804109ca018a03cc079162912de41c87510a390ece0da83b3172912c636a9170893b08f491881fa891b0c040738ab0891311e48ea448580c203f443d93e680030004006814889032ec45868bcd140e2f3a0f0c80d1016089c5a9834a816302c40f04477a3761ed212ec65704ba18c43c8878b226e11d6355831888e7195c157868a88db19dc2f5867488d319645be4007800e4ae2231c00715b1116e0038fda86f7001c1bd4455800e1cea227c007268d110e0038e9e886b001c5f8441b800e1ec2202c0070ed50fae00384b88377001c0dd43e7800e425a1f2c00726190f8e003930a87c3001c85d43d7800e43fa0b0c00702c1053e003814e87a3001c58b4209800e08221e4c00719390f160038aaa8783001c98843b9800e2b321d2c00718250e7e00388c28737001c434408d800e02320d8c00703610e660038bfc872f001c5a54395800e48221bfc0071a390df6003925886ef001c8cb4373800e25d21b7c00723b50d8600391c686b3001c3d44181800e06021a5c0072299060e0038182866f001c8a1402b800e00aa18cc0070c2d0c3618682c91e710c367f982cd1e4508c6118913e8613001c5a991c526ad0c1e4a6886f213d0ba616c82db1ecd08c616c82db1f19083e118820e8043023c01042d3848e2662148c29124c90a7e3d68d7e84e718c432842638db239b212dc84323350926310829e848317244d5417d82fa0c6211dc0b3234508ce00381b724ad00462e18010845b31ec5d4420f904631a2106c613151500961e2802484170dc423942038e3234c2100c5971acd079e1508ede83b70d8c63941d982c607f20ebc83725dd06de0db825d04be1e2463891a705e2202c4d6821707aa0c0c4cd41b7836e28b4638825f04ba0bc410b936c836f0c34523825d04be469a0d7c3bb1899069e1dd8b28832744f480d418f9e360b347f5418585920b6479b416982be0d020b3d32d0f99053600380991d4d05061dc91ec825b195c15792248253149c952411d8e1a04b439a40ff807e18a47a240e981d245a2069c78d0f26206a061c6f10df244da055c64d0c420a24339407d800e1ecc3db9200804f06143b88e6e804309e403e401b8c520fca003c18f0036009c3de80c3000e00842ff860d149220ec06388152481006e00387930036030c93b8a488037001c013801b08fe2924055899f108a1284517928b148902ae52487850401009e06980c3000e008400d877507ce009c08e8129214e03fc98790b101561c9207fc0070036030c1f28129213a283c3a380fe815702ac141801b12aa256c4ae915110c6226c60f8eb72092401c1558eed060200d47ea4129823a283c06980c3000e0084141801b0eea0f941f3861f197625145218a3d149a253404187470ece28ec52084172132428425b8732823b034c061800700420a0c00d877507c60f9c84990910c3e04743a390950e161394399895b12ae236c42789831dd619bc1f1801b07ce4244272864d0cce411c1559002823b0f8c00d83e5211e283c07fc14114c1009e013860d07ca0f9c3da82c7149a26c410e92851491034e06980c31492001c2ff860d10764a22069c01b07c60f84003802120fe030c844864b07ce421414187750f7a1d1c846870b0c3a11b439940c3800e030c010c9f700420c1c4cf402181a6292401086070502492a069c0d301560bec4fb40df8e1627ca069ca49000e1da496b40c38d0a2922060c4ad16ed006e060800701862114517801b137e02642a28a45106208ec5008303149220ec34280e72522322493482bd257e0afc23f86af04c602fc2ef82e9114624ca061c0c10036001c4df899f0a8a2b5c5248a0f00d90306060899f060e27da060c0c1000e27dc5048361018503060608007003626fc4fb9251062e0e541848a48818f20ec34287988187211451740bba3ca1522041c833171100a641f83cf064e05fa00dc01b01560db44fb401b8036001c01380ab06c6282413b802904424b32036c6d9094a053200dc06d00360d8c504406d80360db4003831706b209dc4fb40298ed20d7200dca2f075227fc003ca3b00da04a406381af010618442ff800700521d5405d80df0036292c1f283e70b76030c0698449023a444c07f8f76823b0f941f384e50749034e1f083e5036e43ca061c029000e031c0d780830c2217fc3aa847f105e292c30683e1086210d40a0872f0d92440200dc47f004e0f8400d83e523fe069c5eb92e30862034c7b14029835e020c23f882f15a6030c04180c7000e18441f083e507ce0474014844902ce2c9c7b893af09ca3dda0b3c1db018500a604180c307c20f9401481db164d00a61f283e1023a0f9c876808308fe4a9c06180c7000e1844014801b275e1fbc87990b509d23f040b283d1145e0f1c840411d810611fc95385a1018606bc41780c7000e184401483e100360f8c1f283e7086210dc0ed8b271eb63d849d784611ed2299c27484b11e160df453240c38186020c23f81af004e0f8400d83e523fe037c9538bd701a63dcc2188f6281bf020c0d7847f105e2b4a061c0c70ae616242be819316722a0a041c0c7000e030c08e80c30106031c0368a4b000e18442ff83e107ca0f9c06f8755034e16cc2de87b514561cbc0b4911321e648ec07fc4e703ea3f4206fc083018e))) (q (q (ReplayFast.packedGroup 6 0xc12982911725027e3ca8cf6800b00140ce8980800b0724002809f033a203440b85cb0222056c21382f923ea0da41b8836d081a07443a580c682b700142b98219043e06ba088c0050ae6086410f811102b606be1d9846a82b706742b98219043e172c2e78427081a058c87b81ff06d20e4c70b8d190af2341a088cb85000b06742b9821f0b96072408881c90ae6086410f815b03fe001410081af072606742e5836906ce385a206cc211ab50da6670857919d10d9e0ce85cf1a3215e47264201901a47d20e8cc510af23122002c09f18da06742b9821f0b960014088c1af06cd00160888189013e06742b982230b92086410f85cb0b9e13740ad929d034a07fc8e4850d0086150c0e88db3194a37847488e310776001443588df23ee15e468741d19032088c406881701320da438291490daa0d720e4c1d1022306742bd8e4c813f06742e481111aa210fc04f81c50392105c1004111813e067440682190b9615ec6a5830307aa338204fc09f022210340b18427833a17242e583671a9235542bf8d3e881b044404f8159013e04441d9c573102620341dd81630fea1d1c914436786ce162c2ba8d4e86cf35142bc8d3c85f30d9c5b84111833a2f9c0ce81cf06062f2a04fc5730432087c04f81fd022207460ce8bd0839f203410c83d4822315cc10f8219013e07f40e885cb033a0ecc17c81110b92173c0e784a31b8107462b9821f0432027c0fe81c9022206742e48d5117ca07440e78db9076e10fa0e4c19d0b92172c0a08d551a92161c5f24141884e2fac2bc8be28223027c6d68403022218bc36286a528ad04461708de8813f15cc409880d0392027c6f481410fe21fdc19a81108283072404f8de9033a17242e585cf1ab2046435a8d39090e148204fc1c90b9606742b985c9043e05042068d59086635546a4858717ca027c21fc30319c510ce2e485cb033a15cc0e48141081a35642e5819d084e15cc10f84330af22f8c04f830319c110ce10f8beb013e0c0c67444278af6164c6a7440d902620342ab87f0828307242e585cf239215cc409880d0282103474c84270b96173c8e4819d0b9204646ac86b51a72121c288440d83920504206819d0b92172c2e785551a96352469984870866353c35a84a31d4110ce2b98813101a109a206c57310262034754840d084f1d443f84417902615cc25b440d833a17242e585cf0232356435a8d39090e16fa0a0c1c9033a15cc10c821f0b9608040ff8141082e3aa42068ea9033a15cc409880d0fe23aac3e484ef1a8910362e5819d082e0cd416d8e00828308042e585cf239206742b988130b923a4c2718d3d1a7e35042bc8d45028246ca0e4c5731026203436381c90fea0eec20644178aaa138c69e440d840207242b98cf30b96173411a84db17aa146217cc48717ce15ec6a54201833a172c10082f90b1a330217ccbe30aea2f8211ac60b0bfa1b120e4c6c70d5e172c2b98819044a173410c821f0c6e1fac36281ff0c06182c3528cf326d6136c8ec81c904a609bc17c41c98ae6086410f81ff0b96173c8e4819d046a07246ee8e671d1207449b041c98ae6086410f81ff076611840e443b3833a17242e585cf1a6634d42bd8bde839317242e785210ae6086410f81ff039206742e485cb1a922f942aa81d11cd5072633185c90b9e16fc0ce85cb0b9e15546a58be31a661b3c0e4892c846b39a41658e2e833b06741d985c90b9e10342198439096a08d40ce840d076617242e784a3088210cc5ea8dc0846b06742068439087e08d420b8c2d1d0106762e585cf288a0674213440d876617242e7840d1cee1114288440d876617242e784a3082e3a445ea844d1b7d0fae31c86c487672064406840d0dfe103440c880d0e0a0ecc2e785cb07d6109c2e4845908ae39da22cc3b30b9e172c1f58427081a000c02c86e10b92114c30f8dbf094a03c40848da3006a0a9c338894710c60214214c05f00c203ca206c3b30b9e172c1f58427081a23ac2148e771d32111437b8e90881b08d46df86f7089a3a421d9c5cf0b960fac2138433088210fc21c83b3081a1bdc11a88eb1d01103640c880d08b10ece21c844108660fac2b98819101a1bfc00185c90b9e157c6dd8e79094a04246cf856d1bf603840e9863b009a0a9c07883dd043e1b243fe83b31c562e7412b80ad1c5a00c42e685cf26d6103473a8061010a2e3442d8e6510920c9c08f8e4087673ac405983b301b115b60848d9f054e03c402c86e10c4200cc90e8e7500c24f922afc5c90b9e2f5422b8dc088d70eec0ff44698e4e0c6222cce791b8223ac38243eb87d6180c305860f06fa11642e5858f0aee348a22cc3eb0c06183c305837d0b92172c69085831a51115ea3484a488971c2c3868e7b16e639021f5c80d033a08d41f584291d3210e4740442988a210fc73b4417882e112c21f8e90882f3a642198ea087d717ec307860b11d60faa11ac2351b92110474c423588ae10fc6df419d8bf6172c2e791c90852067411a8e8108ae36ea11ac45108a63722100c5c90b9608045f98be50afa2fe2100c5c90b9631641008d3e8417172441b87af08d106ae0d5841708b223b4479891708d620042af416b846a076c55f816b04de198c834820a8ad7139c27490bf2362439a2b4c043263d159667383031aad156e3a4873d063114ce0f680a48a4b3d0405143bf9a5e) (ReplayFast.packedGroup 6 0x39e4002803d101a172410c85cf1caa0f544ce83c70aea3992088c819101a1c0c73c8e810dd239e42e78053121639d407c8e7709223a0207cd3dd288a39e440c8225101a172410c85cf022a223a07ac819101a17242e794450245037e327893480c7109c07c80631b764f7473b8053000a00f440c880d0b9e000c2208e5f12163a0473a80a71cf21bf426640a78a1a014a031c005007a141c07c80a7013e003c01b8062814f02a4053829480c7001401e84fd01f239ec0908053121639d404f825300d23954001829304aa0f7c42488551122228412489d11bf60d241978e4080a7018c09380531b3e03d46c880df210613742be40df824e0a5c06f40f5824e037c14b806300a6367c07a81271dd2420c21e85211a26368a029c053000a00f42e485cd25b103d6002803d0a0e0562029c77501ea17242e680530a9103d60318005007a1374283850509e6157c6d5870b1b49014e3ba8063024e001401e922f0a8605c46d280530f2a45546d58d9f0a421c2c23540538eea018c093880d102e000c3cc819d00b2014c97b80411b3d018e0888005007a17242e581490b6616d40318e8b28d603d2031c1490222037c093829d006606fc50b889910c6018c48281892756115a031c0df024e0a7484185cb0b92001401e81490b661ef42e6806309e2502450b889910c618b40198005007a10349d5885702e21ddc6ee41bf8b961724002803d029216cc3de811101be049c14e80330b9a3a0c225862b04ca226444b8863129a1ccc3ba877f0a96000c0c481bf275639d20a4c11101be049c14e8005007a137428485052106376c741818b02910de60e285b68293037c093829d09ba420c002803d0c562e5c206800d0852018466180030a2e06fc2898ddc80c71c2c0314111824e037c28880f9000a00f428a813f02920de421f8003001e04446dd8dc90952111c6e0443f800a00f421f85108293001401e82230b9217342e585030fd21e542db8b470a950446088800f1b75049e0a48d9501be001401e82230432049c2c0813f031606946f387751bf615ec00187951c1207244654581824e1dd40a48d951b9a147c2c080030f2a45547048dfb039213946ba41278292001401e85c9102e160c00181bf024e37340b885090e81161e7438e008b0705246ca80df000a00f411185c90b9a08642c081a51b9a152c0c585050af516060a48663027e003c1bc8dae8aff0b646dd457d800a00f40a48d950b92172c2da81f905ae36721bcc00506f200f22bdc005007a37ec30f8a031c0213f45b98e09090e37c22bcc4dd210515de002803d14063a7427e8b731d46121c72344a98c5a10a41508b6b01e212a22bac1f9086515ce46a88fb231215b617e8494895318b42e485cf00b20a84a088893109e4ecc254455f829236546cf846b808211aa0cec1490006067412945578c5a280a233c5cd0b96119a28fc005007a38040b88dcc8a0339ac5b98e3e88af34ec741862d0819073e14c908281bf086411180df027e0694002803d0b9217342a48507039d037e0a48df31b36001401e85c90b9a375428480df0a8d10360198b4881bf001401e8dd502e2396c0198775081a1e548aa8e6301be3952206c0330006016415092f68293147c0a481590aae073e7318005007a17242e684f30a12153c72d8dd50a0a1dd438588cb1ca9052622b82a3039e05242ab8b24876737847518e9d1d2e39e20e7c159000a00f42848505076613cc22b855709ba147c2e485cd0316073c20644578aae17242e6854f0a3e36ac002803d02b213cc6d2870b0a0a14241d984dd0eea11aa0e7cde31bb61c2c5c191c282930524156822510320bda0a4c15909ba147c002803d000603840a4877f0a0a13cc2af414981c2147c40b880d0f32000c0e782830aae056426e8005007a088c22b818b00622d64280856d1ce60c9c1ad8e51167a047c1a4814901e621b442e869c8adb0e841d18b1b0b622e62280c0e108ae062c01880030506187490a930901e5115e00180590a3e09a4141815909ba36ac30e856d01e60f6c22b8d9904b21c3428044578006147c6d5861d00b20a0c0ac84dd0622115c3858cef1286255a2b6c0030a3e36ac30e805901c209a4141815909ba09542b6845707be1c2c280ccef0a02255449a86930d624eec6d4456d8e1a0d246a6915f19dd157e6d58e831d56048469b455782b2001401e8509245d0566002803d0b9217342e5946f02b21522290cdab1b4a13946cf415982b216d228fc51f084e000a28fc66303a6144610c8223034a0492271cd89063112de59b8cec896b047c1b444878c524982235cd9f238636aa22ccb731c49115e2e685cb1b3251446d2444d800a2dbc01e4441800a141c01e42878066017c1438086887f145404f40f9800a03e401e4433800a00f42e485cb0a3d109e002803d0a0e027a20bcb731c791036731840d1bd5028603782af0daa150c050440d831636aa1d9c3b3007e00d46c943b39bb600c46cf436da8a23a221b4c03f029647cc1f7436781ee1bb217ccb0105fa319214ace77171638aa0e4c70b0e1a072470042918d2a1a5c6ff8b8b1bdd087e2e685cb1c8a514474942018b9a172c72794511d5107461fa92c9142d07265b98df0835f0454897419d84de17d414a8d9480a732cc31e82230b92173410c91530a92014c0d2415b9c8a391c2308e428223)) (q (ReplayFast.packedGroup 6 0x11fc40c880d0e06342a031c0bf00d211fc11285c90432173c37081ae80b311647194001813e000c0008b8b288a4f7402c82931c4e36dc16a8e6080b300049ee9445082a094c02c8ebb1b960b54204405980060b440328037007e000c031933311b225343bf8cef0e160162032c00127ba51145c5803700ca01640338189090e105c72d4059800251140348037007e000c031933311aa213c30f80590cda232c372870d0401019e002803d0eea48a42798dc31c660b5475440658002105401b803f0006018c99988d9129a237443988d31206187c029807f022100060348037007e000c031933311aa213c30f805900ca000474c86e50cda019c1298e9b0efe3962088c1210e1645fc9788ced140612e411592a302da4a62033c003051e027a000c003013e014c000806701e60a2407ac90b1bf9019e032800100ce2064406806908fe1bf403185cf0831019e0348037007e000c031933311aa213c469884b00b2027c372866b1c0e02ac079825308c23aec20388cb001617cc456400180d200dc01f800300c64ccc46a88fb11ba21cc469884b00b2027c02986eb051e03cc15c82d108c2101c24a800101e2062463e4065813e0a0c02981111e0203d4001809f051e36140348037007e000c031933311aa23ec46c894d11a6237c425861f00b2027c079825305a2118470484070392002c006806700ca232c39b842106d219ac2cf84928223027c141811101ea37fa088cf0100a503d60018069006e00fc031933311aa213c02c87ce80c700dc001861f00b2027c141803f00d2111c224843100c60fcc46a884f01be3a646df92330f9e052206fc03700d21124223944527ba3722053c5cb0b9e3aeca218e9a80c701a401b84310892027c168829300c5027e01b803f00d2001401e85c90b96037c8ee809f0006187c999932307e610c4a2d84dd09e216cc9ee8e990fd23a6a04fc0df014e00dc01f811107de460c26e80f5013e3822088c11100a5037e053805311aa213c06f81270eea0494001811182920ac4088414980d200dc21884470b96173c70394431bfd04960928036824f044403480530b9217342e7854f01323452088c0690b92173c63040df81be049c07a8110824f23544278069006e000c02c861f27c5049602c920a8223029c2138e0881bf049407a80de81f32bd402940df824a029c08880f9006e18a446983d900a607240938e07052205241578ded04aa037a0a4c0a7039200dc31488d307b217342e78c3b187a27d42008934824f029c425806900a6172c2e794431bfe118427d8ded055e311a092c8d5109e044407c80370c5201a49f380028223242c02940f9806e18a446a884f014e01a46fe80f5000601649f140f580a60ac461c40a7806e285c44c88db0c5a00fc03491dd26463ba40538dc908624f7474c40a78b9e172c002803d288600dc03490831dd2137427884311cbe3a6a050c2b1246501a601b83e900a6001401e85c90b9a01a405085470a9e068426e850709e606241d940a1806e001401e85c90b9a029c2a3854f0a0e13cc0c480f501f204440508dc31d0e372a088c0530b92173c04c84a481f300dc72d8e871cc5028601b803b01ea029c02985c90b9a153c0d0854709ba001401e850709e6062407c80a10006187c5018c150d520cc40e683271cd5028602980a70b9217342a781a10a8e1374002803d0a0e13cc0c480f9008e088c10c88170c6a028207ac053014e17242e6854f0342151c26e8005007a141c279818901f2011c1118219102e100c6ea86350562028634780a101e903e607c80371b8636bc2ab8dac81f300dc07c8dd522ae373207cc03701f2161c70440f9806e00ec31682e314061aa41738e6b038a10cc75440f586ba4dcc606406981f206243ba803707d2014c002803d01ea150c0d08069095e044450184e70c4a18a41d98ebb014e50ca088c0371bd63784272812680d3014c07c8817101a03d40d085430f3206243ba85cf0b9a50fc01b83d90446172c0888b7309aa134c1ad811b00461c24305812d085e05246f58dd51bba37842338dcf1bbe029c12c834900d236b41fe803b024905262e785cd00a650fc01b83d9007e232c7478ea31cc639447118e9b014e09641a480691b960c4c092c0a910a1044601b8005007a17242e58eab1bc618a46c0803f09e21ef41bc86a881eb03e40c48775006e014c002803d09fa1e54001825300b2187c0d08403007e15dc50180a701ea396c6e18e93052610f499340f9824a1dd401b8005007a20342e485cd102e1e642a484dd0a1213cc07c81111bc2378c6f58127814e1c2c6d6803b2385044601b80530446203410c88170222232c3858e5b07aa2cd48ab835d122a0722088c03700a6088c4068219102e398c1ea8b3522ae0d7448a8e0881f300dc02982830562420c7008dcd137a3822031ce5927ba36da01bc03700c6014c002803d101a17242e688170a0a151c64d8798806f014c40c880d0b92173c07c81111bf6128c01b8af50dfd00de07c80a71b76048c6ed803700c63a0c002803d286613cc73d812712b621c4650917f1cca0714219412781f2048c002803d014e50cc26e85c90b9e128c37b800300c63a0c2258cef1ca9048e0298005083a00f2088c0f9014e15fa07cc0f91cee39e40888dbb086e014c4858e7508c2089410c85cf022a03ec57541118222) (q (ReplayFast.packedGroup 6 0x4cc02942b1863e0aa60b983bc83b307641de42a1883615ba03ec07d00b10a769898e4b0d1d0a560c582a316610a4e3bf8cef054a255c427846c85230d8c1b88c90824b04949b5428f851e1c04475919d02250a3e5ea8639252d00f611f80e7007a043a144c217258909c60bc8052829305ec11e814922ba069404b83e282a305440ae823284a709140738052837b0b040de92e905e904c631c8462816b41f419c90e70efe187419690790e1a2c4c85f80351aea3b3405a84dd09ca438482890db0262094c09490c884a700d43bf861d0552192c90a83bf0c92094c28d8f5709aa10f42b090d084cb146c2938d2f2191098603b807300a5097e150908284bb187c3258cbb05fe19b212cd0e709e2420a12ac4f1123e47cc00d42538312062c3bf8fbd04a6006c46a884f241617c48e1425389ca13ac86d84ff21c10926642836b16c908ae11582491fb213ac7e1424989be13847e4422b96863f72113c74306f505b632b812d0dea0dfc18c876d00b10416086810502f24944029839f02da06bc0d880b9038508963ef86c884471da43cc421fa2523b6a10cc10b01e9083e31783731f7502360bc808d01a108060bf812b022211d2046c24b01ce4a5402980b9026e02320fbc75503ee1c5438b86f30df601620fbd0530ea90006000931e83eb00042b441eb800214720e9c00104b9030e00080c281a7000406941d180020c220e6c001260d0726000934c837f000426c41b380021f720d7c001113d0676000845a832f00045db41718002459a0b7c00111e905b600088e682b700045844159800246da0a7c00103650526000814e828b000445b414180021c72097c001226d04ae0009262824f00040cb412580022c1a091c00116fd047e0009194823b0004a0e411180021c7a07fc00103d503e6000936681eb00041cb40f380023062070c00125f901ae000806a81bf00048c340a780021eaa050c0012441027e000915a80f300041b7406980024602033c00123590196000916a80c7000409540598002206a029c001044d00f600080cf019a0d2c11e80e7044e2c141f182791c3100de41a86850e8e020c407876507c21fca008c46100c2240424a400f800201e4207400597fe0502001c38105e9000600080050006048c6e6400380a600040018af5001d001616c80038002014c2e485cd0006137400294731b5900160008069006e014c2e793dd00221f1c0028ddf1bba10c4230803d1dd215cc5f4403d8002014c57a8dcc800b001401e85cb0b9213742f6401189ba0004002803d0b92172c2f68402800700449ee8003024600dc316800100d2014c2e784031bbe1f1c21880631bb9000e000803700a6016430f86250c52000c0328dcd014237a2032c053000a00f40fa8065056248cc2324065800a00f4703937b1c1101669ee800100d200dc0298005007a019c001840301c205246ff83ed11a6236442588df129a027c079825308c2382402c80650e69027e01b806900ce0004070814907da234c42593dd1bfe014c27d80f480cf173c02987c727ba010c0008069006e2064033812d068e027c0a48dfd1bfe373428f83ed08c2234c45488df0e263b446f88def025e02cc1f3409f80a60abc8e640678b9e014c3e3809f00ce03e46fe409f81f237b2033d3dd00a62bd40348037029237fc1f6918f09f50046000803700a6001401e8223102e36b40088daf03a636dc19c832d1b960d6c6da8629025a36c41a4811d00cb1dd40a24011800201a401b8053000a172c2e7862d00223724a21816f1b7e1f1c2188dbd00c707441fa84610ae5004601b80410c5a001401e80011b5a05c46e180690b92172c223896f11b20b944a68db907fe07dc25b8dca8003019403393dd082a00440008053014e372c173806280cf00dc00885cf00a600043e3806900ca3a6c747843108c2340a032c4270001018e57a8e0880b317cc2f88110802301a401b806300b2111c21880df0022087a031c0370c5217242e6870b1406259c465405980c600dc314803f09e20fcc46a88fb11a6237c42585cf00a600043e3809f050601a423f85cb00ca00441008e43288618bc10f812702b613ec02c8e0d04be1a9432b83190e12232c3ba923d0dc215b2008c0370c5200fc27883f311b2253446e887311a622a40008663013e014c03f85c90b9a172c3868487023e03fc1fe891f062a232c39b83c3280608ac40f801122ee083c6b7406591be212c2e7805300021f1c03485cd0b960984188945104023a24a21862f043e049c27d80591c361a94096865706360c62031c0370c5200fc27883f311a6237c2e7805300021f1c2e685cb00c6019403382570d2e049409393dd28a5049e034847f0b9a172c10f8ed102b611841b64125806e18a401f84f107e623644a688d311520004331809f07b21c34243811f07fa232c39b8935103e09c4811406780c600dc314803f09e20fcc46c894d11ba21cc46988a9000a019c3868487023e247c18a873704561a42033c065006e18a401f84f107e6235c4a58001013e0a0c02c8b8b043e1a5403386bb1b021b843ba868e8223506c211406780ca018c01b84f1000a00f43e58501089a07140fc944f06d1019601b8629007e13c41f988d9129a237443988d312060004331809f00a601fc090870b22fe33b450183070972232c11587c322ed018e03186af00d2) (ReplayFast.packedGroup 6 0x1a940db81af0d920cbc08f87af0fea197c18c811101c24c740e080d7111a15e42da41af86ba18dc0c2828f01663ac40d78389036a118406c41af851e004408586370bf2061417580b31b163ac41308219068606bc457435d84be061416b828f016600446c5845b057a107214cc24327a50676668830115c100460c2828f01663ac412f86d90dc21a9416b926d0e0a2104008924b22e24d0c210821d042e4ec436480d71b6618642fe804b008607fc64c8299033a413444e8ef085333bd48278b8721a906766d9804327f2420c26e85b30f6a485c29384268023097c36c870524da06141478eb10dc21a9416b82eb0d92186431b8639053206741ae8ef5217a4354872803301fa00449a285531dd2111486f929321b2139438583f31c52234c00684be80233bd401990d5217a433c24484310022431a1aed26d0d4a1b2431c8eb10db21c14175819d01660a6431b8619108220ec96f86e106ba42dc77890c1006603f424290b323aa117c240811724ce08fc06c804b1f624de41e1448195ce2b245718ae915ba1dfc70a43c38ab20b445b589391132225c44a800d0be223fc4a688a50b3a125c39b90dd061d0d7675886d90e0a0bac0ce8299108220ec37083c308f60d74213cca51de6109c86243c39d621b6438282eb033a0a64420883b09124d140e0815707860d76933835c8787210440380d706d3130408e832d847a45720cec0b3036e010c0378db30056036408381b907ca067489880f903c20b9214cc297053641ea147c25f0db2061435282d905ae06dc147924b22e645c49a18f2f0582087410b828525f20a6431786f50dee0cb407083190ca619548d490a906d22ad41808c2885330b5c16c828f1e5e0a1412f9343030a1a948b986d91eaa188432686e10ce222744a08ec522a2307c7a58d790cba0f0a147c25f0db2061435282d905ae06dc147862f0dea195c18c812f02823d647a886c90f7a0dcc03487f50eda04b47628033053223a427284e91e924c0c784437f8dea18bc35286570632044437b812d055e05b434682c724a24dfa147c25f0dc2061435282d905ae06dc7aa829b09020a3c90e8f4b090e1afc1978f590c424f844a4889b05a23c241fd837e890f188414d86e108ea3d2402084b327c10a3e12f848105ae0b647aa81850d4a49b479e848f051d120616b82d91eaa0a6c12f86d9030a1a940db84910f7a20d435f926d065e3d64243827b06fa0d640a087f51ea212045028f48890332b493f8ebd09023c22249ce3b06f9121e243825e865f1afc41a80c30fb60cba248c2d705b23d5412f82d705b2061435284751e923cf4247c04105361b8436486371eb21dfca3092f508d9121e14d841c88eb18e4364441d95620c046d38c2484bf061435281b7083a039c233825f0c5e0d4622c86c284bf097c0c28eb1083a039c352847502121b1c08586c50bf218dc15e8350890313a447444659a360c0c668435188ca086c7778351207511d612f8185083a11d436382bd01663ac40db8107078a0cdc0e68133207511d617680b3036e11d4021810700de1d841f3834b039911d68de90aa88d7039c083806f0ec248941f381b904e1097e0c286a51d1a097a22cc2ed0cae116212fc41d01ce0614352846705ae0b647aa841d01ce03c40db846b04f611d4762823502620dec7a48f5903ce097c7a584e5254a149c7a84475883a039c235827b0c420a6c16c82d7036e02548bd8f3d1e92010436387bd046a0dec7ac877f28c2331444b8f4b129a1ccc39c870b09e23d4427c8f0888d7107436393012155119e5c882f688cb02cc07c805301b20e24230c04b0685116e14d82991de91166343845787ae01e220ec41d07b23ab2225cc2b0f8220e498b441d85ae0b6420e9343087e3d3c219c433095510760c282d905ae0bb420e8f550c5e083c32b8064883b061435282d905ae107416c82d71d5a47ac22584ad1e9d113636189cb063220e471d444b85361bac5728d25091e3ba2220c7e1025d10e61e6926b042e4c8220ec3eb1e91061616482d7250606149d89063083a4a4494291a7042e475497c906108722f1c37b888108c22b7c1808cce88731b845ea905f00824ec4831829b0c960ff4218843920ca3044833441d883a4a0c2538881087f44bc219d1eb1d5910a66c686c4884f18849f0926f1291108602780d4883b36345c892948833038418c8653023e1b2220bc8eb201910563179427031d103e0278db2881b04bc18c440985960b7c7fb44039ed6403a003c5f90c06181400392fe88034044230900e87ff0e9c66e43fd8c3e35a20c7c18f05960b7478b43f5a01a0b2c7f643efa0320b7479443ed854e187c44e43e18c3e50dc99143df91d642fa147c28f1e910f6606b92fb11690f0e08f8e04877f4bec06b424b849604521d9cc4f21910e96377832c873f18bca134397848a04521bfca171e910de6807836f8a564a921b6c0431b650da67a68f4b08c23d3a1aec5790aa10d26088812f06790d1e30f843108c200241f843318636336a197c0a10631066e0cd8052865b06dc33d862f0dea038418c431b8c5e18dc794877f1e590c565608ae706ca2b22189d38d1e4d0c263ef8122860f21149ba868e85cf02e41d242e58266061a012c02509010b8e5dd8b3b16f50b3e16d82cf1fe90b5629a85311012203c40a8703029d0b463158cb68573))))) (q (q (q (ReplayFast.packedGroup 6 0x3ca479186eb05da3c641e381310e0a4b7c4208ac915fa335a098c00b05ba004478c8661031e0bb46b286a5036e3ab493583cf089a4834696883f06360e9c5ed40cb8e0e3c82020c63706f61104361400b8082004400593431aca032c37b8432819701040059343002235940c786a5202610fc36c91710dea02a68b9821d262e0e941e140418022002c7f190190c9a4e4c9a18f1b1aca063c02081bf0866403436c91710df245ec98b804900bb0adc1e14041a686404c21f86d90e0a2104652402f8c5e1a941a8400b8022063c6b286a5001618bc9e6801100823b5c6b2818f0d4a002c31781b70cae0c64176802f23aa4a9499f84050f6601a42268eac805f00448098f1b005e03dc0c7900f08f6018402e808510b6212c46f80cb0bde1c1c8088401015210dc21140cba01e00cc203405d80220a8c7ff404180223594005862f00821bdc239404180160abc03880111aca063c0db82ed202611ec1bf843e801700440c782ed05d63c6c6b286a5036e40640208ed7054e03dc017800b201a18e408b84750d8a1b8437c835d203a18747b5900f0cc2272c9528e3b0261002e76b80f720320a9c6fa8df707d2002c809805b201e4acc7678adc80b7187c1f4802f00c20214376885b1d9e212c73e87068017187c01780f7054e1bac224932316621bb446e88d50016017402d8867114e213c47d80cb061e11b424c822f06e2300470888cd038e0842020c0111aca01040c8cefb2019045e31c805f8d8a49b43644041802240640c782ed05d63c6c6b286a500760104809805f0322403c32581bf08fa02f492d811715ba03242298aa9202e169c1c48b811df22b820dfc03b07d210cc37083fd035f1c1c76741918076187c1f486a5036e4acc33091d5254a4044767845f01520fc47ff88d311aa237c42784230bde0ff433986e10efe3ab480e86370899045e18280c507f9017e14182fb05fa0bfc5648ae50146210c92e40418c3e1bac07d84492646235442788fb092a117c02093e123aa403a020c45f050601c4019c7070801004616b82c905b60b640088f5720d602cc019804101ce017c92582f7259a41c49cd82b300f720440db8043020e023c1e283d10719017e020803305b60b5c164801120d60b647ab83df01e218b402f8ef70f3a045c1d9865705da039c90e807b043207a40e992b6822f017c3ce8ef70c5a195c17680e701e202cc86b8a33022e08fc0c8933f22ca0b0c06c91b500961ee40f4838d0c621c6c91a4191a3aa432403086ed08621c1c868405f85da039c059804300de041c1f380f501e63ef486d81af052e41f2020c03305b60b5c164801120d60b647ab819126864144142805f11d642fc020836d1dee10cc36c917122de1bec8649317183e238c1e188a10a36316c43188db050e253c0c484dd0a99017e86b81d120a20a14059862d06da3bdc02f80fd0dda10c431390d0832302cc0db82eb05da195c055879d032223ac85f908309ba035c9fc80df1f7a07a427684e703a618c40fb90e121b61a1c41a85a9037d06460db80b305d60bb4055879d21ae06440e8c40f217d064677480b30862111406b90d121c2037c35691b5241e44e4216892303d2169c1c681d30c62241a055c043055e01bc9ab81d1013500ce16d82d70022438c14d8033268641440c880e705ee081c3ba81e722a2250405541e7884a307c77b8f0f2191064600882db05ae00cc82890e3059241ac16c8f57081e42fc0c88ef707da0c146b9419185b60b5c00882d91eae0b24835803320a238d416b82db21c6188414d82c920d60b647ab90d70dd622741b68ef6806700cc16d82d70592004483582eb21c6188414d82d91eae02cc0db8203032242fc02781e7021603640e29279259e17ec26e88f9036a098410c802b1f7a046c2ce41e7809e4a1c08b419184063bdc07882eb21c60a6c0c8810b03ce02c602580b083cf3ef484181e709ce432409490da8163086405882608323080c17590e3053602cc86b8117047e0644218844501b24344870804b0d5a4a4c7de81af21b506461f4819084070bb417590e30c420a6c05981b7008601bc1f38107023603d40798fbd21b603640e283e303fe15ac2ce41af89ce420a019c2db05ae004416c8f57059241ac0d78701081e42fc17590e30536097c01941ef9546074611e81d0835f0b6c16b801105b23d5c164906b081e42fc17590e3053606bc019cef721c6035c06f8fbd03d200cc4989083112213b4273884b21c2436c0f78265040507a612c8fbc81bf02cc06f81e900ee03d20d7c1af04bf0b6c16b82c9002241ac16c8e351ead06be16b801105b6438c86b86eb059241ac16c8f571b66010c7738ef6830b061c0294011836e0614352825f0db20a3c75880110c5e1bd40d791710833087420c43c385a2123461242d185f60bf456441af8dee1bd43178eb10db21a940db865702da0c640708a33036a035a008c185051e097c0088bd5035e492c06b8db300960b421c4c63727290b468b8821d2686492c14c84a4835f06dc0c286a504be0044147835d05ae02cc6c5845b035e42f486080b31b163bc401986210dc20b44078921d1ed642ca168c0b31b163bc401980d71b66071402582d11f610d7631b832f0d910b4631082d11132224c438884f22fe4f8485c8129216506be16b8185051e02cc0088d8b08b6097c37c8eb10db2) (ReplayFast.packedGroup 6 0x4b2c3638b53005a016e36384ad094e035406b82430b5e4a0c077804b126e03e4758402da602021a003c009000e00b436c8b5308e24a44083805a805b001c00492cb16a611c45a9804307ce041c94a8eb1039a06e4099903b0d8d001e00480070c5e195c01686f503222f5400880d7037e03bc1758075276222040e083f4805b001c32b862f2596083c032400780122f5400881e90dc21b645a980071dae40348099019006a03f430f82a7090a403c8ea845f267e11e4941811705864d14222805f035e154c80b863700964a4c80e8f91202a13c400d812124564bc2003c01100122f540f486d90e0a21044038b5324da4b7c0db81f71bb20b440d78007002600b4025820308f6329444090211db240d48168f950d4a187ca26805f160618dc81c42038db210448ea933f08f203bc0da8369268907de0fb83ff179107de1d183a117b907a600486c703d2035c8f38eac83d300249658d8d0d8a18dc5a981af038f012c1a2400b8d5a10bc00585670d5a483c00592eb0719064e00884090325070600881c105963fc47698fef086203f49ae41c19dae404420080fd08622baa0dfc6d9036e4a142318eb1036a03820c8c1b701ce064423141af81aa376406c41918db24a4451980e11d61063e0738d8d08cd02c608580b0825b00447ce82df1f21037e57783031595032e05980df2575016e36c8b5300860f9c0db8eb1039a06e40c08133025a0e344038704807720544059071040e1a7c9bb84550f31002e05986ad241e11dc21740098022002c6b2805b0dee0fbc0db818f0d4a0024925835d00763cb430e921d1e3e192c78d86e101e2032c14186711e3225241e388a7061d032e00880090016016c01d8d650dee0fbc78d93131e320a941e38c24807700440058d6500b61bdc1f781b7031e1a94004924b06ba487437080f105ba403c80e861d007645ec77d802d1dae0a9c7b5403b8022002c6b2805b0dee0fbc004921d05ba403c325849f26261b840c7900d035e00ec66682fb07f9016e00480e7002235940c781b7019600bc02d8205010f0af4855405b802235940c786a50012039c00580cb00de043402d8f1b036e00bc36282350d8e18dc98090ab012a09dc78c83c70662020c19e8345101e018c1bb405b802235940c786a507d606dc00480e7019600bc1f780f105ba021c76b82a7201a016c8078009002235940c786a501ce002c06581b7005e0fbc043820505ba4acc36286391d9e062668583031999032e96582f6810f00440c782ed0016002408682dd01ce35940db8087019611f436380bd241e496c98081c12156297c81d8133066d032e00882dd1aca063c004800b010e403c1768efb201a00ec30f80e70d4a06bc1f888d5109e097406590ab23d6128a065c1b704f601046c140879df6039c95980711d9e4afc13b8b5d19024e5c7ff83631999002e0048011031e35940db81130016021c36c837f2495021e0088d65082a002e00480e7022a08fc5df8113049600440db83ef00163c6c79186eb171a02a40de86d924da1c14403838d063a0cdc04340a997b20e8466c400b81520024925801105ba404c1f7811301e235940c886eb0c3e112499188d511f6125422f91d5001502a600883ef05ba404c00480e70226092c0788d6503221bac16e80110c3e00ec224932321562354141884f11f60ff49f384950c8a403c22f8d78810f021c6ae83a107462eb2043c011037d002e807864b07c20a947ff400980223594004862f031e1a9400586d90dea021c0549170810f06dc32b8349063100369a1843e801700446b28415001300446b2818f00160b7406580090d4a003478e86391d6645ec23a86c5002a1be40e58087056e0bdc98b83c2810f1a9431c81b70f5e1be41fb832f1d090036008800b05ba3ca406580091d7e00349a18f1508661b841f6400d8022002c16e8f290c3e06dc6b2818f0196002475f82a70d4a0bb40e886e10df20d74796800d1e3e071c9f0400d8dc200d495992a523aa3c8428d849b02523c9438584e51306234c46e88d51206219442784b9097a12ec2368f07001a15543ba80871e4e06246a341e795d20c1469641c7928e071c46d81411306139479241c7806a25044a3884b11b634bc4c18b030a3613742728f0724363c92004c0cb0022002c16e8f291aca063c3528efb1e3a187c00493431e2a3cc4219864d0dc245cc338894122a2307c78f918d1af2129410586c88013004400582dd1e5235940658efb1e3a187c0c786a5036e071c78f81d10dc21be40f393e11282251c42588db06ba3cb40f4845f00122c0c9ef8f0683d3004400582dd036e35940c786a50196071c0e8835d1e5a1b847948efb1e3a187c78f86f903ce4f844a388db27be3044783919f195d079e14182d124ba028a0e8d38f1d59071e065801100160b747948d65031e1a940db86011e320f1c0e386f906ba369c79691e50efe336a0e3c0110cc21804037818f05da359435281b71d5a2e94226809d0c6e01141a240cb8022002c16e8f291e461bac0658ebf01fa2b9436c926d25be04c657483a31591045e1458b928197004400582dd1aca063c35281171e3a00440c7800b05ba3ca40988f1f08f63c8c30f80cb05ba06fe1528f1881974f9c4a089471096236c1a380ca8263004400582dd1e4606dc09893431af2001c21f41318022063c00582dd0c02)) (q (ReplayFast.packedGroup 6 0x3d2479e8f4d0dce10ec5ba8ce506c6323a02dcef721c641f485f8f5721a202d421e861f052a3ef2018c74710661fca00fc04d01ce472c2fc85fb20e22d4c94a80d9058e021403b80f8802341c4006c2070a460e52005c2c3001306dc13484e2800f00340058011268610cc8b8821725f201740048007032602cc6c582b2802300240068031077e004400f8009000e064c00682ed00b600c400586fb0cae406c207900d00ba1a0406b803f08764044356920f2272038491a405b8062001c004800d0326002c17680b325ca01746c582bc807f2b741808ccc806300340048ead010e231c13c8ba51546016a00fc009001a007c1df82df000e00440db8009032602cc175800d05da002c20780cb025a007c01880ab1dba1bec32b805d04ee09e43408c5b0676044418c86ab058601645c6803f0ee5017616886d2807f40240a483c703162d3a018c2df24d24b9441d883510820b440fb8031008601bc0f74031838a186c82090291dba00c426e84ed0aa2151c81f9419065900c601f898311ba5134439902f029604a4090903c803f00340e8800a801b002400580e7001a0bdc085880b07a6492c08482b32155003600380090016039c0c9800d016204b424f8707243a2234989810901e211fc008801f1dae406c807901100621b2c80c88eb201a189421d8295199a385c684401f800e002400580e703260034058812d093e1c1c90e93130dc20bb4085810901e202cc00881b705be3b74817803100c2017432b88eb0df601ec00f80cf03ee2e3408f82c30f5e110c3f986310da9007e81480d9038a021400f807704fa098407c81e502de40fc4a88ffd09da12d2042c28107c60604029407b85060214804885f078e2294187405da0820a9c7b5861924f2186a027cb5106062dd2006c0090016042c08480e701e2001c0c98011001a23ac9cb90ab050609e407a812d009e3ffc76b901b201a062c018862501120a54432843b08a22374808901707e61ab494984e72029013e00381930012002c08580e7272e42ac13c80f5025a042400882df1dba013c0309009205e0f1c0c592a5169e05ec0d2404f8012002c084800700220b7c76e800d11d640a401a86570216039c078819321560a0c13c808501ea4024430812d078e062c45c8375068a1dd495b400d8012002c085810901ce03c40038193016600440db800d1dae406c80c82a70dce310413c80f5025a00c4365900f08de4a9480883e501b2342c027843b201900360ea80090016042c08480e7000e064c0db90ab04f609e407a800d0066013c06781f7171a0b0c3a78319063e347a019c0e704f203d413b82ed016606dc06c803d07c60f9402981ff254a0b9423e9325241d0036004800b0212001c00882df1dba064c08580e7215609e407a812d0062410415380f123aa40bc030808510b6219442588dd281a128c0068707009e033c819861b205207dc054896d03ae0c0c73f400d800e064c004800b0216039c07a80b3036e0364a1083e31729002e0048007032602cc0058043001a0352016c01f07cd0036006800b0012001c0c980b301ce041c9258e1905ee202c03d83d321550036004800b0086001c0c980b3036e0bac176806f001a07bc9ab400d800e064c17680090016010c059800d0e0244d432b82af08d6473c163400d8012002c02180070022003418182ff1c720abc8ac829d184900369cb800d002242ac66c809904ee2d9c64383631ffd0036003801103aa0b7c66c83c72011002e0988009000e064c0598011005a4d0c019800d0db245c43808faf0e06096c1e1916f106a4da433d805d00163b5c20080fd15bd04c6003801120260b7c81b4033805a00240db80e71466386417b881120e24cf41ca402d800e064c00882ed005a1c0c89a825b106a00cc168805d1dae404c07e8ae715922ac413b8ac106ca3ffa02ec2df1dba40dc07e813080673764003819301e200b41768703106a096c38086e1001200440fb8ed72036404c01984170c4a111c145896c8067001c0c9801108be4754019402d805a0174043c6570012001c0c982eb01963ab41e7883f175e1a1a02ec02d00b70af4463402d800e064c17591bd24ce37640168007032600440db90ab04ee016c80d90131ffe1ba4705405ba15609dc16f80a903ee2e34804830305862d3c22c868327b100b68de8086800f00240038e1d022e190401683d900b61bdc02e9170822f492c0c7402d800e00240db802d0c5e07a436c86f5234e45c435284191d6102be9a082f2805b001c15b802d0db24b7c02fd24b078645c2016c007031e231a003c009036e001c02f802d008604246c58db3015e2d4c94292ca80bf18bc37b802f26824a0c94a84a6805b00240038bd5002200b436c8b5300be3b5c8069019006a187c153811701aa035c025813300220a9c0048bd5201a187c0038035022e035c0e286d916a603540258f910df206dc3528eb106ba06d480e829909e2006c12a84a511a63fec22f884b071650341bc8058822f1b84078921d0805017e0048007005a017c06b86d916a60354025811702674a0c942821d042e30440ff41178012001c36c81b70d4a0d745a981c701a9017e36c8b530df206dc07392912626363408580b11d620d7402f80cf036a03e4130818306960604172834280bf1b640db81f70d7e047c32f84630222347a016c009000e) (q (ReplayFast.packedGroup 6 0x36841928127068104c6941912f09560c32096c2bd056a4864003820704f609e40739295036e3634020811b03aa026401b80890d8e1f7c3f283b100b2483c11a87730a5e014c0868afb0311047e94a80e7036e0b04001833702aa0d0208dc1071d6203d40018340822f3e2c75640f985d602240e580530046061a078c0f105b2420c79f40f1a002402c78c8cab1ff103862778f6281b74014164905a81872b9c1828d2a815b14bc2a740a980b20e44088877280b706dc163818300b502261c280b90395016e1c2805280a3014c29781868063336483a8cd6801302e401a40078152001c00480890c6a472c79d805b0db200c406d82f7042e4be402e4031a3a2014431a81b70daa491c32b81d310761da40958031067e01f4355841b0e461eea044c0a90012022402d926922e2492c42183c2811302b40548007001247c402d92691086030c79d805d26c61c1c04480cb98720bec66640c3800e002402d80a90db21c040db804d16a60354085801e815b02a4056934300b61c04934924b18ad02b60548009000e06dc02d9269101202b40238413249201bc8ac929104fe3a9412980b9073102b602d80a924d220d442180ac816f013498a40ad8012001c0db805d03ee039c6a9823f003d02a60548007001218ec05686f72712017431d8131087102b60548009000e18ec34586572086063c22540a9800e002431d805b1952014400b92331b4e017406d8d8d023e1b2202dc0090616231a010d3430949002e1a582528013016c0108f3b000e002405480ad00161a141038da7055a2bd413381b722e2113c10b80b701da05f41dc820880430084056c0090016001c043c2ad249501de1b58b548017001c004800b055a07947564075842e08840a881a4806306dc1ac80308043001c00482ad04ce407a005c00700120ab457a8269036e4d0c7c587cd01ce205440882070dba1b6c1ca855b001623e45d1400b81ce032c005831f04361c9c01085270815016e0038009055a016c377867b04ce06dc8d39171089e02dc070405b800e0024156826704d206dc9a081bc806b158c0cd403397ee035a004c00704d206dc006800900664d0c7c5805b000e2c4c0038033006a06dc134800d1f16079417b82f3016e4d0c0048061894e037c3138b7680b71c0462b86fe806b06dc134800d1f16099c9fc844e806700240db800704d2003414182ab04f609e40198f3b05d6032c907806100ea4b9458987010dc2071c044805b05c23d547a4803507fa192c7a5921d007d01d60038b13001200cc00382ab00c23cec175827b04f2032c90780a904ee01d47568ba5079e20fc02d82e11eaa1b9c6958b6706d6321a02dc00700b63d5a03ac0090066001c15580611e760bac13d82790196483c13b80f103aa4afc03b4061800e00240198f3b05d609ec13c80cb015209dc15581b704d200341e3806118b604b497280f9067205ec24e8b8c80c306dc0038269001a00240198f3b05d609ec13c80cb241e0b7c16e82ab00c207448b2843f1efd01860ea810f047e2e32019c279000e0aac00481b704d200341338b530066316c37f884100ea2d4c0304075836e0bac06a870102160ee406c83e50a9d00ce00381b704d200345a982670066018694a80d4806f0b8c18182028067001c13c81b704d200345a983c904ce490c0a980d504f206dc1f180070556376411f8b9500665082004c009036e001c134800d05ee0bcc10e919104ce113c18e86a5037d00260998007022e099c13481b7055609ec13b82791b4e00dc06192852506087410b80eb0466052c03a80090772046c5c6917b036a021c6d381b704121dd40ff86a3007e07ec0c98f371e963d547a48f4d04ae018412e8035015a2132104ca9b0602080e9ec8b4e8187001c099827b036e09a435280c303ff20ec2ad83d70f31030e0db800704d209ec175846304f2032c0998037001a030a0fdc0c9018a2aa2061c6a525fe1be4061920f0d4a06dc36483590fea38ec952847d182107a60cc819f00a500de13d82ab022e06dc134800d01ce36340898b2d257e2234231921d0df21b240ac80370a9d04ce00381b7007607a43fe83cd02664cd20f4c1b7007607a40f7d2951d5907a60038269284d04867be8f42822f099c0db801116a6048408b80d482432d4c13d827902420f2494a93f883cb0f341e7821725e5036e0db80e705ee41c41ca80db002a011c9668d971b11075e857904b2116428c6bb41b3839206cc3644009871e1edc00441cd85ee113c11080b706420b1a0e3cef705c23b120e2c04d235507065bb80df81be0c041828ce4837f50e436441bd85ee113c10e82f30266464418e943880771b7401d41b99c3a4d5a0dacee5059a3b120c9c3db07ba430a098c9ff1b4e48f202dc13100b505ee0c98b5b16d20e7451c40f981f205ea0c9c2df05ba3c440c58ec6832331fc1b58b5a82f7329c1ce8d00829706dc10e821702c207ea099c63b1769047e36c81b70d7a49b441a835d067e044418c865f04fe047c0b7413185c203dc77b412d836e20d410486fe819706f406583c8824303841e440f985be0b7466540a981520b7c16e8f46810f021c16582dd1e6903860e580cb8372002a05ac22b03162fba055c11106a6072418c40a99e7a0b8483e40899ba20b846fc40879e7a0b3482b407b8b7216f420d8fe480ef001c02d82e11eaa) (ReplayFast.packedGroup 6 0x480c0ea803104ce029419a81b704d20c9c03182ab04f609e417583b9058a0c643938ee1018504d688f877f2239030e061813516ee481a061c0c3026b04a43a640c3a67e329409080c281a7001c05a83a903aa034c15d835f0a49045e24585d31ef5034e0188b1305d609e40188007016a0ea4907920303aa099c0528335076e09a4193833300c606dc1c980d3237220fc8f28229042608543cc83d70ec60b141e4813d022e132427992a5130e1fec65281e71a0e087c6638d08822f203c50c84d281a70bac13c827b0062001c05a83a9241e480c19a81b704d200341db833325ce034c01182c501720c642a8811700f6146208bc14109860f2c0c240d385d609e413d8031000e02d41d4920304ce06dc134800d076e0c9c19992e723460f24163860b01a6045c65e85b8822f001c19a83331905034e09a813900a604f41e58de500b101869a1806081834d0c5d140b580c600c40db800706660c9c1348267001a02d41d883bb241e045c1558e21089e0bdc7c581b9004608848d1813d1ac2030427980d2822f045c75640c1800e034c3f38059028214a42698195018104fe09f80df1ed21dfc7b240df89ce13c47c240c18182037a09fcf0b1e2613947864117800e00c415d82eb036e09a400682670666045c95f8b530299045e003803105760bac05a83b1241e06dc134800d0336045c1dd8197174604a43fd411784d20bac1d8920f04ce453c13481b704f60d641dd8335066614643f38197174601641b787fa809f013c2b28117027e31dc5038ce2822f0a4408b419b816a00c413481b7000e0aec13d835905d609e4006819b0fce01640da814106320b141e480f3049a505a0dac031016a09a40db8007057609ec1ac800d03360bac13c83bb0762099c65e8197021e09342da419b816a00c413481b7000e0aec13d8359066a018c3f888332825065e1339242822f0dac63b40b5806206dc134800d016a0aac08b40b5836e001c0188269001a0aec13d827905d602d47568269064e0ccc0db81971b2e043c5968d53049a0ef416182c106320f2409e84cb09a216da0cbc26716a6464a05acead000e00c415d82eb04f209ec0db8269064e0ccc05a92c71b2e043c5968d53049a0ef416182c106320f2409e84cb099e152205ac00700620aec1758279036e0cd4134800d04ce0ccc5a983c9029a02d43ff928701e502d6003818d066a0bac1998393225a065c2a4824d01e641bc23280b502c9065e0db8183250e014a0c6c3850319064e07987fe831b078c1de416582ca063427684ef2119063684384f1215905967d38fa909d63eb2031c0631fd2001a031c0310c7606dc00681ef006218eca1340378ede1db418c4031836e001c018803700c60ad415e920304f203d40b2818c8293483c0a486010ff5063e0db82c1070a0d2c029418da406050c00383a9011505960218aa31c92478c12381e082a70db41794143895644bc4104133883606ec2b741099f4609aa083c2c70c160c9207ac0ef05d612ac8978eb881a7261c06f40639d5a00de0ea80f500620af404a809901a60ad413b8f05006e041c04780e7036e001c03183c1075e014c0848023030e14d41fc41099c6e0b1a031c2b505da09dc13d808f0132025407381b700c60f9c3a282c10172156c1de8053106647940c3406381ce018c0b2818906821d1c1de4107a6b632e408688210dd6382a01bd35b013200da07ac0d3057a023c07381b7020e063407a80b3066e0594602834081ff0b0c18c40d383aa0af4047809901ce06dc099818d02120ad413b8143047e0f048f4805301a6008c05e81870a5a14e40a940d3828608fc15e81b70266063415a82ed01ce001c19b91a301fe034a0a1c031021205f40a1813281a7034c1a0816585ce0ae20a1c2bd031a0ad4176827704f600c49ad8cb9011e026404a80e720de382c18186eb17922084086814300c605941f385350172065a0a1d35b0eea001c0a5818902860ef48ab87bd0e8e360489f417d85d2462a084c2bd02660634047809901ce06dc0038109020e02cc11d80f502fa0cdc0fc83e501e60ad417680d30a32152441e85e8831b06dc008929482fb02cc0be4189836e0e04161855b068104ce15e80990062081c7c58277026600dc9ad4133840e3e2c13b82bd04de00c404c8109026505f604a80d88267001c1c9803720de3f9c8518132827f001c1c983031c2e04fa0bdce13027905562fd88f882a71fec251414ba0aa3c1c1708f9c827f2e3c1168d7a8267321c0ed8cd8826313c427790fa825b368404e81cb008a135a08dcf4305b24012078c34100060c9401181ca80630af477d8030810746441794041811e026404a81b705820e0419b820d167e152201dcf8b10222054047809501ce06dc70e8107066e0f4407987268063010415e8007056a09e40188ead1156093c1d48da11546072c098403180820ad413c827b036e00ec90c8775057a01fc14180070726039c6c69295013207542ad82bf0112046c83786c70fbe1f943f783bb0762020c8f281cb241e3f8407c8b21004615bc3fd8229049a05bc09694170682137409f80f1031a21d443b88bb125604cc97080308267120c4ce8bd325620d8c9268591191904b666b83031a49010610382bd036e001c90c82b504f604b4756920317ee0edc1d4933102621a941758089176a072c02085fd0046)))) (q (q (ReplayFast.packedGroup 6 0x3436c801100424b7c9018056802300340089269004221043808057a5224a0c2524045808a13bc276910105b640aa022c2cf0262449a008c00d0042469c13d928501d6088410e86d9036e015c036809707ce004441a837d028204440d0813c8023015c00686d900424a14075806d012e00440228217043a4a449418007077a054405a8ca5094a0354186406d801a00848d3827b00ae0044942807325221b640db800700da20d43f5837d02224ee41a0406d801a00848d3827700ae0044022928500e6085c10e9291250606dc00383bd02c201b46448aa3012101b655182091929015e0068021234e09dc13d928500e603ac110821d01ba4a4494186d9036e001c03a93a100da49b441a86bd0fbe1fbc1be83bb08fe10ac09c80d70ade0504061813d04660f2402b83e9000e0e4c01f80e1018a0c045e48ccf19aa16140d540c386660af2036c00727420034010928500ea01148d3807301d6088410b821d25224a0c0db83bd02c20af413383c9027a1b6405a806d1c2502d6420870501aa024660881fc809303ec07e8ebf05923b02022c00d00424a1407580450e0201240089140809300340109285043a0114934880707224e840034045801a00848d3827b250a03ac36c80910022011404b83e7043a06dc0a8831d01690116048800d0042469c13b827b00221b649488007075e4cc464a928500e603ac10e9283036e02740228049016a0cac1c194250412322460884a50ade14fc09d80d3033902d61c883410c6e01fa048c00d0042469c13d928500e603ac10e81b7000e0af431d8327016a0f2203fc6a100b71ecc18c4021836e0034010883524d21afc35286d9000e1f7c02c8037011249b4063805b22e60bac0e5827b04f2118c71d80350396005404e810d01f1016e00383b1004100b6009802c8043003436c802125be4b9406380070752072c2b193728043031c01082ab001a492c9a18269285232c2010c007001a031c02d80210122025c15a82eb018649a44208701036e129403f83af029101fe1758007077a001c0d1818e80430034061926910821c0402d80c7000e037c010800d24d2210436c8c5b0aa2031c6d0870108fe486403f800704f609e4175809d26b6005c022804915360c0407883410e861d4c6b19235130e338c5a88c771806339a078c003020d037e36c8275266206340f6806a8187486400686d9000e030c078815f056a0bac06f40f18186016c0638007056a09e40db827b05d6089c09640c3800e022490c80c7001a1b6406182b505d6049c06fd4290bfa18dc07840c380b6031c00686d9000e36840e591a3018620ec02c82b50eca09e49dc81888187031c02d8da10396001c1d79219018502ee06f8aec80b7003444680c7013202ec36c8c5b1f1e154465c926910121c0490e810d000e039c131924b04f6025437081b70a9e016c08b874309ee0c6429882c50305045e26e935b012a023c07381b7000e08c408f83bd02c60d841a08023064a1c24149405b812a039c2fd875300b6190c08f80b92342076205dc007001a031c07382630db21a9436485fd0c6e02ec08f83bd0396058c08e40bb818e003435286c90c6e026444681170df202ea08ed3e9068102ee05d8550822f2234644855081e7064468040c7801a0af406387fd0db205ac97240c7801a031c41a9269057a2c4c00380f30c761a940db86d90fbe01641eb80370fd61fbc19983b105760a24758827b258e118c0a08519024204fc08b811c827f00fc18a80c5060204fc66d4121800e2c4c1c981650339045e1808cd081e720d4934863b0d4a06dc36c87df00b20f5c01b926d07620aec175827b04f2118c71d80f90bce153a063c00d030a49a4420880710121c0400382bd018e03cc0db8333064e0cd415d828904f609e4090920f077a00f408b8b46824309a40db82c305820c641e48727099e048209ac2392349047608e8ace82532cfc090c4cb0a8d047657b83651585031e36c81b718b618ec35283d7066a031a079c00d030a49a4420880710121c0415e81b7000e0ccc1338335057609ec13c82eb162604d407984a5241e0ef43fd83e30db2047409481210a3104d615d82eb04f20cd419992691082201c40486d9029a0ef409a8550829b0aec13c827b066a0c9c0a640f3866a09a419381b7058611a41d782c104a203cc1e440a59d620ebc0524185857a05ae31d942880ef31e403b8cfa829b09a40db82c305820c641e48cf50e4d04e636c81b70d7e115a09ac1b71aa608fc0678b5303f223e401585fb032504860f88053022f129475a87fa81c32a7c5648ae702d62b0206fc30119bd034e7c9822b05b2037c0708f688187030c1808b4f1792334463a8cdb0fb23372061ca9f15522b9c5708ac10fb22ba2031c1410a3100c60db82c1070e00ac02c813d098a132c3b9400d8062018c0068011836e0aac00882f2801b018c01881b7000e0ccc193826904ce003417a821d042e08841448233027a07bc90191b91c2502d619183910f6e0c62031c007016a0ed4031407b954e0d9a031c0b500c600c414181b7000e0ccc193826904ce07541db83a9001a0cd40529203241e034c8f188ab100e030c9a18e210576113c0118175095644bc163813d0c0635845bb807b1432045c17081d7223604d42e941178242045a061c0b501a6478c4038809048e22ac00383a9241e) (ReplayFast.packedGroup 6 0x4040298073015a1f7c034402b83f22f5c0f181f3019a033c57f8125034e15440158e13027a00861958518801f00243428007011a00640fc8bd70a9e0334067823f001e023c08081b706c1003e0048685000e023400c81f917ae153c0f180cd019e08fc340867b01d2003c010800d2722060a010c5510a9e002457f812505aa384c0db802a8033021c04680090d0a081c340867b000e006401086f70dea019c2a7854d0e7e00d402383c51465019e37a936b19e60064340868500ce01d45eb81b30a5e07aa03ad36b19e6006437a81eb015a026a033c01901420aca010c0090d0a081c03a80090d0a081c0d6808d010e0084003405b80b2019c02d402199e61a0433d86850aa201fc51986fb252a086c109818d070a00845e0829e80ff4a542a88019047602cc06c804b00fe20d43818059015a003203fc03507020d043a180fe808f01fc1d89429008e0c5c05440a18dea1a0433d80a1006a0dcc24940a180fe01a420282c32521027e03f8e3a810f021c004409b80d20724112408d80121a141038681000e023408986f7093e128407392912496098c38382ad0aa24d6c26e809b02fa455c6e98d0c8137453c1fd8015002e03c42858340812f0c9c199817b079102360048685040e01d61578f8a80d7010c7248da100d62a8a039c0cd16520f92038c31305b60b647c3406b924a01aa036c06d20ba0b24804406d85b62de202fc0431c9207d202bc14501b1011e01a8e0500fe0e4201ad3750779009e1d48006804300340a281c2803f13d4896401190fe0b6c7e9400d8216040c029400b906a002c3ef809e80130024941800d003e1b64948801100b9007e00688c703aa025a005c6d9036e1af441a86bf0fbe00dc02c4009801a06dc010800b003e01c401388ab048e081c972800905a60344046920f24060f5440492ab05d609c43fd80b9026e0f9c02180470285002600580271156081c01092e5001a231c00580271156081c123801f001a001c0738093031e0bdc912860311f20b1c0048114806701cc17e82ff154100b600e802c804f0034005801f03aa028a00fc00b003e0814010800d004e20fc93488c6804f081c97288c6803f002c01981d50017008400681b7000e025c9348809106a007c005803505d6009c02b823d04e206c402e4035801a017a013c00d003e0bac912860300ba002c00f8097004249a441a8701036e001c049810d031e0ef416381b10069002e006801f0146003400f8021012e1b64934883b001600049ac8cc900e221049b187070a9e009c4c380ca80031b64003897f26b649240238e2105ee492c10b800080af0ef41c0924e803f003402e800b012e0084934883510762024006800701ce4d8c5968d53257a1c1c1de838106b625fc9ad91f11fbe032a005c097004249a441a8701000e02cc0c6801f1b16002c0bc8253168e035a005c0070166008404b9269106a063400f8075017e49a441a884110762074380847f001a001c1c980e72496042c005826f22ba303402b82fb19a6335c63a8cdb179233743ae85930699015e6128c4526de30fa00fc007012e00849348835031a02cc420883b10121c0436c800d1b16026c00f80a101ae07b4036934305ee0a3402b82211cad01b604b802124d2210441d82eb17f6014a00fc00d0e02362c9348835108220ec0db80070726039c925810b003e014c0c08b11019e01b46128b25188630fc61c8b5f173d026e00680970042026c02e40a1a702472c1d7815481370034934883b12fe2104380847f036e001c1c9924b0216007c5888c251c2e30fa005c1b703c6033c0054097801a42aa039ca99060a2caa037c6d9036e20ec1eb80588043001c04486a5001a01bc1d887e50fbe0edc0e5801d00421f04a138173012e17e40399190804306dc36c86bf004245ca04bc0070762072c075801d01121f7c3f2817323220164050828106a61dc41aa88e500a609342a7406f8d4a0afc006800707261b1c3648e050db218ec31b806f03aa0ea41da920310864b7c0e5917323c611fc00a801d0e42026c1118b1126e608a404b80b5156e2e9c62586a7183902d605a80c3255203143cd87a100b22e6c1a98ac515a9030e5d08b57183502d65528b571559025e0038393175a308c55e82f918a231ac0d4938680af001c1c98057108e1f5c04b8301153230cc55d4097984e2abc60b8135185101be0378075801a0172037ce050d8e001c044800d249601bc039cea504a501be073800d000e01bc1d7823f03963ac49bf810e80df1b1c03786f92496039c35286c90c761b640038e05011200341de838700b201d4588807280eb4894086835500a501ce0038393001a1b1c446806f093e0ef46228adb0e0e1abc03a8ba7189630c40648825163e01cc62e4075800e0e4c00686c70db2223403786f9093e0ef41c38c4515b61c1c23f86af198e01d404b812b2516003459a4097800e11fc00683931c2e25fc048d2230a9d01d66178073a536484c3da406f81ce001c04481b700e601d41de82c100de024c005406f800e039c0378075875e08fc758811480df1b1c0068073249601bc70292250db21c144048007077a0e043b0863f06b501ce36386d90d4a1b2431b863b000e376408983bd24860e04025834080db2eb461b8b2f18d631943df8c5080af30dc1808abc804301640508037050100469018dc6801b)) (q (ReplayFast.packedGroup 6 0x11600188412336126c00482ad234e1c1c589801b2406000420f803e80772a6c1808af08037002400188410d0a081c33d8001000e2d4c30480d5009a0acc13b801b0a760a24942823b00b21dcc00cc12f0031006e000800310820024342820716a6035402682b304ee035c003801303c607b49fc86092406198c1c9801b005601b45b48a9b06020ebc1dd8b4116662d44079816f0f421d7c35c881f06821ca43e9401b84760bac02880588007000c12d847f25ce31b400486810cf61a1400081b7000e0e4c9b991c11f42084c10b82ad250a01148b6935b0aa2137401d80f700ae062c040814b22aa143c0be82310c52006c46c894d00c62f6c6938ad50e71018e1c9824906d62ecc1db8ad51915015e1c98b69161e2d942ae8b630836301c1d4920f0ae1011600191c1001500ee5738ac1153e281c571402f894a00046528820800700bc022803b0512098c001403b836e001c0cf83331e0a0acc13c82eb03d202e401d4003808a00bc0048685040e0004331800707260a2417b928504de0ab415f916d26b60c5418080fd19b631d466b8cf90ebe20a449589271166259445d87810e520d041888003069e361c651404580121a14103854f008a013e3b8932a808b00bc004868500020114104935a808b00243428007055a45c4710822101d603b404b402f8012001c0008685040e2d4c3048045005e1a0433d82b3051209dc94288eb000e08ec000820716a618249188009001607b40fc921f177a3ad402b86fb009e016202bc001036e11ec6528707214a0a8418a803f0602333c66a88bd19ad013e29b8773009704bc0314045800e002c0048685005e0acc13b8001040e2d4c3048045005600f2022c00703c615442a7800119d6081c5a9800904760bac2608053015a14b474a805908fa1bec6528209214900f60008b4f06022a7a017c00100121a1410380b6801f0fdc20f400b81ae00060048001008a002a006cd710fca00ba005c0e7001a002401e8af51e0a002c0078001036e00e417b8657244a012c08283968097002c007803d0012000401c800d15ea3c14003937f008f468c0b8403d801a0814000800f2155002e0048001001e1a3a000c00d001e002400380e70f12492c36c80010c5e1bdc6c6927b022604540b6800b047e0ef2000c0092496195c948878901ce00340078001226a00f495e8105244900f6000883b0012492c32b86d92522003c003803d244a4dfc8d1812a807b0004007800926ea20ec33f86d924961e24073800d000e354c01e8769248e2cd49ad40018012492c32b929101ce003400780070002091495e8ea5239e024c129818f01720b1a000c009111a4a44006800f26ea473c023800126fe02441634047801a2234004924b0cae003c34686350aa21374319817d239e4dd436c811322da127c21580cb039e374a017c02f1ae101166c68e8c8083131c2dc402f861247ba006c009001a003c183400d81ce003c0db8009000e00bc006823f019a078c067804105ee492c01c40418cae0984042402f81ce18bc6c68c2b05ee4a5436a823b00de00ba006c0e7001e0024003800d0d1e00e417b809b25290036948924b0db208ec059865724864dac021828100821bec02c812b06aa473c70f800c8083466c57f8809106a011a01ec67900fa01e41de4035801247343b0802a803304441a0400f83aa003c00c92bf01c606dc07280350132091401d4035801e4b1c00cc00f000e00640f9804b048a066402b4019806a06dc007824501320024003828917720e6c11b817502ee01a4159827b00d200f4341879500320d041588394807b081c343929516a618c40394035801e00d404c8245257e038c0729391258e00ee0ae83b8806b00240078007006a1bdc122809915fe0514933931b051100d60048685040e003c04c82450d0219ec00381ad01ce4a443c4803d2496098c93382ad04f21bec10c9231177a457401a812f022205a201ac3190ee6029c02d8034802318bc88590430fca1f7c0a7400f80220024317800f085100969a081708023003c0db8009000e0044073803b1e0a0094157808f012a46740b393431f1605f483882070dba0e543ca82310082093420f85390a7e4cbc8e9942109ca13ac099831302b60b6c8904041894601048f4823f055100960088009001e039c0db80071aa600945d186df0031009600880e7021e0934114811308fe354c004800f007645b414180070726081c7c5826f04ee4d6c01282e3060601dc02790750aa2032435b859112523cac7c391bf11de13cc0ee845d1f06062c0a3403b81ce2bd415680c08023003c0db800900220abc7c59071072a09cc01d4011801e002400380e700ca23ac3ca8075056601fc04684a3284214fc04d801100da019c0c5804516c1026e11d82ed02e1023694186df010f08ec0b8407f80120acc13b800f036e001c6ec826d00321b7c176806d117e3ae203ac2ad009a38747078e1880e703c41a04069855a38741e44065800e081c94a823b1f16002413d82ad01ce003c0398065016226bc0344073840e2d4c0d7804b0012081c7c5827b055a4a540078007135e1a1c034c8f90c62135a033c10903e625ca023c35b062e0ef2015c01100da062c08440198d061e3c33e807902e20ef43d987b70869003e00480070d0a02344758019047e07e40f18bd70a9e003c37b802b011e) (q (ReplayFast.packedGroup 6 0x1bbc37a862f036e4dcc10a821722e2195c18c8111001600dc1ad400b800a4dcc1238009000e06dc001821722e2195c10a862f0d4a0c64007800b0025003e00491710cae001490180030dde1bd40db8685002e05642a7400b875a50a2002c00100ba000c003800b0666001400486f700021a140079285234e0c341578277192a01240a88a9a801f001c001808900160ccc00781a103d20bac159400f80121a1400080030dde002c00a800706660acc1378277001d0056016934a801f000c003800b0666001400486f700020e4c01e820902363b0c5648ae703b62b02005c00300121bbc37a862f036e001c007800b0012005494291a7042e088496e4015800e002400580150cf6000c37786f50c5e06dc35280190631005657a80508017000c00486ef0dea18bc0db80070016003e0079285234e088407686570daa452c05588e480170004004800b233a001400186f70d0a00548d382ad04ee0c3464a8049153500560038009036e000c00580150cf618bc35283190dea1bbc00c40158dea1bbc317867b0d4a0c6408880890d0a0ab402a912d010645c40e6822101da00c2005c00100160172007c6ef0dea18bc352800f23460e1c00a80830026474432b86d503a602ac1a0400f8dea18bc0378123247d002e002800300121bdc0008685001e002c8d3830d055e09dc02483151929002e004867b0d0a000c37786f50dee18bc0db80070d4a0c6400b800b009615442a685e9042a056200bc6ef0dea1bdc317916f01de4cfc04f8156801f002433d868500061bbc37a86f70c5e06dc00382ad010645c48d382c300b6085c18c8405001617a42a7400b8c1618bc9fa40058002315400b80070002000c00486ef16a6182421082ef0dea18bc0db86850cf6002c002800f043a085c11080ef034a0abc0218083234e006c1f3400fa50a118c11d8e3b0096151a005c2ef0dee4b8c06b400580121a14003800100061bbc5a9860908420bbc37a85510096000c00486ef0d0a153c02780070002001403582b30dee2d4c304800b08f619ec31781b708c60bac652820901b5002e5ea867b0d0a0bbc37786f50dee18bc0db800b0bd215442a7852b0a4e07242068518801707b406b4005855a013405291a6800700040048003000a002c3e088ab0d1d002e0028c6d001d00160018001118e003c005883f000a000c0db8009000e1b6433f8679003a3c141008721008d00769b98029042e491c8b8400b8006002434780050016003c90180090a9e000c8e78001014645b4782800726b60a8c00e814b03162c9200ec3a906524614009c2c722e6195c390400b840e003c0018009000e18d48e883a9002a002c344923d1f89002e9b982170961001600f8009000647340008007000a20fc1ea801300660074304800b00561e3c11d803900b100760018001000e002400f8005107e0f540098033042e00740598e1d006a196c194817e8027085c41f81b70cfe19e436c928522e2080429980132295001600f80090006473400080070f82001436c80a316a61824043802a803f0024001868f001e007c000928312bd007e003800f0012000c8e783a911f1005e000805c801f0004001805c8017249402f4005800a0c0417e8b22800b000454e82fb1531000e0008003001e001400580170a7a15140a180ef02ae12b423d40178016003c00288ab0012000c000800715ea0ab4199802f26860a242a185450db60bc489684ab03be0702002c009001e1a0c33e8003000206dc003800500163c143ca878f0f2e008490190f72372050c10b86df268605c403c838723461aac20d87bb241e04443fd8341254a14d447b400b801e008487b800a800b00240078683036e001c15680170046480c8dc821705ee205440883950f2a001400f83270e4d0016004800f0f2a00040db8683055a46e410b82f7072a204440a82f12686000c89784ab21ee001c7108af50506475c013835f241e48445bb8327076e1c9c020856f000a3dfc77f807b21e900161708119000a3dea011c001036e00240078683000e0ab400b800300760e54408878f0f2a38841938c350e4e007c01f8539008a007401180eb030e0bc402980bd0bce0702022c0010006018201fc0090006000400f82ad268612ac01f81c101d602f4178403f80120ab40008003007e44b4030403f8002000c27a806080770bdc17991af02e1005e0038009055a000c00080171d5900be57a82ad06660a2417b400f801e480c010400f801e00bc0038021000600041d4808b028500be1038001001200bc1578152805f003c00080210566001c01783ab01ad00be1038003000200244d780f511f20bd2010c00300023ab200bc3b50389003e0048af5000e0ccc10382ad05ee0a241038009055a0bdc07680eb0442001c7108096800700040db8009000e1a1433d8681040e000c57a82af233a00b48b893431c42469c7d0822101d6468c00788410482466c6c5870726b605f4608841f277201c4150814b09da005c2a080ba802f0004003809d002e00bc3b883570eda136c010854c805f000401d400f8012000c157934315ea003c000802e80370b0c1c08319025204f2007d1a700020db2001c0031082466c24d920300121a040008007003601140288f050e0e00fc2a0800e80a30ab4199828922e1011600d80090006480c3428001008a0acc9ad82770411) (ReplayFast.packedGroup 2 0xb001e000400280070012000c00687c1107e0f5410b8c2b05e9003e0048003000a003c157862f001602ba007c009000e00140018011001e18bc159820f0049003e005800300120ab4002862f015d002e0018009073e0016004800b000a000c37a8c528017000c35280050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36026 : (runProg 6 (evenMask 217) (s36026,get4 s36026 0) p36026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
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
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h86 h87 h88 h90 h92 h100 h102 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s36026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3238 63),(R Z7228 u92 92),(R u1 Z3 1)⟩,⟨Z721,Z4240,Z721,Z721⟩,⟨Z1782,Z5187,Z1782,Z1782⟩,⟨(R u113 Z2529 113),Z6212,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z152,Z3455,(R Z7644 u92 92),Z152⟩,⟨Z967,Z4692,Z967,Z967⟩,⟨Z2032,(R (R (R Z5608 u36 36) u100 100) u102 102),Z2032,Z2032⟩,⟨Z2686,Z6564,Z2686,Z2686⟩⟩,⟨⟨Z380,Z3696,Z7768,Z380⟩,⟨(R u24 (R u22 Z1196 22) 24),Z4900,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2171,Z5752,Z2171,Z2171⟩,⟨(R Z2908 u88 88),Z6873,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z555 79),Z3882,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z5037,Z1478,Z1478⟩,⟨Z2355,Z5872,Z2355,Z2355⟩,⟨(R Z3092 u44 44),Z7021,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3266 63),Z7250,(R u65 Z27 65)⟩,⟨(R u79 Z751 79),Z4488,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,Z5256,Z1893,Z1893⟩,⟨(R u49 Z2545 49),Z6288,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3505,(R Z7666 u92 92),(R Z191 u100 100)⟩,⟨Z986,Z4748,Z986,Z986⟩,⟨Z2076,Z5652,Z2076,Z2076⟩,⟨(R u113 Z2731 113),Z6648,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3741,Z7838,(R u1 Z415 1)⟩,⟨Z1273,Z4925,Z1273,Z1273⟩,⟨(R Z2210 u44 44),(R (R Z5779 u36 36) u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2955 113),Z6909,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4016 u102 102),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u22 Z1514 22),(R Z5064 u102 102),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2377,Z5996,Z2377,Z2377⟩,⟨(R u63 Z3128 63),Z7079,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3298 127),Z7290,(R u1 Z45 1)⟩,⟨(R u79 Z787 79),(R (R Z4568 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1933,(R (R Z5274 u36 36) u100 100),Z1933,Z1933⟩,⟨(R u113 Z2577 113),Z6412,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3595,Z7696,(R u22 Z261 22)⟩,⟨(R u87 Z1063 87),(R (R Z4828 u36 36) u100 100),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2110,Z5702,Z2110,Z2110⟩,⟨(R Z2800 u102 102),Z6716,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z460,Z3793,Z460,Z460⟩,⟨(R (R u90 Z1338 90) u92 92),Z4991,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u108 Z2281 108),(R Z5799 u102 102),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u90 Z2998 90),(R Z6974 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4086 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5128 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6076,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3184,Z7129,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3355,Z7435,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4620 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1978,Z5307,Z1978,Z1978⟩,⟨(R u113 Z2636 113),(R Z6488 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3647,Z7728,(R u15 Z315 15)⟩,⟨(R u24 (R u22 Z1092 22) 24),(R (R Z4861 u36 36) u100 100),(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2142,(R Z5720 u102 102),Z2142,Z2142⟩,⟨Z2859,Z6776,Z2859,Z2859⟩⟩,⟨⟨(R u90 Z502 90),Z3858,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1399,(R (R Z5014 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2326,Z5833,Z2326,Z2326⟩,⟨(R u63 Z3037 63),Z6995,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z702,Z4164,Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5158 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u108 Z2491 108),Z6144,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3214,(R Z7176 u92 92),Z3214,Z3214⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3249 127),(R Z7236 u92 92),(R u1 Z7 1)⟩,⟨(R u15 Z727 15),(R (R Z4432 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1789 u36 36),Z5192,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2533 113),Z6232,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3462,(R Z7649 u92 92),(R Z166 u36 36)⟩,⟨Z974,Z4708,Z974,Z974⟩,⟨Z2039,(R (R Z5615 u36 36) u100 100),Z2039,Z2039⟩,⟨Z2695,Z6580,Z2695,Z2695⟩⟩,⟨⟨Z392,Z3704,Z7799,Z392⟩,⟨(R u24 Z1200 24),Z4908,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u108 Z2175 108),(R (R (R Z5757 u36 36) u100 100) u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2912,Z6890,Z2912,Z2912⟩⟩,⟨⟨Z565,Z3886,Z565,Z565⟩,⟨Z1490,Z5048,Z1490,Z1490⟩,⟨Z2359,Z5914,Z2359,Z2359⟩,⟨(R Z3097 u44 44),Z7033,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3270 63),Z7255,(R u65 Z32 65)⟩,⟨Z758,Z4508,Z758,Z758⟩,⟨(R Z1919 u102 102),Z5260,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2549 49),Z6308,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3553,(R Z7677 u92 92),(R u1 Z201 1)⟩,⟨Z990,(R (R Z4758 u36 36) u100 100),Z990,Z990⟩,⟨(R Z2080 u102 102),(R (R (R Z5663 u36 36) u100 100) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2743 113),Z6668,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3759,Z7852,(R u1 Z426 1)⟩,⟨(R u90 Z1320 90),Z4933,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2218 108),(R (R Z5785 u36 36) u100 100),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2965,Z6914,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z621 15),Z4036,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1527 90),Z5070,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2384,Z6024,Z2384,Z2384⟩,⟨(R u127 Z3151 127),(R Z7108 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,(R Z7340 u92 92),(R u65 Z65 65)⟩,⟨(R u79 Z791 79),(R (R Z4580 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1937,(R Z5280 u102 102),Z1937,Z1937⟩,⟨(R u49 Z2596 49),Z6428,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3615,Z7703,(R u22 Z267 22)⟩,⟨(R u24 (R u22 Z1077 22) 24),(R (R Z4849 u36 36) u100 100),(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2116,Z5706,Z2116,Z2116⟩,⟨(R (R Z2804 u86 86) u102 102),Z6731,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z483 u26 26),Z3800,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1343,Z4999,Z1343,Z1343⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z5807 u102 102),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u90 Z3006 90),Z6982,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z684,Z4098,Z684,Z684⟩,⟨Z1629,(R (R Z5138 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6096,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3194,Z7136,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3395,Z7441,(R u1 Z104 1)⟩,⟨(R u90 Z905 90),Z4636,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1996,Z5311,Z1996,Z1996⟩,⟨Z2658,Z6504,Z2658,Z2658⟩⟩,⟨⟨(R u79 Z335 79),Z3666,Z7740,(R u79 Z335 79)⟩,⟨(R u22 Z1101 22),(R (R Z4867 u36 36) u100 100),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2146,(R Z5724 u102 102),Z2146,Z2146⟩,⟨(R u24 Z2875 24),Z6791,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z513 15),Z3863,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1403,(R (R Z5019 u36 36) u100 100),Z1403,Z1403⟩,⟨Z2342,Z5846,Z2342,Z2342⟩,⟨(R u127 Z3051 127),Z7000,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z708,Z4180,Z708,Z708⟩,⟨Z1712,(R Z5163 u102 102),Z1712,Z1712⟩,⟨Z2504,Z6164,Z2504,Z2504⟩,⟨Z3220,(R Z7190 u92 92),Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3254 127),Z7240,(R u1 Z18 1)⟩,⟨(R u15 Z741 15),Z4448,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1815 u100 100),Z5243,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2537 113),Z6252,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z175,Z3488,(R Z7654 u92 92),Z175⟩,⟨Z978,Z4720,Z978,Z978⟩,⟨Z2050,(R Z5623 u102 102),Z2050,Z2050⟩,⟨(R Z2699 u100 100),Z6604,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z401,Z3719,Z7806,Z401⟩,⟨Z1235,(R Z4912 u102 102),Z1235,Z1235⟩,⟨Z2179,(R (R Z5761 u36 36) u100 100),Z2179,Z2179⟩,⟨(R u49 Z2930 49),Z6899,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z589 u44 44),Z3976,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1499 u95 95),Z5052,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2363,Z5956,Z2363,Z2363⟩,⟨Z3108,Z7042,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3274 63),Z7268,(R u1 Z37 1)⟩,⟨(R u15 Z762 15),Z4528,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1925,Z5264,Z1925,Z1925⟩,⟨(R u113 Z2569 113),Z6324,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3572,(R Z7686 u92 92),(R u65 Z225 65)⟩,⟨Z1012,(R (R Z4774 u36 36) u100 100),Z1012,Z1012⟩,⟨Z2084,(R (R Z5669 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u22 Z2757 22),Z6700,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u65 Z441 65),Z3763,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1324 90),Z4979,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2241,(R Z5789 u102 102),Z2241,Z2241⟩,⟨Z2986,Z6929,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z645 79),Z4040,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1533 90),Z5116,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2393,Z6040,Z2393,Z2393⟩,⟨(R u127 Z3162 127),Z7118,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3323,Z7351,(R u65 Z69 65)⟩,⟨Z810,(R Z4593 u102 102),Z810,Z810⟩,⟨Z1941,(R Z5284 u102 102),Z1941,Z1941⟩,⟨(R u113 Z2621 113),Z6448,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3620,Z7710,(R Z294 u86 86)⟩,⟨(R u22 Z1081 22),Z4853,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2128,(R (R Z5710 u36 36) u100 100),Z2128,Z2128⟩,⟨(R u63 Z2820 63),Z6748,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u90 Z488 90),Z3829,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1381,(R Z5003 u102 102),Z1381,Z1381⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z5811 u102 102),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u90 Z3010 90),Z6986,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z690,Z4112,Z690,Z690⟩,⟨(R (R Z1655 u92 92) u95 95),(R (R (R Z5148 u36 36) u100 100) u102 102),(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨Z2454,Z6112,Z2454,Z2454⟩,⟨Z3198,Z7151,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3418,Z7472,(R u65 Z118 65)⟩,⟨Z926,Z4656,Z926,Z926⟩,⟨Z2006,Z5596,Z2006,Z2006⟩,⟨(R Z2670 u36 36),Z6528,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z353,Z3675,Z7746,Z353⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z4880,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2156,Z5736,Z2156,Z2156⟩,⟨Z2888,Z6829,Z2888,Z2888⟩⟩,⟨⟨(R u15 Z525 15),Z3873,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1413,(R Z5024 u102 102),Z1413,Z1413⟩,⟨Z2347,Z5854,Z2347,Z2347⟩,⟨(R u127 Z3063 127),Z7010,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z713,Z4208,Z713,Z713⟩,⟨(R Z1735 u36 36),Z5173,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2515 49),Z6184,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3224,Z7194,Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3260 127),Z7245,(R u65 Z22 65)⟩,⟨(R u79 Z746 79),Z4464,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1875,(R (R Z5248 u36 36) u100 100),Z1875,Z1875⟩,⟨Z2541,Z6268,Z2541,Z2541⟩⟩,⟨⟨Z184,Z3495,(R Z7661 u92 92),Z184⟩,⟨(R u24 Z982 24),Z4734,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2056 u36 36),Z5644,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u49 Z2712 49),Z6624,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3735,Z7817,(R Z405 u88 88)⟩,⟨(R u90 Z1264 90),Z4918,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2187,(R (R Z5767 u36 36) u100 100),Z2187,Z2187⟩,⟨(R u113 Z2946 113),(R Z6905 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u108 Z595 108),Z4004,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1504,Z5056,Z1504,Z1504⟩,⟨Z2367,Z5980,Z2367,Z2367⟩,⟨(R Z3119 u92 92),Z7049,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3294 127),Z7277,(R u1 Z41 1)⟩,⟨(R u15 Z767 15),Z4548,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1929,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1929,Z1929⟩,⟨(R u113 Z2573 113),Z6344,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3585,Z7691,(R u65 Z237 65)⟩,⟨(R Z1020 u92 92),Z4781,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2096,(R Z5679 u102 102),Z2096,Z2096⟩,⟨(R u22 Z2773 22),Z6708,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z450 65),Z3769,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1334 90),Z4987,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u108 Z2274 108),(R Z5795 u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z2991 u26 26),Z6939,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z656 79),Z4072,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1542,Z5122,Z1542,Z1542⟩,⟨(R Z2398 u102 102),Z6060,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3166 127),Z7124,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z88,Z3327,(R Z7424 u92 92),Z88⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4608 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1946,Z5296,Z1946,Z1946⟩,⟨(R u113 Z2632 113),(R Z6464 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3637,Z7720,(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z4857,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2134,(R (R Z5714 u36 36) u100 100),Z2134,Z2134⟩,⟨(R u127 (R u87 Z2841 87) 127),Z6757,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R u90 Z497 90),Z3847,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5010,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2303,(R Z5815 u102 102),Z2303,Z2303⟩,⟨(R u63 Z3019 63),Z6991,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z694,Z4144,Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5154 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2476 u44 44),Z6128,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3203,Z7162,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3437,Z7586,(R u65 Z129 65)⟩,⟨(R u87 Z949 87),Z4672,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z2027,Z5604,Z2027,Z2027⟩,⟨Z2678,Z6544,Z2678,Z2678⟩⟩,⟨⟨Z366,Z3688,Z7758,Z366⟩,⟨(R (R u87 Z1181 87) u95 95),Z4891,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u108 Z2166 108),Z5747,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2899,Z6842,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z544 79),Z3878,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1452,(R Z5028 u102 102),Z1452,Z1452⟩,⟨Z2351,Z5868,Z2351,Z2351⟩,⟨Z3075,Z7016,Z3075,Z3075⟩⟩,⟨⟨Z717,(R Z4220 u102 102),Z717,Z717⟩,⟨(R (R Z1760 u100 100) u102 102),Z5183,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2525 113),Z6192,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3228,(R Z7215 u92 92),Z3228,Z3228⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3241 63),(R Z7229 u92 92),(R u1 Z4 1)⟩,⟨Z722,Z4248,Z722,Z722⟩,⟨Z1783,Z5188,Z1783,Z1783⟩,⟨(R u113 Z2530 113),Z6220,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z158,Z3456,(R Z7645 u92 92),Z158⟩,⟨Z970,Z4696,Z970,Z970⟩,⟨Z2033,(R (R Z5611 u36 36) u100 100),Z2033,Z2033⟩,⟨Z2688,Z6568,Z2688,Z2688⟩⟩,⟨⟨Z383,Z3697,Z7770,Z383⟩,⟨(R u24 (R u22 Z1197 22) 24),Z4901,(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2172,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2172,Z2172⟩,⟨(R Z2909 u88 88),Z6880,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z556 79),Z3883,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1480,Z5038,Z1480,Z1480⟩,⟨Z2356,Z5882,Z2356,Z2356⟩,⟨(R Z3094 u44 44),Z7025,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3267 63),Z7251,(R u65 Z28 65)⟩,⟨(R u79 Z753 79),Z4496,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,Z5257,Z1894,Z1894⟩,⟨(R u49 Z2546 49),Z6292,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z192 u100 100),Z3534,(R Z7670 u92 92),(R Z192 u100 100)⟩,⟨(R u24 Z987 24),Z4749,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5653 u36 36) u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2732 113),Z6652,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3746,Z7839,(R u1 Z421 1)⟩,⟨Z1280,Z4926,Z1280,Z1280⟩,⟨(R Z2212 u44 44),(R (R Z5782 u36 36) u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2956 113),Z6910,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u108 Z609 108),Z4020,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u22 Z1515 22),Z5065,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2378,Z6000,Z2378,Z2378⟩,⟨(R u63 Z3136 63),Z7080,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3299 127),Z7292,(R u65 Z62 65)⟩,⟨(R u79 Z788 79),(R (R Z4572 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1934,(R (R Z5275 u36 36) u100 100),Z1934,Z1934⟩,⟨Z2593,Z6416,Z2593,Z2593⟩⟩,⟨⟨Z262,Z3596,Z7697,Z262⟩,⟨(R u87 Z1064 87),Z4831,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2112,Z5703,Z2112,Z2112⟩,⟨(R Z2801 u86 86),(R Z6719 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z472,Z3794,Z472,Z472⟩,⟨(R u90 Z1339 90),(R (R Z4992 u36 36) u100 100),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u108 Z2284 108),(R Z5800 u102 102),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u90 Z3001 90),(R Z6975 u92 92),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z669,(R Z4088 u102 102),Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5135,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6080,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3188,Z7131,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3357,Z7436,(R u1 Z100 1)⟩,⟨Z864,Z4624,Z864,Z864⟩,⟨Z1983,Z5308,Z1983,Z1983⟩,⟨Z2647,(R Z6492 u92 92),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z328 79),Z3649,Z7730,(R u79 Z328 79)⟩,⟨(R u22 Z1093 22),(R (R Z4864 u36 36) u100 100),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2143,(R Z5721 u102 102),Z2143,Z2143⟩,⟨(R u24 Z2866 24),Z6777,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u90 Z504 90),Z3859,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1400,(R (R Z5016 u36 36) u100 100),Z1400,Z1400⟩,⟨Z2329,Z5835,Z2329,Z2329⟩,⟨(R u127 Z3045 127),Z6997,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z705,Z4168,Z705,Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5160 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u108 Z2492 108),Z6148,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3217,Z7177,Z3217,Z3217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3250 127),(R Z7237 u92 92),(R u1 Z8 1)⟩,⟨(R u15 Z728 15),(R Z4436 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1812 u100 100),Z5236,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2534 113),Z6236,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3463,(R Z7650 u92 92),(R Z167 u36 36)⟩,⟨(R u24 Z975 24),Z4710,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2040,(R (R Z5616 u36 36) u100 100),Z2040,Z2040⟩,⟨(R Z2696 u100 100),Z6588,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z394,Z3706,Z7801,Z394⟩,⟨(R u24 Z1201 24),Z4909,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u108 Z2176 108),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u49 Z2920 49),Z6891,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z579,Z3902,Z579,Z579⟩,⟨Z1491,Z5049,Z1491,Z1491⟩,⟨Z2360,Z5918,Z2360,Z2360⟩,⟨Z3099,Z7034,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3271 63),Z7256,(R u65 Z34 65)⟩,⟨(R u15 Z759 15),Z4512,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1920 u102 102),Z5261,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2550 49),Z6312,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3559,(R Z7683 u92 92),(R u1 Z206 1)⟩,⟨Z999,Z4771,Z999,Z999⟩,⟨(R Z2081 u100 100),(R (R Z5664 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2744 113),Z6672,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3760,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1321 90),Z4934,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2223 108),(R (R Z5786 u36 36) u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2966,Z6915,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z622 15),Z4037,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1529,Z5071,Z1529,Z1529⟩,⟨Z2386,Z6028,Z2386,Z2386⟩,⟨(R u127 Z3152 127),(R Z7112 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,(R Z7341 u92 92),(R u65 Z66 65)⟩,⟨(R u79 Z792 79),(R (R Z4584 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1938,(R Z5281 u102 102),Z1938,Z1938⟩,⟨(R u49 Z2597 49),Z6436,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z269,Z3616,Z7706,Z269⟩,⟨(R u24 (R u22 Z1078 22) 24),(R Z4850 u102 102),(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2119,Z5707,Z2119,Z2119⟩,⟨(R (R Z2805 u86 86) u102 102),Z6738,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z484 u26 26),Z3813,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1364,Z5000,Z1364,Z1364⟩,⟨(R u108 Z2291 108),(R Z5808 u102 102),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u90 Z3007 90),Z6983,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z686,Z4100,Z686,Z686⟩,⟨Z1648,(R Z5139 u102 102),Z1648,Z1648⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6100,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3195,Z7146,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3412,Z7442,(R u65 Z115 65)⟩,⟨(R u90 Z910 90),Z4640,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2001,Z5312,Z2001,Z2001⟩,⟨Z2665,Z6512,Z2665,Z2665⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3668,Z7741,(R u87 (R u79 Z340 79) 87)⟩,⟨(R u87 Z1167 87),(R Z4868 u102 102),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2153,Z5728,Z2153,Z2153⟩,⟨(R u24 Z2878 24),(R Z6820 u92 92),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z518 15),Z3864,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,(R (R Z5020 u36 36) u100 100),Z1404,Z1404⟩,⟨Z2343,Z5847,Z2343,Z2343⟩,⟨(R u127 Z3056 127),Z7007,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z709,Z4184,Z709,Z709⟩,⟨Z1729,(R Z5164 u102 102),Z1729,Z1729⟩,⟨(R u49 Z2509 49),Z6168,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3221,Z7191,Z3221,Z3221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3255 127),Z7241,(R u65 Z19 65)⟩,⟨(R u79 Z742 79),Z4452,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z5244,Z1817,Z1817⟩,⟨(R u113 Z2538 113),Z6256,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z178,Z3489,(R Z7657 u92 92),Z178⟩,⟨Z979,Z4724,Z979,Z979⟩,⟨(R Z2051 u36 36),Z5636,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2700,Z6608,Z2700,Z2700⟩⟩,⟨⟨(R Z402 u88 88),Z3722,Z7807,(R Z402 u88 88)⟩,⟨(R Z1259 u26 26),Z4913,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2180,(R (R Z5762 u36 36) u100 100),Z2180,Z2180⟩,⟨(R u49 Z2932 49),Z6900,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z590 u44 44),Z3980,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1500,Z5053,Z1500,Z1500⟩,⟨Z2364,Z5960,Z2364,Z2364⟩,⟨(R u108 Z3109 108),Z7043,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3291 127),Z7270,(R u1 Z38 1)⟩,⟨(R u15 Z763 15),Z4540,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1926,Z5265,Z1926,Z1926⟩,⟨(R u113 Z2570 113),Z6328,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3575,Z7688,(R u65 Z226 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4775 u102 102),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2086,(R (R Z5670 u36 36) u100 100),Z2086,Z2086⟩,⟨Z2767,Z6701,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z446 65),Z3764,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1331 90),Z4980,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u108 Z2269 108),(R Z5791 u102 102),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z2987 u26 26),Z6930,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z646 79),Z4044,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1536,(R (R Z5117 u36 36) u100 100),Z1536,Z1536⟩,⟨(R Z2395 u102 102),Z6044,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3163 127),Z7119,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3324,Z7368,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4596 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1942,Z5288,Z1942,Z1942⟩,⟨(R u113 Z2622 113),(R Z6452 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3632,Z7711,(R Z295 u102 102)⟩,⟨(R u22 Z1082 22),Z4854,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2130,(R (R Z5711 u36 36) u100 100),Z2130,Z2130⟩,⟨(R u127 Z2834 127),Z6749,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u90 Z491 90),Z3830,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1382,Z5007,Z1382,Z1382⟩,⟨Z2295,(R Z5812 u102 102),Z2295,Z2295⟩,⟨(R u90 Z3011 90),Z6988,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z691,Z4116,Z691,Z691⟩,⟨(R (R Z1656 u88 88) u95 95),(R (R Z5149 u36 36) u100 100),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨Z2469,Z6120,Z2469,Z2469⟩,⟨Z3199,Z7155,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3420,Z7484,(R u65 Z126 65)⟩,⟨(R Z940 u23 23),Z4660,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2009,Z5597,Z2009,Z2009⟩,⟨(R Z2671 u36 36),Z6532,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z354,Z3680,Z7747,Z354⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z4881,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u108 Z2163 108),Z5740,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2891,Z6832,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z531 15),Z3874,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1414,(R Z5025 u102 102),Z1414,Z1414⟩,⟨Z2348,Z5857,Z2348,Z2348⟩,⟨Z3068,Z7012,Z3068,Z3068⟩⟩,⟨⟨Z714,Z4212,Z714,Z714⟩,⟨(R Z1736 u36 36),Z5174,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2518 49),(R Z6188 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3225,Z7195,Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R Z3263 u95 95) 127),Z7246,(R u65 Z23 65)⟩,⟨(R u79 Z747 79),Z4468,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1879,(R Z5249 u102 102),Z1879,Z1879⟩,⟨(R u49 Z2542 49),Z6272,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z188,Z3496,(R Z7663 u92 92),Z188⟩,⟨(R u24 Z983 24),Z4738,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2064,Z5646,Z2064,Z2064⟩,⟨(R u49 Z2717 49),Z6628,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z406,Z3737,Z7828,Z406⟩,⟨(R u90 Z1265 90),Z4919,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2189,(R (R Z5771 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u113 Z2947 113),Z6906,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u108 Z600 108),Z4006,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u22 Z1508 22),Z5061,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2368,(R Z5984 u92 92),Z2368,Z2368⟩,⟨Z3124,Z7050,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3295 127),Z7279,(R u1 Z42 1)⟩,⟨(R u15 Z768 15),(R (R (R Z4556 u36 36) u100 100) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1930,(R (R Z5269 u36 36) u100 100),Z1930,Z1930⟩,⟨(R u113 Z2574 113),Z6348,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3589,Z7693,(R u65 Z238 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4782,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2104,Z5697,Z2104,Z2104⟩,⟨Z2774,Z6712,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z452 65),Z3771,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u90 Z1335 90) u92 92),Z4988,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u108 Z2275 108),(R Z5796 u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2992,Z6944,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z657 79),Z4076,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1545 90),Z5124,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2399 u102 102),Z6064,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3175,Z7125,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,(R Z7427 u92 92),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4612 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1948,Z5297,Z1948,Z1948⟩,⟨(R u113 Z2633 113),(R Z6472 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3639,Z7721,(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z4858,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2135,(R (R Z5715 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6761,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z498,Z3848,Z498,Z498⟩,⟨(R (R Z1390 u92 92) u95 95),Z5011,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2315,(R Z5816 u102 102),Z2315,Z2315⟩,⟨(R u63 Z3023 63),Z6992,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z695,(R (R Z4152 u36 36) u100 100),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5155 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2477 u44 44),Z6132,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3208,Z7168,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3439,(R Z7640 u92 92),(R u65 Z130 65)⟩,⟨(R u87 Z950 87),Z4676,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2028,Z5605,Z2028,Z2028⟩,⟨Z2680,Z6548,Z2680,Z2680⟩⟩,⟨⟨(R u24 Z369 24),Z3690,Z7764,(R u24 Z369 24)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z4895,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2167,Z5748,Z2167,Z2167⟩,⟨Z2902,Z6847,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z545 79),Z3879,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1468,Z5029,Z1468,Z1468⟩,⟨Z2352,Z5869,Z2352,Z2352⟩,⟨Z3080,Z7018,Z3080,Z3080⟩⟩,⟨⟨Z718,Z4224,Z718,Z718⟩,⟨(R (R Z1761 u100 100) u102 102),Z5184,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2526 113),Z6196,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3229,Z7216,Z3229,Z3229⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3247 63),(R Z7231 u92 92),(R u1 Z5 1)⟩,⟨Z723,Z4252,Z723,Z723⟩,⟨(R Z1786 u36 36),Z5190,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2531 113),Z6224,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3458,(R Z7646 u92 92),(R Z164 u36 36)⟩,⟨(R u24 Z971 24),Z4700,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2034,(R (R Z5613 u36 36) u100 100),Z2034,Z2034⟩,⟨Z2691,Z6572,Z2691,Z2691⟩⟩,⟨⟨Z386,Z3701,Z7793,Z386⟩,⟨(R u24 (R u22 Z1198 22) 24),Z4902,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨(R u108 Z2173 108),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z2910 u88 88),Z6881,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z557 79),Z3884,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1481,Z5041,Z1481,Z1481⟩,⟨Z2357,Z5886,Z2357,Z2357⟩,⟨(R Z3095 u44 44),Z7026,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3268 63),Z7253,(R u65 Z29 65)⟩,⟨(R u79 Z755 79),Z4500,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1896,(R (R Z5258 u36 36) u100 100),Z1896,Z1896⟩,⟨(R u49 Z2547 49),Z6300,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z193 u100 100),Z3547,(R Z7671 u92 92),(R Z193 u100 100)⟩,⟨(R u24 Z988 24),Z4751,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5659,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2733 113),Z6660,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3756,Z7849,(R u1 Z423 1)⟩,⟨Z1287,(R (R Z4927 u36 36) u100 100),Z1287,Z1287⟩,⟨(R Z2214 u44 44),(R (R Z5783 u36 36) u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2958 113),Z6911,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z612 u92 92),Z4024,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1516,Z5068,Z1516,Z1516⟩,⟨Z2380,Z6008,Z2380,Z2380⟩,⟨(R u63 Z3138 63),Z7103,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3300 127),(R Z7332 u92 92),(R u65 Z63 65)⟩,⟨(R u79 Z789 79),(R (R Z4576 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1935,(R (R Z5276 u36 36) u100 100),Z1935,Z1935⟩,⟨Z2594,Z6420,Z2594,Z2594⟩⟩,⟨⟨(R u22 Z263 22),Z3613,Z7698,(R u22 Z263 22)⟩,⟨(R u87 Z1065 87),Z4836,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2113,Z5704,Z2113,Z2113⟩,⟨(R (R Z2802 u86 86) u102 102),Z6720,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z481,Z3797,Z481,Z481⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z4993 u102 102),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u108 Z2287 108),(R Z5801 u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3002,(R Z6978 u92 92),Z3002,Z3002⟩⟩,⟨⟨Z671,Z4092,Z671,Z671⟩,⟨Z1606,Z5136,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6088,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3189,Z7133,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3359,Z7437,(R u1 Z101 1)⟩,⟨(R Z888 u26 26),Z4628,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1989,Z5309,Z1989,Z1989⟩,⟨Z2652,Z6496,Z2652,Z2652⟩⟩,⟨⟨(R u79 Z331 79),Z3661,Z7731,(R u79 Z331 79)⟩,⟨(R u22 Z1094 22),(R (R Z4865 u36 36) u100 100),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2144,(R Z5722 u102 102),Z2144,Z2144⟩,⟨Z2871,Z6782,Z2871,Z2871⟩⟩,⟨⟨Z507,Z3860,Z507,Z507⟩,⟨Z1401,(R (R Z5017 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2331,Z5837,Z2331,Z2331⟩,⟨(R u127 Z3049 127),Z6998,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z706,Z4172,Z706,Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5161 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u108 Z2493 108),Z6156,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3218,Z7185,Z3218,Z3218⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3251 127),Z7238,(R u1 Z9 1)⟩,⟨(R u15 Z731 15),Z4440,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1813 u100 100),(R (R Z5237 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2535 113),Z6244,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z172,Z3465,(R Z7651 u92 92),Z172⟩,⟨(R u24 Z976 24),Z4712,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2044,(R Z5620 u102 102),Z2044,Z2044⟩,⟨(R Z2697 u100 100),Z6596,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z397,Z3716,Z7802,Z397⟩,⟨(R u24 Z1202 24),Z4910,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 Z2177 108),(R (R (R Z5759 u36 36) u100 100) u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u49 Z2921 49),Z6895,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z587 u44 44),Z3922,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1496 u95 95),Z5050,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2361,Z5922,Z2361,Z2361⟩,⟨(R u108 Z3100 108),Z7036,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3272 63),Z7258,Z35⟩,⟨(R u15 Z760 15),(R (R Z4514 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),Z5262,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2551 49),Z6316,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3560,(R Z7684 u92 92),(R u1 Z213 1)⟩,⟨Z1000,Z4772,Z1000,Z1000⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5667 u36 36) u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u113 Z2745 113),Z6692,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3761,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1322 90),Z4935,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2224 108),(R (R Z5787 u36 36) u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2976,Z6916,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z632 15),Z4038,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1530,Z5072,Z1530,Z1530⟩,⟨Z2387,Z6032,Z2387,Z2387⟩,⟨(R u127 Z3153 127),(R Z7114 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3319,Z7343,(R u65 Z67 65)⟩,⟨(R u79 Z793 79),(R (R Z4588 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1939,(R Z5282 u102 102),Z1939,Z1939⟩,⟨(R u49 Z2598 49),Z6440,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z275,Z3618,Z7708,Z275⟩,⟨(R u24 (R u22 Z1079 22) 24),Z4851,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2121,(R (R (R Z5708 u36 36) u100 100) u102 102),Z2121,Z2121⟩,⟨Z2806,Z6742,Z2806,Z2806⟩⟩,⟨⟨(R Z485 u26 26),Z3823,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1366,Z5001,Z1366,Z1366⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z5809 u102 102),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3008,Z6984,Z3008,Z3008⟩⟩,⟨⟨Z688,Z4104,Z688,Z688⟩,⟨(R (R (R Z1653 u88 88) u92 92) u95 95),Z5144,(R (R (R Z1653 u88 88) u92 92) u95 95),(R (R (R Z1653 u88 88) u92 92) u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6104,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3196,Z7148,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3413,Z7443,(R u65 Z116 65)⟩,⟨(R Z913 u86 86),Z4648,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2003,(R (R Z5588 u36 36) u100 100),Z2003,Z2003⟩,⟨(R Z2668 u36 36),Z6520,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3671,Z7742,(R u87 (R u79 Z343 79) 87)⟩,⟨(R u87 Z1168 87),(R Z4869 u102 102),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2154,Z5734,Z2154,Z2154⟩,⟨Z2880,(R Z6826 u92 92),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z519 15),Z3866,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1411,(R Z5021 u102 102),Z1411,Z1411⟩,⟨Z2344,Z5852,Z2344,Z2344⟩,⟨(R u127 Z3057 127),Z7008,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z711,Z4188,Z711,Z711⟩,⟨(R Z1733 u36 36),Z5166,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2511 49),Z6172,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3222,Z7192,Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3257 127),Z7242,(R u65 Z20 65)⟩,⟨(R u79 Z743 79),Z4456,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z5245,Z1871,Z1871⟩,⟨(R u113 Z2539 113),Z6260,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z179,Z3491,(R Z7659 u92 92),Z179⟩,⟨Z980,Z4728,Z980,Z980⟩,⟨(R Z2053 u36 36),Z5640,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u49 Z2706 49),Z6616,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3724,Z7813,(R Z403 u88 88)⟩,⟨(R Z1260 u26 26),Z4916,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2181,(R (R Z5764 u36 36) u100 100),Z2181,Z2181⟩,⟨(R u113 Z2940 113),Z6901,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z591 u44 44),Z3984,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u22 Z1502 22),Z5054,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2365,Z5964,Z2365,Z2365⟩,⟨(R u108 Z3111 108),Z7046,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3292 127),Z7275,(R u1 Z39 1)⟩,⟨(R u15 Z764 15),Z4542,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1927,Z5266,Z1927,Z1927⟩,⟨(R u113 Z2571 113),Z6336,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3578,Z7689,(R u65 Z227 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z4776,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2089,(R (R Z5671 u36 36) u100 100),Z2089,Z2089⟩,⟨(R u22 Z2768 22),Z6703,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z447 65),Z3765,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1332 90),(R (R Z4981 u36 36) u100 100),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u108 Z2271 108),(R Z5792 u102 102),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z2989 u26 26),(R Z6934 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z647 79),Z4048,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1538 90),(R Z5118 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2396 u102 102),Z6052,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3164 127),Z7120,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3325,Z7395,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4600 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1943,Z5289,Z1943,Z1943⟩,⟨(R u113 Z2623 113),(R Z6456 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3633,Z7715,(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1086 22),Z4855,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2131,(R (R Z5712 u36 36) u100 100),Z2131,Z2131⟩,⟨(R u127 Z2837 127),(R Z6752 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u90 Z495 90),Z3842,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1387,Z5008,Z1387,Z1387⟩,⟨Z2300,(R Z5813 u102 102),Z2300,Z2300⟩,⟨Z3012,Z6989,Z3012,Z3012⟩⟩,⟨⟨Z692,Z4120,Z692,Z692⟩,⟨(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R Z5152 u36 36) u100 100),(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R (R Z1657 u88 88) u92 92) u95 95)⟩,⟨Z2470,(R Z6124 u92 92),Z2470,Z2470⟩,⟨Z3200,Z7156,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3432,Z7486,(R u65 Z127 65)⟩,⟨Z941,Z4664,Z941,Z941⟩,⟨Z2024,(R (R Z5598 u36 36) u100 100),Z2024,Z2024⟩,⟨(R Z2672 u36 36),Z6536,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z364,Z3684,Z7752,Z364⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z4886,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R u108 Z2164 108),Z5743,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2896,Z6836,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z539 79),Z3875,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1420 u26 26),(R Z5026 u102 102),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2349,Z5863,Z2349,Z2349⟩,⟨Z3071,Z7014,Z3071,Z3071⟩⟩,⟨⟨Z715,(R (R Z4213 u36 36) u100 100),Z715,Z715⟩,⟨Z1737,Z5177,Z1737,Z1737⟩,⟨(R u49 Z2520 49),Z6189,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3226,Z7198,Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3264,Z7247,(R u65 Z24 65)⟩,⟨(R u79 Z748 79),(R (R Z4476 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,Z5254,Z1885,Z1885⟩,⟨(R u49 Z2543 49),Z6280,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3498,(R Z7664 u92 92),(R Z189 u100 100)⟩,⟨Z984,Z4740,Z984,Z984⟩,⟨Z2065,Z5647,Z2065,Z2065⟩,⟨(R u49 Z2719 49),Z6632,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3738,Z7830,(R u1 Z411 1)⟩,⟨(R u90 Z1267 90),Z4920,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2203,(R (R Z5774 u36 36) u100 100),Z2203,Z2203⟩,⟨(R u113 Z2952 113),Z6907,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z602,Z4008,Z602,Z602⟩,⟨(R u22 Z1509 22),Z5062,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2370,Z5988,Z2370,Z2370⟩,⟨(R u63 Z3125 63),Z7051,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3296 127),Z7281,(R u1 Z43 1)⟩,⟨(R u79 Z785 79),(R (R Z4560 u36 36) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1931,(R (R Z5271 u36 36) u100 100),Z1931,Z1931⟩,⟨(R u113 Z2575 113),(R Z6404 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3591,Z7694,(R u65 Z239 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z4783,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2107,Z5699,Z2107,Z2107⟩,⟨Z2781,Z6713,Z2781,Z2781⟩⟩,⟨⟨Z455,Z3773,Z455,Z455⟩,⟨(R (R u90 Z1336 90) u92 92),Z4989,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u108 Z2278 108),(R Z5797 u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u90 Z2995 90),(R Z6971 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z658 79),Z4080,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1550 u86 86),Z5125,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2400 u102 102),Z6068,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3177,Z7126,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,(R Z7432 u92 92),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4616 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1950,Z5303,Z1950,Z1950⟩,⟨(R u113 Z2634 113),(R Z6480 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z300,Z3641,Z7722,Z300⟩,⟨(R u24 (R u22 Z1090 22) 24),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2136,(R (R Z5716 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6762,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R u90 Z499 90),Z3849,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R (R Z5012 u36 36) u100 100) u102 102),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2318,Z5824,Z2318,Z2318⟩,⟨(R u63 Z3024 63),Z6993,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z696,(R Z4156 u102 102),Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5156 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2478,Z6136,Z2478,Z2478⟩,⟨Z3211,Z7169,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z139,Z3451,(R Z7641 u92 92),Z139⟩,⟨(R u87 Z960 87),Z4680,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2029,Z5606,Z2029,Z2029⟩,⟨Z2682,Z6556,Z2682,Z2682⟩⟩,⟨⟨(R u24 Z372 24),Z3691,Z7765,(R u24 Z372 24)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z4898,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2168,Z5749,Z2168,Z2168⟩,⟨Z2906,Z6859,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z550 79),Z3880,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z5033,Z1470,Z1470⟩,⟨Z2353,Z5870,Z2353,Z2353⟩,⟨Z3082,Z7019,Z3082,Z3082⟩⟩,⟨⟨Z719,Z4228,Z719,Z719⟩,⟨(R Z1762 u100 100),Z5185,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2527 113),Z6200,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3233 63),Z7225,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3248 127),(R Z7235 u92 92),(R u1 Z6 1)⟩,⟨(R u15 Z726 15),Z4428,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1788 u36 36),Z5191,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2532 113),Z6228,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3460,(R Z7648 u92 92),(R Z165 u36 36)⟩,⟨Z973,Z4704,Z973,Z973⟩,⟨Z2038,(R (R Z5614 u36 36) u100 100),Z2038,Z2038⟩,⟨(R Z2694 u100 100),Z6576,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z390,Z3703,Z7797,Z390⟩,⟨(R u24 Z1199 24),Z4904,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u108 Z2174 108),(R (R (R Z5756 u36 36) u100 100) u102 102),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2911 u88 88),Z6884,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z562,Z3885,Z562,Z562⟩,⟨Z1482,Z5047,Z1482,Z1482⟩,⟨Z2358,Z5890,Z2358,Z2358⟩,⟨(R Z3096 u44 44),Z7032,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3269 63),Z7254,(R u65 Z30 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4504,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1918 u102 102),(R Z5259 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2548 49),(R Z6304 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3551,(R Z7675 u92 92),(R u1 Z200 1)⟩,⟨(R u24 Z989 24),Z4757,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5661,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2738 113),Z6664,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3758,Z7851,(R u1 Z424 1)⟩,⟨(R u90 Z1319 90),(R Z4928 u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u108 Z2217 108),(R (R Z5784 u36 36) u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2961,Z6913,Z2961,Z2961⟩⟩,⟨⟨Z618,Z4032,Z618,Z618⟩,⟨(R u22 Z1520 22),Z5069,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2381,Z6016,Z2381,Z2381⟩,⟨(R u63 Z3140 63),(R Z7107 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3316,(R Z7334 u92 92),(R u65 Z64 65)⟩,⟨(R u79 Z790 79),(R (R Z4578 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1936,(R Z5277 u102 102),Z1936,Z1936⟩,⟨(R u49 Z2595 49),Z6424,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z265,Z3614,Z7702,Z265⟩,⟨(R Z1074 u86 86),Z4846,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2115,Z5705,Z2115,Z2115⟩,⟨(R (R Z2803 u86 86) u102 102),Z6729,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z482 u26 26),Z3799,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1341,Z4997,Z1341,Z1341⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5804 u102 102),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u90 Z3004 90),(R Z6980 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z680,Z4096,Z680,Z680⟩,⟨(R u24 Z1617 24),Z5137,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6092,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3190,Z7135,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3380,Z7440,(R u1 Z103 1)⟩,⟨(R u90 Z904 90),Z4632,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1990,Z5310,Z1990,Z1990⟩,⟨Z2656,Z6500,Z2656,Z2656⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3665,Z7732,(R u87 (R u79 Z334 79) 87)⟩,⟨(R u22 Z1095 22),(R (R Z4866 u36 36) u100 100),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2145,(R Z5723 u102 102),Z2145,Z2145⟩,⟨(R u24 Z2872 24),Z6783,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,⟨Z1402,(R (R Z5018 u36 36) u100 100),Z1402,Z1402⟩,⟨Z2339,Z5843,Z2339,Z2339⟩,⟨(R u127 Z3050 127),Z6999,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z707,Z4176,Z707,Z707⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5162 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u108 Z2498 108),Z6160,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3219,Z7186,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3253 127),Z7239,(R u1 Z12 1)⟩,⟨(R u15 Z736 15),Z4444,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1814 u100 100),(R Z5238 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2536 113),(R Z6248 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z173,Z3467,(R Z7652 u92 92),Z173⟩,⟨(R u24 Z977 24),Z4716,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2045,(R Z5622 u102 102),Z2045,Z2045⟩,⟨(R Z2698 u100 100),Z6600,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z400 u88 88),Z3718,Z7804,(R Z400 u88 88)⟩,⟨(R u24 (R Z1207 u23 23) 24),(R (R Z4911 u36 36) u100 100),(R u24 (R Z1207 u23 23) 24),(R u24 (R Z1207 u23 23) 24)⟩,⟨(R u108 Z2178 108),(R (R (R Z5760 u36 36) u100 100) u102 102),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u49 Z2926 49),Z6898,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z3934 u36 36) u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1497 u95 95),Z5051,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2362,Z5930,Z2362,Z2362⟩,⟨(R u108 Z3105 108),Z7038,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3273 63),Z7263,(R u1 Z36 1)⟩,⟨(R u15 Z761 15),(R (R Z4516 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,Z5263,Z1923,Z1923⟩,⟨(R u113 Z2568 113),Z6320,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3561,(R Z7685 u92 92),(R u65 Z221 65)⟩,⟨Z1006,Z4773,Z1006,Z1006⟩,⟨Z2083,(R (R Z5668 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2753,Z6696,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z440 65),Z3762,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1323 90),Z4936,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 Z2225 108),(R (R Z5788 u36 36) u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2977,Z6921,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z634 15),Z4039,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1532 90),Z5115,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2390,Z6036,Z2390,Z2390⟩,⟨(R u127 Z3154 127),(R Z7117 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3320,Z7350,(R u65 Z68 65)⟩,⟨(R u79 Z794 79),(R Z4592 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1940,(R Z5283 u102 102),Z1940,Z1940⟩,⟨(R u49 Z2610 49),Z6444,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z284,Z3619,Z7709,Z284⟩,⟨(R u24 (R u22 Z1080 22) 24),Z4852,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2125,(R (R Z5709 u36 36) u100 100),Z2125,Z2125⟩,⟨(R u63 Z2814 63),Z6747,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z486,Z3827,Z486,Z486⟩,⟨Z1367,(R (R Z5002 u36 36) u100 100),Z1367,Z1367⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z5810 u102 102),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u90 Z3009 90),Z6985,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z689,Z4108,Z689,Z689⟩,⟨(R (R (R Z1654 u88 88) u92 92) u95 95),Z5146,(R (R (R Z1654 u88 88) u92 92) u95 95),(R (R (R Z1654 u88 88) u92 92) u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6108,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3197,Z7150,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3417,Z7459,(R u65 Z117 65)⟩,⟨Z917,Z4652,Z917,Z917⟩,⟨Z2004,Z5593,Z2004,Z2004⟩,⟨Z2669,Z6524,Z2669,Z2669⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3672,Z7744,(R u87 (R u79 Z346 79) 87)⟩,⟨(R u87 Z1171 87),(R Z4873 u102 102),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2155,Z5735,Z2155,Z2155⟩,⟨Z2886,(R Z6827 u92 92),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z524 15),Z3868,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1412,(R Z5022 u102 102),Z1412,Z1412⟩,⟨Z2345,Z5853,Z2345,Z2345⟩,⟨(R u127 Z3062 127),Z7009,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z712,Z4204,Z712,Z712⟩,⟨(R Z1734 u36 36),Z5169,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2514 49),Z6176,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3223,Z7193,Z3223,Z3223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3258 127),Z7244,(R u65 Z21 65)⟩,⟨(R u79 Z744 79),Z4460,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1873,Z5247,Z1873,Z1873⟩,⟨(R u113 Z2540 113),Z6264,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z181,Z3493,(R Z7660 u92 92),Z181⟩,⟨(R u24 Z981 24),Z4732,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z2055 u36 36),Z5643,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2707 49),Z6620,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3733,Z7814,(R Z404 u88 88)⟩,⟨(R u90 Z1262 90),Z4917,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2182,(R (R Z5765 u36 36) u100 100),Z2182,Z2182⟩,⟨(R u113 Z2943 113),Z6902,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z593,Z4000,Z593,Z593⟩,⟨Z1503,Z5055,Z1503,Z1503⟩,⟨Z2366,Z5968,Z2366,Z2366⟩,⟨(R u108 Z3114 108),Z7047,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3293 127),Z7276,(R u1 Z40 1)⟩,⟨(R u15 Z765 15),Z4544,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1928,Z5267,Z1928,Z1928⟩,⟨(R u113 Z2572 113),Z6340,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3579,Z7690,(R u65 Z232 65)⟩,⟨(R Z1019 u88 88),Z4780,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2095,(R Z5678 u102 102),Z2095,Z2095⟩,⟨(R u22 Z2769 22),Z6704,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z449 65),Z3767,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1333 90),Z4986,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2272 108),(R Z5793 u102 102),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z2990 u26 26),Z6935,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z648 79),Z4052,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1539 90),Z5120,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2397,(R Z6056 u92 92),Z2397,Z2397⟩,⟨(R u127 Z3165 127),Z7122,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z87,Z3326,(R Z7423 u92 92),Z87⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4604 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1944,Z5295,Z1944,Z1944⟩,⟨(R u113 Z2624 113),(R Z6460 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3635,Z7716,(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z4856,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2133,(R (R Z5713 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u127 Z2840 127),Z6753,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z496,Z3843,Z496,Z496⟩,⟨(R (R Z1388 u92 92) u95 95),Z5009,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2302,(R Z5814 u102 102),Z2302,Z2302⟩,⟨Z3018,Z6990,Z3018,Z3018⟩⟩,⟨⟨Z693,Z4140,Z693,Z693⟩,⟨Z1659,(R (R Z5153 u36 36) u100 100),Z1659,Z1659⟩,⟨(R Z2475 u44 44),Z6125,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3201,Z7159,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3434,Z7488,(R u65 Z128 65)⟩,⟨(R u87 Z948 87),Z4668,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2025,(R Z5599 u102 102),Z2025,Z2025⟩,⟨(R Z2673 u36 36),Z6540,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u24 Z365 24),Z3686,Z7753,(R u24 Z365 24)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z4887,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R u108 Z2165 108),Z5744,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2897,Z6837,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z543 79),Z3876,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1447,(R Z5027 u102 102),Z1447,Z1447⟩,⟨Z2350,Z5867,Z2350,Z2350⟩,⟨Z3073,Z7015,Z3073,Z3073⟩⟩,⟨⟨Z716,(R (R Z4216 u36 36) u100 100),Z716,Z716⟩,⟨(R (R Z1759 u100 100) u102 102),Z5182,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2524 49),Z6191,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3227,Z7200,Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3265 63),Z7249,(R u65 Z25 65)⟩,⟨(R u79 Z750 79),Z4484,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,Z5255,Z1886,Z1886⟩,⟨(R u49 Z2544 49),Z6284,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3500,(R Z7665 u92 92),(R Z190 u100 100)⟩,⟨Z985,(R (R Z4741 u36 36) u100 100),Z985,Z985⟩,⟨Z2066,Z5650,Z2066,Z2066⟩,⟨(R u113 Z2727 113),Z6640,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3739,Z7832,(R u1 Z414 1)⟩,⟨(R u90 Z1268 90),Z4924,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2204,(R (R Z5776 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u113 Z2953 113),Z6908,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4012 u36 36) u100 100),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1510,(R (R Z5063 u36 36) u100 100),Z1510,Z1510⟩,⟨Z2375,Z5992,Z2375,Z2375⟩,⟨(R u63 Z3127 63),Z7078,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3297 127),Z7288,(R u1 Z44 1)⟩,⟨(R u79 Z786 79),(R (R Z4564 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1932,(R (R Z5273 u36 36) u100 100),Z1932,Z1932⟩,⟨(R u113 Z2576 113),Z6408,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z247,Z3593,Z7695,Z247⟩,⟨Z1023,Z4827,Z1023,Z1023⟩,⟨Z2108,Z5701,Z2108,Z2108⟩,⟨Z2790,Z6714,Z2790,Z2790⟩⟩,⟨⟨Z459,Z3774,Z459,Z459⟩,⟨(R (R u90 Z1337 90) u92 92),Z4990,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u108 Z2280 108),(R Z5798 u102 102),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2997,(R Z6972 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4084 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5126,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2401,Z6072,Z2401,Z2401⟩,⟨Z3183,Z7127,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3353,Z7434,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4617 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,Z5304,Z1977,Z1977⟩,⟨(R u113 Z2635 113),(R Z6484 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3642,Z7727,(R u15 Z309 15)⟩,⟨(R u24 (R u22 Z1091 22) 24),(R (R Z4860 u36 36) u100 100),(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2141,(R Z5718 u102 102),Z2141,Z2141⟩,⟨(R u127 (R u87 Z2852 87) 127),Z6768,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u90 Z501 90),Z3854,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1393 u95 95),(R (R Z5013 u36 36) u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2319,Z5832,Z2319,Z2319⟩,⟨(R u63 Z3025 63),Z6994,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z697,Z4160,Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5157 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2479 u44 44),Z6140,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3212,Z7170,Z3212,Z3212⟩⟩⟩,⟨⟨⟨Z141,Z3452,(R Z7643 u92 92),Z141⟩,⟨(R u87 Z961 87),Z4684,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2030,Z5607,Z2030,Z2030⟩,⟨Z2684,Z6560,Z2684,Z2684⟩⟩,⟨⟨Z375,Z3694,Z7766,Z375⟩,⟨(R u24 (R u22 Z1195 22) 24),Z4899,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2169,Z5750,Z2169,Z2169⟩,⟨(R Z2907 u88 88),Z6867,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z551 79),Z3881,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z5035,Z1471,Z1471⟩,⟨Z2354,Z5871,Z2354,Z2354⟩,⟨Z3086,Z7020,Z3086,Z3086⟩⟩,⟨⟨Z720,Z4236,Z720,Z720⟩,⟨(R Z1763 u102 102),Z5186,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2528 113),Z6204,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3237 63),(R Z7227 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36026 ok36026)
