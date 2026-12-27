import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s26508 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939383852) (lf 8707755018878469062716) (lf 57349)) (node (lf 59926403964941) (lf 9298275989428408090648) (lf 59926403964941) (lf 59926403964941)) (node (lf 139103053766813) (lf 119854284357704) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227907) (lf 7748398199865981878284) (lf 3227907) (lf 3227907))) (node (node (lf 1155085) (lf 963875884313002048) (lf 120960775422044) (lf 1155085)) (node (lf 102816351084699) (lf 5234917420) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642313) (lf 990873288258060308) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522871) (lf 972875385979420692) (lf 3522871) (lf 3522871))) (node (node (lf 14429642899) (lf 981868287690473488) (lf 14429642899) (lf 14429642899)) (node (lf 1728707) (lf 1135002771931070510) (lf 1728707) (lf 1728707)) (node (lf 66528305913909) (lf 1098999263142838335) (lf 66528305913909) (lf 66528305913909)) (node (lf 3309929) (lf 882803388063301668) (lf 3309929) (lf 3309929))) (node (node (lf 270351) (lf 138546787287056) (lf 270351) (lf 270351)) (node (lf 981902380672499858) (lf 1116992771199713334) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329366109) (lf 882808885621522440) (lf 68727329366109) (lf 68727329366109)) (node (lf 13087146000) (lf 990907372917112870) (lf 13087146000) (lf 13087146000)))) (node (node (node (lf 1335431) (lf 1116988376039227438) (lf 9003074060844199149628) (lf 1335431)) (node (lf 32439284441139) (lf 783712102706954268) (lf 32439284441139) (lf 32439284441139)) (node (lf 876645) (lf 136347495825486) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 8707709956493916209164) (lf 3457297) (lf 3457297))) (node (node (lf 11745222795) (lf 7516782659) (lf 11745222795) (lf 11745222795)) (node (lf 68723570860085) (lf 1116994970222805036) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941613) (lf 129749620351014) (lf 1941613) (lf 1941613)) (node (lf 3195205) (lf 972885281584218132) (lf 3195205) (lf 3195205))) (node (node (lf 10805780629) (lf 5637505040) (lf 10805780629) (lf 10805780629)) (node (lf 98531217821735768159698950) (lf 102260219002932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147479) (lf 1098955282677071880) (lf 8121147479) (lf 8121147479)) (node (lf 3252619) (lf 909834881834975268) (lf 3252619) (lf 3252619))) (node (node (lf 1564815) (lf 864774695634173976) (lf 1564815) (lf 1564815)) (node (lf 12618104422856248672278) (lf 963872580610621498) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224719037) (lf 945864778902454280) (lf 141304224719037) (lf 141304224719037)) (node (lf 878307490654584856) (lf 8117450191423830261802) (lf 878307490654584856) (lf 878307490654584856)))) (node (node (node (lf 2483200005) (lf 138551552344116) (lf 990910678431400004) (lf 2483200005)) (node (lf 64324987412501) (lf 864776895597117468) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990891) (lf 107758515421192) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 990868890815528972) (lf 3359007) (lf 3359007))) (node (node (lf 12013707411) (lf 136352529055822) (lf 12013707411) (lf 12013707411)) (node (lf 139101174472891) (lf 138546787188780) (lf 139101174472891) (lf 139101174472891)) (node (lf 7584211023) (lf 1098981670956818492) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 8707809040083765051412) (lf 3342667) (lf 3342667))) (node (node (lf 12550627467) (lf 4832264208) (lf 12550627467) (lf 12550627467)) (node (lf 12175328513094792527882) (lf 7516782644) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13872528070710259515496) (lf 107756703219720) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 3383707) (lf 990907372917112868) (lf 3383707) (lf 3383707))) (node (node (lf 352291) (lf 83567715975192) (lf 352291) (lf 352291)) (node (lf 136903762043033) (lf 1135012667535720512) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007727) (lf 129749620686856) (lf 1007727) (lf 1007727)) (node (lf 107212853051420) (lf 972880885550907442) (lf 107212853051420) (lf 107212853051420)))) (node (node (node (lf 40133852274697) (lf 107214866546746) (lf 990900776652734534) (lf 40133852274697)) (node (lf 16711606425) (lf 1116978477548601372) (lf 16711606425) (lf 16711606425)) (node (lf 6778560549) (lf 945832893937762316) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 801722100888158228) (lf 3326247) (lf 3326247))) (node (node (lf 86321931657349) (lf 1135026963804553306) (lf 86321931657349) (lf 86321931657349)) (node (lf 1581121) (lf 95662343880750) (lf 1581121) (lf 1581121)) (node (lf 7718199347) (lf 118760812568650) (lf 7718199347) (lf 7718199347)) (node (lf 3490139) (lf 120952453382180) (lf 3490139) (lf 3490139))) (node (node (lf 103914386186381) (lf 105560632983568) (lf 103914386186381) (lf 103914386186381)) (node (lf 1062970471896088716) (lf 1135043453861691444) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8389615707) (lf 891806189405683720) (lf 8389615707) (lf 8389615707)) (node (lf 107214597963792) (lf 1062942977795899430) (lf 107214597963792) (lf 107214597963792))) (node (node (lf 58827026571307) (lf 963853888912949272) (lf 58827026571307) (lf 58827026571307)) (node (lf 1126020867820241050) (lf 1135012667536048192) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105473) (lf 846753699786424332) (lf 2105473) (lf 2105473)) (node (lf 963859940924637212) (lf 1098997068280528946) (lf 963859940924637212) (lf 963859940924637212))))) (node (node (node (node (lf 90119) (lf 119857706909740) (lf 972892980850081852) (lf 90119)) (node (lf 59927477723149) (lf 837755296490553372) (lf 59927477723149) (lf 59927477723149)) (node (lf 16980353181) (lf 1135043453861691464) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 8707628891700623392780) (lf 3326211) (lf 3326211))) (node (node (lf 24740152582149) (lf 107215269527616) (lf 134154915053672) (lf 24740152582149)) (node (lf 7010609527555859234970) (lf 136347495333932) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315742795) (lf 107758515421220) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 9002812830075578630164) (lf 3522875) (lf 3522875))) (node (node (lf 7896026202252887867526) (lf 85764859985936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11953868501719538221060) (lf 1135002771931168814) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 112434676543674628493180980) (lf 134148204068959) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3309933) (lf 1062947375842476068) (lf 3309933) (lf 3309933))) (node (node (lf 778267) (lf 136347495825424) (lf 778267) (lf 778267)) (node (lf 51132995625029) (lf 963870383332311094) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672658419804) (lf 118759872757768) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (node (lf 138551552344080) (lf 129749620686886) (lf 138551552344080) (lf 138551552344080)))) (node (node (node (lf 1597579) (lf 102265520603188) (lf 8117459212916736180292) (lf 1597579)) (node (lf 102816619585683) (lf 85766739230748) (lf 102816619585683) (lf 102816619585683)) (node (lf 942187) (lf 1117012562409111636) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 882782499758440460) (lf 3277077) (lf 3277077))) (node (node (lf 10035172900632860393480) (lf 136352529055816) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35738221977645) (lf 105558753935404) (lf 35738221977645) (lf 35738221977645)) (node (lf 68727060930661) (lf 846774592856358962) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342661) (lf 9002893894868871446548) (lf 3342661) (lf 3342661))) (node (node (lf 972865490711134356) (lf 136347495268368) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 126457193447558) (lf 105557948629044) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986667575) (lf 882786895388639240) (lf 7986667575) (lf 7986667575)) (node (lf 3473785) (lf 107759119400996) (lf 3473785) (lf 3473785))) (node (node (lf 2214830097) (lf 963853888912719896) (lf 2214830097) (lf 2214830097)) (node (lf 119311441748119) (lf 102260219166778) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664395965) (lf 1098987168514752520) (lf 139104664395965) (lf 139104664395965)) (node (lf 107212584894488) (lf 8707755008982864412714) (lf 107212584894488) (lf 107212584894488)))) (node (node (node (lf 13221601413) (lf 107214598160438) (lf 990899677141106756) (lf 13221601413)) (node (lf 64324987297813) (lf 9150449837458353291292) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990819) (lf 6980100104) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 9003074034455920082956) (lf 3490079) (lf 3490079))) (node (node (lf 12013756563) (lf 10939662420) (lf 12013756563) (lf 12013756563)) (node (lf 138551351550138) (lf 117653516222508) (lf 138551351550138) (lf 138551351550138)) (node (lf 16040911023) (lf 118760409915460) (lf 16040911023) (lf 16040911023)) (node (lf 3490127) (lf 1062968269248233492) (lf 3490127) (lf 3490127))) (node (node (lf 33537050976269) (lf 7516618768) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663173) (lf 119852807864372) (lf 1663173) (lf 1663173)) (node (lf 1693423836756607080) (lf 14495809544) (lf 1693423836756607080) (lf 1693423836756607080)) (node (lf 3506559) (lf 14496366628) (lf 3506559) (lf 3506559))) (node (node (lf 29140078338053) (lf 1116976278525083672) (lf 29140078338053) (lf 29140078338053)) (node (lf 51133398278219) (lf 1116998268757852224) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 6272559594774731063308) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (node (lf 107212853116956) (lf 9002857882564526833714) (lf 107212853116956) (lf 107212853116956)))) (node (node (node (lf 1812045835) (lf 102265521045562) (lf 8117513259410799607882) (lf 1812045835)) (node (lf 2039961) (lf 95661001654316) (lf 2039961) (lf 2039961)) (node (lf 134156258156740) (lf 1062926485121916940) (lf 134156258156740) (lf 134156258156740)) (node (lf 3359023) (lf 990873288056291348) (lf 3359023) (lf 3359023))) (node (node (lf 83572884127876) (lf 138549404860528) (lf 83572884127876) (lf 83572884127876)) (node (lf 11806492703664705601568) (lf 819750794525327406) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443662515) (lf 1098989367538212938) (lf 16443662515) (lf 16443662515)) (node (lf 3293533) (lf 801734195516096548) (lf 3293533) (lf 3293533))) (node (node (lf 103914654638221) (lf 5637734416) (lf 103914654638221) (lf 103914654638221)) (node (lf 12322920488879339913230) (lf 864791189650931766) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980599019) (lf 93465468026888) (lf 16980599019) (lf 16980599019)) (node (lf 107215269134352) (lf 1098976173398310950) (lf 107215269134352) (lf 107215269134352))) (node (node (lf 129205167055019) (lf 83568521494552) (lf 129205167055019) (lf 129205167055019)) (node (lf 68725718605909) (lf 119852807864392) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034801) (lf 118756651335692) (lf 8658034801) (lf 8658034801)) (node (lf 107212853608476) (lf 9003074055346641010738) (lf 107212853608476) (lf 107212853608476))))) (node (node (node (node (lf 77978150488493595035746308) (lf 138549404860460) (lf 990910677894529084) (lf 77978150488493595035746308)) (node (lf 11745452175) (lf 85767544471580) (lf 11745452175) (lf 11745452175)) (node (lf 1810649) (lf 136347495596110) (lf 1810649) (lf 1810649)) (node (lf 3293449) (lf 801717706465624076) (lf 3293449) (lf 3293449))) (node (node (lf 9887652997285959254020) (lf 1135014321366990912) (lf 9003074078436385194076) (lf 9887652997285959254020)) (node (lf 9224227823600260169882) (lf 100061195714604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16846266603) (lf 14496292900) (lf 16846266603) (lf 16846266603)) (node (lf 3375425) (lf 972880883537641492) (lf 3375425) (lf 3375425))) (node (node (lf 10330320810210796666888) (lf 85766739034128) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 15369543813) (lf 864791188308672564) (lf 15369543813) (lf 15369543813)) (node (lf 1135043461982863588) (lf 765688905285599240) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3408241) (lf 909830483788398628) (lf 3408241) (lf 3408241))) (node (node (lf 86441664369572614215221262) (lf 6420169582758764707864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 46734814781461) (lf 864793387868880954) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852565098911132447113276) (lf 1098981670956531720) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (node (lf 107212584615960) (lf 7231970447087142141994) (lf 107212584615960) (lf 107212584615960)))) (node (node (node (lf 1089541) (lf 10939334708) (lf 7748542345840383574084) (lf 1089541)) (node (lf 1089971177395601554) (lf 1116978477548339228) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1925349) (lf 9150566962934502342742) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 8707754992490189996044) (lf 3424537) (lf 3424537))) (node (node (lf 1224996691971768328) (lf 138551552344136) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 68723839311917) (lf 1116998268757737516) (lf 68723839311917) (lf 68723839311917)) (node (lf 13429788193594314407980) (lf 882808887433527356) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3293511) (lf 891794097059708948) (lf 3293511) (lf 3293511))) (node (node (lf 6107127827) (lf 95662343831568) (lf 6107127827) (lf 6107127827)) (node (lf 57729259986953) (lf 981890277923356724) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712130743) (lf 990873288056143880) (lf 16712130743) (lf 16712130743)) (node (lf 3219847) (lf 990900775847247908) (lf 3219847) (lf 3219847))) (node (node (lf 4362346513) (lf 783709901536215064) (lf 4362346513) (lf 4362346513)) (node (lf 135804116164807) (lf 9150548933142830039098) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513899808129212) (lf 115455700910088) (lf 9445872513899808129212) (lf 9445872513899808129212)) (node (lf 981891931351760920) (lf 1098997067743658026) (lf 981891931351760920) (lf 981891931351760920)))) (node (node (node (lf 2617319431) (lf 981891933365026870) (lf 1098986069003403332) (lf 2617319431)) (node (lf 12282388631) (lf 963856087936204828) (lf 12282388631) (lf 12282388631)) (node (lf 7852597349) (lf 76972189581324) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 882786895388770324) (lf 3227941) (lf 3227941))) (node (node (lf 29139004497941) (lf 981902379597906006) (lf 29139004497941) (lf 29139004497941)) (node (lf 532543) (lf 138546787287084) (lf 532543) (lf 532543)) (node (lf 1657386792662171752) (lf 1098986069003329604) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3227987) (lf 9003001981259928535060) (lf 3227987) (lf 3227987))) (node (node (lf 85835946946058649289785356) (lf 963870381587218448) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15906463885) (lf 117653516222516) (lf 15906463885) (lf 15906463885)) (node (lf 141303956283609) (lf 134148203511816) (lf 141303956283609) (lf 141303956283609)) (node (lf 107212584452112) (lf 1062970465587003428) (lf 107212584452112) (lf 107212584452112))) (node (node (lf 10773348927598900822020) (lf 837753101091291160) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 138003542139091) (lf 105560633147456) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 7748299120674179547148) (lf 2105535) (lf 2105535)) (node (lf 864780749122306076) (lf 9002893911361545863218) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 9597722763) (lf 1135009371618508858) (lf 990910679370924114) (lf 9597722763)) (node (lf 32439015923739) (lf 95663149137964) (lf 32439015923739) (lf 32439015923739)) (node (lf 6912794663) (lf 801722103908155412) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 6936741465019331723284) (lf 3162419) (lf 3162419))) (node (node (lf 1677910035) (lf 702645106632753168) (lf 1677910035) (lf 1677910035)) (node (lf 2105537) (lf 837765195719196718) (lf 2105537) (lf 2105537)) (node (lf 16846315699) (lf 1062964968028889170) (lf 16846315699) (lf 16846315699)) (node (lf 3162467) (lf 909820588183601188) (lf 3162467) (lf 3162467))) (node (node (lf 6936696433977169445004) (lf 138546787188752) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 102157552558725185994768402) (lf 100060793208886) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315707) (lf 882803388063301640) (lf 16846315707) (lf 16846315707)) (node (lf 13086867472) (lf 103361072824358) (lf 13086867472) (lf 13086867472))) (node (node (lf 1053937981793255562) (lf 83570400591896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1567320846287716436) (lf 117653516222536) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2105597) (lf 1098955282677268492) (lf 2105597) (lf 2105597)) (node (lf 95668450738220) (lf 8117450201319434911804) (lf 95668450738220) (lf 95668450738220))))) (node (node (node (node (lf 1335429) (lf 107214061289518) (lf 990895279094595644) (lf 1335429)) (node (lf 1071961176664260750) (lf 1134992876326191132) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 17248755873) (lf 1117010363385823310) (lf 17248755873) (lf 17248755873)) (node (lf 3326221) (lf 7748479264659274694668) (lf 3326221) (lf 3326221))) (node (node (lf 1171471) (lf 117660831105096) (lf 1171471) (lf 1171471)) (node (lf 35738222026781) (lf 864793387331960876) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040943787) (lf 134148203995172) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 9002857866071852417044) (lf 3506497) (lf 3506497))) (node (node (lf 1261025489527668744) (lf 3490021392) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 98531217821735768226848834) (lf 1116992771199516724) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 138555110105316) (lf 891789696731021320) (lf 138555110105316) (lf 138555110105316)) (node (lf 3506545) (lf 103361072824356) (lf 3506545) (lf 3506545))) (node (node (lf 1269911) (lf 702645112269930520) (lf 1269911) (lf 1269911)) (node (lf 64327672045589) (lf 864793390553235514) (lf 64327672045589) (lf 64327672045589)) (node (lf 139105067245757) (lf 107759119400968) (lf 139105067245757) (lf 139105067245757)) (node (lf 878301993096364056) (lf 8707709972986590625834) (lf 878301993096364056) (lf 878301993096364056)))) (node (node (node (lf 4630585349) (lf 119857706909748) (lf 8117513256112264724548) (lf 4630585349)) (node (lf 33538661834773) (lf 7084387479601361141788) (lf 33538661834773) (lf 33538661834773)) (node (lf 1925351) (lf 76972189384712) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 990910674673303564) (lf 3391773) (lf 3391773))) (node (node (lf 5570256915) (lf 119859854393422) (lf 5570256915) (lf 5570256915)) (node (lf 68723570810909) (lf 117653516124204) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980484325) (lf 990895278490615868) (lf 16980484325) (lf 16980484325)) (node (lf 3195211) (lf 9002920916466635718676) (lf 3195211) (lf 3195211))) (node (node (lf 12550643867) (lf 1135002771930857488) (lf 12550643867) (lf 12550643867)) (node (lf 1477237857281687560) (lf 5235081268) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16577781943) (lf 2550431752) (lf 16577781943) (lf 16577781943)) (node (lf 3441021) (lf 945866977925742628) (lf 3441021) (lf 3441021))) (node (node (lf 1581217) (lf 783709905562746904) (lf 1581217) (lf 1581217)) (node (lf 1108004270018969750) (lf 963875879145504832) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1056887) (lf 129756868476936) (lf 1056887) (lf 1056887)) (node (lf 1116999920173121560) (lf 9003074050948594499626) (lf 1116999920173121560) (lf 1116999920173121560)))) (node (node (node (lf 13355901063) (lf 1135007172595253302) (lf 8117513257211776352326) (lf 13355901063)) (node (lf 12953510041) (lf 85767544750108) (lf 12953510041) (lf 12953510041)) (node (lf 7315693637) (lf 846753702135431180) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 990873288056274964) (lf 3162407) (lf 3162407))) (node (node (lf 83418980732527781374738436) (lf 1135024766928781398) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581247) (lf 1117012562409111596) (lf 1581247) (lf 1581247)) (node (lf 1990771) (lf 990900776048754758) (lf 1990771) (lf 1990771)) (node (lf 3424599) (lf 93461307244580) (lf 3424599) (lf 3424599))) (node (node (lf 85837127663781805736230924) (lf 105557948629008) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1941725) (lf 1117010363385823284) (lf 1941725) (lf 1941725)) (node (lf 1153058410315284696) (lf 129749620146184) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 13086588944) (lf 1099008059235991588) (lf 13086588944) (lf 13086588944))) (node (node (lf 10847144907794593103878) (lf 9150449835259330035736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 138003407855771) (lf 9150548936441364922432) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023663) (lf 8707529812508821061644) (lf 2023663) (lf 2023663)) (node (lf 107212853280796) (lf 9002920932959310135346) (lf 107212853280796) (lf 107212853280796)))) (node (node (node (lf 13624270987) (lf 107215269199936) (lf 8707854110164899299410) (lf 13624270987)) (node (lf 103916399648923) (lf 100059182432300) (lf 103916399648923) (lf 103916399648923)) (node (lf 66528037642343) (lf 891794096455729172) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359031) (lf 6936777493816350752788) (lf 3359031) (lf 3359031))) (node (node (lf 10268893331) (lf 864774695634010128) (lf 10268893331) (lf 10268893331)) (node (lf 680003) (lf 95662746697774) (lf 680003) (lf 680003)) (node (lf 66528306159669) (lf 129756868477023) (lf 66528306159669) (lf 66528306159669)) (node (lf 3309923) (lf 93465468026916) (lf 3309923) (lf 3309923))) (node (node (lf 8117414155484147122316) (lf 136347495546896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 120410953375891) (lf 100063074910262) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298289549712696230074) (lf 990889780730806280) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 117660831105040) (lf 118760409694246) (lf 117660831105040) (lf 117660831105040))) (node (node (lf 24741897609229) (lf 9298122867041077215256) (lf 24741897609229) (lf 24741897609229)) (node (lf 1810651) (lf 138546787287112) (lf 1810651) (lf 1810651)) (node (lf 3162371) (lf 1062926485121449996) (lf 3162371) (lf 3162371)) (node (lf 105564055535660) (lf 7453376421863937851452) (lf 105564055535660) (lf 105564055535660)))))) (node (node (node (node (node (lf 90117) (lf 13086916652) (lf 9002902924058358759484) (lf 90117)) (node (lf 33538124849165) (lf 783712100156801052) (lf 33538124849165) (lf 33538124849165)) (node (lf 2072797) (lf 1117012562409111624) (lf 2072797) (lf 2072797)) (node (lf 3285391) (lf 972870987395973132) (lf 3285391) (lf 3285391))) (node (node (lf 15944059559947) (lf 963877535526600768) (lf 1062970472834891868) (lf 15944059559947)) (node (lf 138001260109995) (lf 5637570604) (lf 138001260109995) (lf 138001260109995)) (node (lf 13282160193960349040712) (lf 81370840555540) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359035) (lf 8117369114535909539860) (lf 3359035) (lf 3359035))) (node (node (lf 12282159239) (lf 83570400100368) (lf 12282159239) (lf 12282159239)) (node (lf 1613893) (lf 95663149400110) (lf 1613893) (lf 1613893)) (node (lf 68727329169461) (lf 1098999263142862940) (lf 68727329169461) (lf 68727329169461)) (node (lf 3178861) (lf 891810587452260388) (lf 3178861) (lf 3178861))) (node (node (lf 778273) (lf 117655261069328) (lf 778273) (lf 778273)) (node (lf 1089988771729391762) (lf 100063075008566) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329366077) (lf 891816085010481160) (lf 68727329366077) (lf 68727329366077)) (node (lf 136350381572112) (lf 129756868476966) (lf 136350381572112) (lf 136350381572112)))) (node (node (node (lf 1597575) (lf 1135002774548742190) (lf 7453376426261984362564) (lf 1597575)) (node (lf 63225610018867) (lf 783712104586002460) (lf 63225610018867) (lf 63225610018867)) (node (lf 942181) (lf 1135043453861691470) (lf 942181) (lf 942181)) (node (lf 3490065) (lf 9002857861673805905932) (lf 3490065) (lf 3490065))) (node (node (lf 11745222791) (lf 13087146056) (lf 11745222791) (lf 11745222791)) (node (lf 33539064438813) (lf 1135009369000722476) (lf 33539064438813) (lf 33539064438813)) (node (lf 68727060930667) (lf 882798991828877354) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227973) (lf 8117450179329202356244) (lf 3227973) (lf 3227973))) (node (node (lf 119307817394325) (lf 117653515894800) (lf 119307817394325) (lf 119307817394325)) (node (lf 127008023044231) (lf 102262098051124) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121147447) (lf 81366276538376) (lf 8121147447) (lf 8121147447)) (node (lf 3375481) (lf 945863679390810148) (lf 3375481) (lf 3375481))) (node (node (lf 855771900466610318) (lf 83567715909656) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12618104422856248573974) (lf 102262098165818) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224653501) (lf 118760543928328) (lf 141304224653501) (lf 141304224653501)) (node (lf 89620398800920) (lf 882798992432857130) (lf 89620398800920) (lf 89620398800920)))) (node (node (node (lf 4630683653) (lf 837769597188259894) (lf 118760409989188) (lf 4630683653)) (node (lf 33538661720085) (lf 864776895999770652) (lf 33538661720085) (lf 33538661720085)) (node (lf 1925315) (lf 111057050353672) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 8707854071681992327180) (lf 3408159) (lf 3408159))) (node (node (lf 14161191059) (lf 138551552344142) (lf 14161191059) (lf 14161191059)) (node (lf 139100906021021) (lf 5637783596) (lf 139100906021021) (lf 139100906021021)) (node (lf 7584210991) (lf 891820484734795844) (lf 7584210991) (lf 7584210991)) (node (lf 3359055) (lf 9002956945263654748180) (lf 3359055) (lf 3359055))) (node (node (lf 14698373275) (lf 5234917392) (lf 14698373275) (lf 14698373275)) (node (lf 12175328519691862294538) (lf 136347495497780) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1693423836756623476) (lf 108856349065224) (lf 1693423836756623476) (lf 1693423836756623476)) (node (lf 3408255) (lf 1062964968028782628) (lf 3408255) (lf 3408255))) (node (node (lf 417827) (lf 83568118628376) (lf 417827) (lf 417827)) (node (lf 16711884953) (lf 105558754050112) (lf 16711884953) (lf 16711884953)) (node (lf 1007711) (lf 134148204068872) (lf 1007711) (lf 1007711)) (node (lf 783715955829489692) (lf 8117414167024857743410) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 9740205138888510980100) (lf 107214866595898) (lf 9003002008747719229510) (lf 9740205138888510980100)) (node (lf 1581209) (lf 1134992876326518812) (lf 1581209) (lf 1581209)) (node (lf 16443613413) (lf 118756651819020) (lf 16443613413) (lf 16443613413)) (node (lf 3162411) (lf 846758097832951828) (lf 3162411) (lf 3162411))) (node (node (lf 702645114753925252) (lf 1135026965952036954) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1441187619047702560) (lf 95663149187118) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16577896691) (lf 990902975072010314) (lf 16577896691) (lf 16577896691)) (node (lf 3178845) (lf 6979633188) (lf 3178845) (lf 3178845))) (node (node (lf 88521223348365) (lf 1116998268757737488) (lf 88521223348365) (lf 88521223348365)) (node (lf 61028197556295) (lf 7084387493895012302902) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389615675) (lf 909820588183601160) (lf 8389615675) (lf 8389615675)) (node (lf 102265520603152) (lf 846774590507466790) (lf 102265520603152) (lf 102265520603152))) (node (node (lf 90068884478223274941366282) (lf 83570400493592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1126020867820175514) (lf 9298276011418640646208) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8658067577) (lf 882782497342259212) (lf 8658067577) (lf 8658067577)) (node (lf 963877533110681628) (lf 9003001997752602951730) (lf 963877533110681628) (lf 963877533110681628))))) (node (node (node (node (lf 155655) (lf 10939662380) (lf 8117513251714218213436) (lf 155655)) (node (lf 1433647) (lf 864776894657429532) (lf 1433647) (lf 1433647)) (node (lf 778331) (lf 117653516222542) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 9002776796880513089548) (lf 3350935) (lf 3350935))) (node (node (lf 24740957921293) (lf 1116998271643877440) (lf 1099008065946943596) (lf 24740957921293)) (node (lf 9224227824150620029098) (lf 138546787024940) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315742763) (lf 108858027065380) (lf 7315742763) (lf 7315742763)) (node (lf 3178813) (lf 7231970434992514236436) (lf 3178813) (lf 3178813))) (node (node (lf 1253401) (lf 783712100156669968) (lf 1253401) (lf 1253401)) (node (lf 11953940559313576148996) (lf 1116988373153480750) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104933028083) (lf 1099008059235991647) (lf 139104933028083) (lf 139104933028083)) (node (lf 3342701) (lf 1098976173398310948) (lf 3342701) (lf 3342701))) (node (node (lf 188431) (lf 138546787516432) (lf 188431) (lf 188431)) (node (lf 64327672045651) (lf 9150548930943806783542) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792889672658419772) (lf 990895278289027080) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (node (lf 734172511369134104) (lf 134148204068902) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 1335443) (lf 105557411659811) (lf 891820485338775620) (lf 1335443)) (node (lf 133603213631667) (lf 85767141883932) (lf 133603213631667) (lf 133603213631667)) (node (lf 942115) (lf 136347495825492) (lf 942115) (lf 942115)) (node (lf 3326229) (lf 8707745985290935238668) (lf 3326229) (lf 3326229))) (node (node (lf 1224988445433233416) (lf 138546787188771) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35738221977629) (lf 963875879145439276) (lf 35738221977629) (lf 35738221977629)) (node (lf 68727060930605) (lf 882803389875388466) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162439) (lf 7748524305053594992660) (lf 3162439) (lf 3162439))) (node (node (lf 1269787) (lf 138546786959376) (lf 1269787) (lf 1269787)) (node (lf 1035945575395639430) (lf 105558351282228) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712130803) (lf 891794094777597960) (lf 16712130803) (lf 16712130803)) (node (lf 3506553) (lf 1062957271447273508) (lf 3506553) (lf 3506553))) (node (node (lf 4362346525) (lf 83570400264216) (lf 4362346525) (lf 4362346525)) (node (lf 135804250415303) (lf 963872580610670650) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345131228) (lf 111057654333448) (lf 9445872513900345131228) (lf 9445872513900345131228)) (node (lf 107212584943640) (lf 909820590197129258) (lf 107212584943640) (lf 107212584943640)))) (node (node (node (lf 13221666949) (lf 107214598209590) (lf 8707854102468317904964) (lf 13221666949)) (node (lf 11363716799950764785684) (lf 9298023790048298139676) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8929278100447367282850) (lf 129749620613128) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 765693303332306964) (lf 3522847) (lf 3522847))) (node (node (lf 14161240211) (lf 13087146068) (lf 14161240211) (lf 14161240211)) (node (lf 1135012671898730652) (lf 119852807913516) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 131407344877742) (lf 990899676537126980) (lf 131407344877742) (lf 131407344877742)) (node (lf 3539279) (lf 1098997066267262996) (lf 3539279) (lf 3539279))) (node (node (lf 51129237020685) (lf 136347495333904) (lf 51129237020685) (lf 51129237020685)) (node (lf 1810635) (lf 7516831796) (lf 1810635) (lf 1810635)) (node (lf 136905775554777) (lf 120952453365768) (lf 136905775554777) (lf 136905775554777)) (node (lf 3539327) (lf 129756868476964) (lf 3539327) (lf 3539327))) (node (node (lf 55528894341157) (lf 1134990677303001112) (lf 55528894341157) (lf 55528894341157)) (node (lf 67626206978123) (lf 1135012667535769664) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105595) (lf 6567707499954620760076) (lf 2105595) (lf 2105595)) (node (lf 819744752848519196) (lf 7305793456577180106802) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 2885787659) (lf 107214866874426) (lf 1098997069891141706) (lf 2885787659)) (node (lf 136352328237208) (lf 837765192095219756) (lf 136352328237208) (lf 136352328237208)) (node (lf 1892455) (lf 1098955282677751820) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 81370840088596) (lf 3408175) (lf 3408175))) (node (node (lf 85771907383428) (lf 138551552344176) (lf 85771907383428) (lf 85771907383428)) (node (lf 1441222253865320480) (lf 9297978763947629002798) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16577880275) (lf 118761349439570) (lf 16577880275) (lf 16577880275)) (node (lf 3342685) (lf 846770192460890148) (lf 3342685) (lf 3342685))) (node (node (lf 103914386137229) (lf 117653516124176) (lf 103914386137229) (lf 103914386137229)) (node (lf 50033618231379) (lf 7896071254737473241142) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599003) (lf 1062942977795899400) (lf 16980599003) (lf 16980599003)) (node (lf 10939334672) (lf 882808885621522470) (lf 10939334672) (lf 10939334672))) (node (node (lf 129204361715851) (lf 981868287690915864) (lf 129204361715851) (lf 129204361715851)) (node (lf 51133398294557) (lf 7516831816) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034753) (lf 990868890009763852) (lf 8658034753) (lf 8658034753)) (node (lf 1116982328255512604) (lf 7305793462074738245692) (lf 1116982328255512604) (lf 1116982328255512604))))) (node (node (node (node (lf 1106053) (lf 95668450787374) (lf 118759873118268) (lf 1106053)) (node (lf 16040452267) (lf 963856087935975452) (lf 16040452267) (lf 16040452267)) (node (lf 1810593) (lf 138546787287118) (lf 1810593) (lf 1810593)) (node (lf 3326217) (lf 9002812825677532119052) (lf 3326217) (lf 3326217))) (node (node (lf 10537246859) (lf 10939383880) (lf 1099008059235991656) (lf 10537246859)) (node (lf 1548349) (lf 963870381587218476) (lf 1548349) (lf 1548349)) (node (lf 15906726091) (lf 120952655151140) (lf 15906726091) (lf 15906726091)) (node (lf 3408193) (lf 8117414150532183326740) (lf 3408193) (lf 3408193))) (node (node (lf 1261025489527685140) (lf 85767544340496) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 125357547602052) (lf 100060793061428) (lf 125357547602052) (lf 125357547602052)) (node (lf 138555110105330) (lf 801717702841434120) (lf 138555110105330) (lf 138555110105330)) (node (lf 3441009) (lf 945859281344233508) (lf 3441009) (lf 3441009))) (node (node (lf 1319067) (lf 702645108243398680) (lf 1319067) (lf 1319067)) (node (lf 64327135158293) (lf 864793388271534138) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792886373586534460) (lf 945863679390810120) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (node (lf 783715955561054232) (lf 972880885014036522) (lf 783715955561054232) (lf 783715955561054232)))) (node (node (node (lf 872488965) (lf 4832387124) (lf 909834883848290372) (lf 872488965)) (node (lf 1089973376418857106) (lf 1134992876326256668) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990885) (lf 1117010363386036310) (lf 1990885) (lf 1990885)) (node (lf 3473689) (lf 972892977628856332) (lf 3473689) (lf 3473689))) (node (node (lf 1204243) (lf 13086916686) (lf 1204243) (lf 1204243)) (node (lf 68723839311901) (lf 1135012667535654956) (lf 68723839311901) (lf 68723839311901)) (node (lf 13429788191944845590572) (lf 891816086688284732) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375433) (lf 9002902902068126203924) (lf 3375433) (lf 3375433))) (node (node (lf 6107389979) (lf 95663149137936) (lf 6107389979) (lf 6107389979)) (node (lf 57729259970569) (lf 105560632983604) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577880279) (lf 81370839941128) (lf 16577880279) (lf 16577880279)) (node (lf 3375485) (lf 108858631045156) (lf 3375485) (lf 3375485))) (node (node (lf 12953329821) (lf 6862972505321892069400) (lf 12953329821) (lf 12953329821)) (node (lf 1108004270019068102) (lf 1116994970223247418) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9335178535360133824700) (lf 1098993765584617480) (lf 9335178535360133824700) (lf 9335178535360133824700)) (node (lf 89620399128600) (lf 990885383489945642) (lf 89620399128600) (lf 89620399128600)))) (node (node (node (lf 4764803079) (lf 100066497790006) (lf 9003074065242245660740) (lf 4764803079)) (node (lf 16577388723) (lf 85769423749148) (lf 16577388723) (lf 16577388723)) (node (lf 7047258181) (lf 76972189597708) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 891794094777729044) (lf 3260709) (lf 3260709))) (node (node (lf 46731190542357) (lf 117658683834454) (lf 46731190542357) (lf 46731190542357)) (node (lf 516155) (lf 117655261069356) (lf 516155) (lf 516155)) (node (lf 1657395039200723052) (lf 909835982755938374) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3277139) (lf 1062930883168501780) (lf 3277139) (lf 3277139))) (node (node (lf 85837127663781805736280084) (lf 1116992771199516688) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1810629) (lf 7516880948) (lf 1810629) (lf 1810629)) (node (lf 17249018101) (lf 97859890626568) (lf 17249018101) (lf 17249018101)) (node (lf 89620666875920) (lf 1098999263142838308) (lf 89620666875920) (lf 89620666875920))) (node (node (lf 88255274414894044026257412) (lf 864774696171208728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 121510733439131) (lf 1116998268757901376) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056439) (lf 972858892767887372) (lf 2056439) (lf 2056439)) (node (lf 878307490923020316) (lf 891810589734125618) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 10403029131) (lf 1135014320964337722) (lf 1062968273408983122) (lf 10403029131)) (node (lf 94905178124558541550665754) (lf 95665028186156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911047) (lf 846758098034458644) (lf 16040911047) (lf 16040911047)) (node (lf 3391797) (lf 972870987932844052) (lf 3391797) (lf 3391797))) (node (node (lf 3691192343) (lf 83565836697616) (lf 3691192343) (lf 3691192343)) (node (lf 565315) (lf 9150422825756193669166) (lf 565315) (lf 565315)) (node (lf 16309182643) (lf 1098993765584724050) (lf 16309182643) (lf 16309182643)) (node (lf 3195235) (lf 945849385739436068) (lf 3195235) (lf 3195235))) (node (node (lf 8117288054694580748428) (lf 5637783568) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 102158438020455122562727954) (lf 100061195862070) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846250203) (lf 891810587452260360) (lf 16846250203) (lf 16846250203)) (node (lf 10939432976) (lf 1062952873400696870) (lf 10939432976) (lf 10939432976))) (node (node (lf 1053944578863022218) (lf 1116976278525345816) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1567303803656110108) (lf 119852807913544) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 17249050817) (lf 765688905285812236) (lf 17249050817) (lf 17249050817)) (node (lf 10939170860) (lf 882808888037507132) (lf 10939170860) (lf 10939170860))))) (node (node (node (node (lf 1597573) (lf 107214061338670) (lf 9003002003250161090620) (lf 1597573)) (node (lf 1581231) (lf 783712100559470620) (lf 1581231) (lf 1581231)) (node (lf 2105505) (lf 1135024762163740750) (lf 2105505) (lf 2105505)) (node (lf 3375377) (lf 972880883000770572) (lf 3375377) (lf 3375377))) (node (node (lf 3154255887) (lf 119859854393416) (lf 3154255887) (lf 3154255887)) (node (lf 68723839311931) (lf 102259413696556) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846250187) (lf 107758515421222) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 7305793440084505690132) (lf 3522881) (lf 3522881))) (node (node (lf 10268893333) (lf 105557411594256) (lf 10268893333) (lf 10268893333)) (node (lf 98530627489893313900199942) (lf 864793387331960884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023543) (lf 118756651139080) (lf 2023543) (lf 2023543)) (node (lf 3539313) (lf 1062952873400696868) (lf 3539313) (lf 3539313))) (node (node (lf 1269903) (lf 9150287705672744402968) (lf 1269903) (lf 1269903)) (node (lf 64327135043605) (lf 9150449853951027707962) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067180221) (lf 1062957271447273480) (lf 139105067180221) (lf 139105067180221)) (node (lf 837759151089598488) (lf 9002857878166480322602) (lf 837759151089598488) (lf 837759151089598488)))) (node (node (node (lf 1409392645) (lf 10939662388) (lf 945863680867319876) (lf 1409392645)) (node (lf 64325524299827) (lf 837755297430192156) (lf 64325524299827) (lf 64325524299827)) (node (lf 1990887) (lf 81370235961352) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 118756651892748) (lf 3473693) (lf 3473693))) (node (node (lf 5570453523) (lf 10939662414) (lf 5570453523) (lf 5570453523)) (node (lf 68723570745373) (lf 119852807815212) (lf 68723570745373) (lf 68723570745373)) (node (lf 138554371817700) (lf 103361072848956) (lf 138554371817700) (lf 138554371817700)) (node (lf 3244363) (lf 972892978165727252) (lf 3244363) (lf 3244363))) (node (node (lf 14698127515) (lf 100059182432272) (lf 14698127515) (lf 14698127515)) (node (lf 1663051) (lf 5637734452) (lf 1663051) (lf 1663051)) (node (lf 16577650871) (lf 93461307228168) (lf 16577650871) (lf 16577650871)) (node (lf 3473789) (lf 118760812396580) (lf 3473789) (lf 3473789))) (node (node (lf 1335331) (lf 9297942723055982067736) (lf 1335331) (lf 1335331)) (node (lf 1108003719927611542) (lf 981890277923422272) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1056879) (lf 134154915053576) (lf 1056879) (lf 1056879)) (node (lf 1134996726496591896) (lf 7231970451485188653106) (lf 1134996726496591896) (lf 1134996726496591896)))) (node (node (node (lf 108861718642823) (lf 1135014320695902262) (lf 945864780378947654) (lf 108861718642823)) (node (lf 16711688375) (lf 963856087936253980) (lf 16711688375) (lf 16711688375)) (node (lf 7315693605) (lf 882782499154460684) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 81370840072212) (lf 3211559) (lf 3211559))) (node (node (lf 83418980840614172431630340) (lf 119857707090010) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564859) (lf 136347495825452) (lf 1564859) (lf 1564859)) (node (lf 7852679251) (lf 108858631249990) (lf 7852679251) (lf 7852679251)) (node (lf 3473751) (lf 103358119854116) (lf 3473751) (lf 3473751))) (node (node (lf 86322065875085) (lf 105558351282192) (lf 86322065875085) (lf 86322065875085)) (node (lf 1810573) (lf 119854284357684) (lf 1810573) (lf 1810573)) (node (lf 2056315) (lf 134148203528200) (lf 2056315) (lf 2056315)) (node (lf 10939170832) (lf 846770192460890150) (lf 10939170832) (lf 10939170832))) (node (node (lf 10847144912192639614982) (lf 9298023787849274884120) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 138003407790235) (lf 981890279399964736) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023615) (lf 9002677717688710758412) (lf 2023615) (lf 2023615)) (node (lf 89620667285532) (lf 990910677223440434) (lf 89620667285532) (lf 89620667285532)))) (node (node (node (lf 11476885643) (lf 105564055650368) (lf 9003002015344788996178) (lf 11476885643)) (node (lf 138001394393267) (lf 102258474123308) (lf 138001394393267) (lf 138001394393267)) (node (lf 62129454243913) (lf 909808494965243924) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408183) (lf 7231925398996240449556) (lf 3408183) (lf 3408183))) (node (node (lf 10268893319) (lf 83567715745808) (lf 10268893319) (lf 10268893319)) (node (lf 1614019) (lf 95663149350958) (lf 1614019) (lf 1614019)) (node (lf 68727329415253) (lf 134154915053631) (lf 68727329415253) (lf 68727329415253)) (node (lf 3342691) (lf 1062942977795899428) (lf 3342691) (lf 3342691))) (node (node (lf 8117414157133615890572) (lf 119852807913488) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 133605092909203) (lf 1116992771199664182) (lf 133605092909203) (lf 133605092909203)) (node (lf 2072701) (lf 97863514603528) (lf 2072701) (lf 2072701)) (node (lf 119857706909712) (lf 990899676335603750) (lf 119857706909712) (lf 119857706909712))) (node (node (lf 59926403964965) (lf 981868289167409176) (lf 59926403964965) (lf 59926403964965)) (node (lf 16980353243) (lf 981902372551442504) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 6936741460621285212172) (lf 3187075) (lf 3187075)) (node (lf 107215269134380) (lf 972886383780216892) (lf 107215269134380) (lf 107215269134380)))))) (node (node (node (node (node (lf 155653) (lf 117658683621420) (lf 909830485801779260) (lf 155653)) (node (lf 59927477723173) (lf 85765396987932) (lf 59927477723173) (lf 59927477723173)) (node (lf 1810589) (lf 136347495825480) (lf 1810589) (lf 1810589)) (node (lf 3293443) (lf 8117333081340843999244) (lf 3293443) (lf 3293443))) (node (node (lf 24740152582155) (lf 981890282822516800) (lf 1098999269853921372) (lf 24740152582155)) (node (lf 138001260109979) (lf 117653515960364) (lf 138001260109979) (lf 138001260109979)) (node (lf 13282196222757368004680) (lf 1062930883168428052) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391803) (lf 801722104512135188) (lf 3391803) (lf 3391803))) (node (node (lf 14429642887) (lf 1116976278524854288) (lf 14429642887) (lf 14429642887)) (node (lf 55531042054213) (lf 95665028497454) (lf 55531042054213) (lf 55531042054213)) (node (lf 112434676557187077582389332) (lf 129749620686943) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3244397) (lf 118759201587236) (lf 3244397) (lf 3244397))) (node (node (lf 221207) (lf 1117010363385823248) (lf 221207) (lf 221207)) (node (lf 1089990970752647314) (lf 1116992771199762486) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727329235005) (lf 909830483788398600) (lf 68727329235005) (lf 68727329235005)) (node (lf 136352529055760) (lf 134154915053606) (lf 136352529055760) (lf 136352529055760)))) (node (node (node (lf 1204363) (lf 100066497314868) (lf 7748524331441874059332) (lf 1204363)) (node (lf 32439150206995) (lf 837755296490618908) (lf 32439150206995) (lf 32439150206995)) (node (lf 876647) (lf 117655261069396) (lf 876647) (lf 876647)) (node (lf 3522833) (lf 7305793435686459179020) (lf 3522833) (lf 3522833))) (node (node (lf 95667109314694) (lf 136347495497763) (lf 95667109314694) (lf 95667109314694)) (node (lf 68723570860077) (lf 105557948629036) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129722712109) (lf 990885382885965866) (lf 62129722712109) (lf 62129722712109)) (node (lf 3260741) (lf 882786897804951572) (lf 3260741) (lf 3260741))) (node (node (lf 14563877013) (lf 119852807585808) (lf 14563877013) (lf 14563877013)) (node (lf 126458200121538) (lf 1116994970222805044) (lf 126458200121538) (lf 126458200121538)) (node (lf 7986896983) (lf 801722100888010760) (lf 7986896983) (lf 7986896983)) (node (lf 3424633) (lf 118760409694244) (lf 3424633) (lf 3424633))) (node (node (lf 1318945) (lf 83568118562840) (lf 1318945) (lf 1318945)) (node (lf 119311441748167) (lf 1116994970222919738) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664527069) (lf 990900775847247880) (lf 139104664527069) (lf 139104664527069)) (node (lf 107212584845336) (lf 8707746001783609655338) (lf 107212584845336) (lf 107212584845336)))) (node (node (node (lf 4630814725) (lf 878304194132918326) (lf 1062968272469459012) (lf 4630814725)) (node (lf 64325524299813) (lf 7896071240443822080028) (lf 64325524299813) (lf 64325524299813)) (node (lf 1925283) (lf 14496292872) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 9003001976861882023948) (lf 3440927) (lf 3440927))) (node (node (lf 12013723795) (lf 117660831105108) (lf 12013723795) (lf 12013723795)) (node (lf 139101174472861) (lf 119852807864364) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449731119) (lf 909834883244310596) (lf 7449731119) (lf 7449731119)) (node (lf 3440975) (lf 990910675210174484) (lf 3440975) (lf 3440975))) (node (node (lf 8043618171440365453450) (lf 5637570576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99740291233317385788735498) (lf 138546787188788) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1693419988264583272) (lf 111055640756232) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 3441023) (lf 1098993765584617508) (lf 3441023) (lf 3441023))) (node (node (lf 1400995) (lf 83568521281560) (lf 1400995) (lf 1400995)) (node (lf 136354006220952) (lf 963875879145553984) (lf 136354006220952) (lf 136354006220952)) (node (lf 974959) (lf 1099008059235991560) (lf 974959) (lf 974959)) (node (lf 878297595318222876) (lf 846774593460338738) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 9740205143286557491204) (lf 107214866645050) (lf 1062958370959196230) (lf 9740205143286557491204)) (node (lf 2040001) (lf 1134992876326748188) (lf 2040001) (lf 2040001)) (node (lf 15906676933) (lf 990868890211549196) (lf 15906676933) (lf 15906676933)) (node (lf 3195179) (lf 882786895388786708) (lf 3195179) (lf 3195179))) (node (node (lf 702645114753925252) (lf 136350381572208) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1441222253865320508) (lf 1116988373152989230) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 16846332147) (lf 111057654505546) (lf 16846332147) (lf 16846332147)) (node (lf 3244381) (lf 129749620146212) (lf 3244381) (lf 3244381))) (node (node (lf 103914654638229) (lf 1135012667535654928) (lf 103914654638229) (lf 103914654638229)) (node (lf 12322848423038629232654) (lf 864791188845625398) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8255135803) (lf 945849385739436040) (lf 8255135803) (lf 8255135803)) (node (lf 107214866432016) (lf 118759201587238) (lf 107214866432016) (lf 107214866432016))) (node (node (lf 90068884532266470469812234) (lf 1116976278525247512) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1126020317460381850) (lf 5637783624) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8658067569) (lf 891789696731217932) (lf 8658067569) (lf 8658067569)) (node (lf 981891931620196380) (lf 1062947375842918450) (lf 981891931620196380) (lf 981891931620196380))))) (node (node (node (node (lf 155659) (lf 136350381572140) (lf 945859282820808764) (lf 155659)) (node (lf 11142328850567594852366) (lf 85766739165212) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 778327) (lf 119852807913550) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 6936777489418304241676) (lf 3178761) (lf 3178761))) (node (node (lf 9887580933094851559428) (lf 1116999922857476160) (lf 1062970465587101788) (lf 9887580933094851559428)) (node (lf 9224227824150620029082) (lf 100060390408236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181262891) (lf 111057050353700) (lf 7181262891) (lf 7181262891)) (node (lf 3277117) (lf 7453331363877431509012) (lf 3277117) (lf 3277117))) (node (node (lf 13745439023113) (lf 85765396856848) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681115941660810297348) (lf 1135002771931398190) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104933028069) (lf 666609712007053320) (lf 139104933028069) (lf 139104933028069)) (node (lf 3285391) (lf 882808885621522468) (lf 3285391) (lf 3285391))) (node (node (lf 778263) (lf 1135043453861691408) (lf 778263) (lf 778263)) (node (lf 51132995624981) (lf 9150566945342316298294) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792889672658288700) (lf 103361072824328) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 878287699444989976) (lf 1099008059235991590) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 1597587) (lf 105557613084724) (lf 8707755023276515573828) (lf 1597587)) (node (lf 837769598262853778) (lf 85767544537116) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 106994141370981130044981282) (lf 138546787516500) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375385) (lf 9002893890470824935436) (lf 3375385) (lf 3375385))) (node (node (lf 1224996691971784716) (lf 138549404860488) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 68723839311925) (lf 981890277923356716) (lf 68723839311925) (lf 68723839311925)) (node (lf 13429788193594314408036) (lf 118759201955890) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211591) (lf 972886381095862292) (lf 3211591) (lf 3211591))) (node (node (lf 3959660571) (lf 95661001654288) (lf 3959660571) (lf 3959660571)) (node (lf 57729259987013) (lf 105558753935412) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712130791) (lf 945837291111350280) (lf 16712130791) (lf 16712130791)) (node (lf 3539321) (lf 1098986069003108388) (lf 3539321) (lf 3539321))) (node (node (lf 2214797329) (lf 1116976278525018136) (lf 2214797329) (lf 2214797329)) (node (lf 119311441649815) (lf 1116994970222968890) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131196) (lf 118761349333000) (lf 9445872513900345131196) (lf 9445872513900345131196)) (node (lf 963859940656201752) (lf 118758665158698) (lf 963859940656201752) (lf 963859940656201752)))) (node (node (node (lf 107762072780933) (lf 963870386754863158) (lf 9003002007648207601732) (lf 107762072780933)) (node (lf 1499191) (lf 85767142047772) (lf 1499191) (lf 1499191)) (node (lf 1876069) (lf 134148203995144) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 801722100888141844) (lf 3178789) (lf 3178789))) (node (node (lf 14161436819) (lf 136352529055828) (lf 14161436819) (lf 14161436819)) (node (lf 138551150198940) (lf 7516880940) (lf 138551150198940) (lf 138551150198940)) (node (lf 70926084186217) (lf 107759119622212) (lf 70926084186217) (lf 70926084186217)) (node (lf 3162451) (lf 990873288862040084) (lf 3162451) (lf 3162451))) (node (node (lf 51131384569877) (lf 138546787024912) (lf 51131384569877) (lf 51131384569877)) (node (lf 1941707) (lf 136347495546932) (lf 1941707) (lf 1941707)) (node (lf 16712130805) (lf 6979616776) (lf 16712130805) (lf 16712130805)) (node (lf 10939334723) (lf 134154915053604) (lf 10939334723) (lf 10939334723))) (node (node (lf 10773348927599370608674) (lf 819738699897421848) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 51133398212635) (lf 963875879145603136) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105591) (lf 6936642381429482881036) (lf 2105591) (lf 2105591)) (node (lf 837759151358033948) (lf 972885283597484082) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 5033271307) (lf 1116994973108994106) (lf 9003002010946742485066) (lf 5033271307)) (node (lf 1531963) (lf 95662343831596) (lf 1531963) (lf 1531963)) (node (lf 7047274567) (lf 81370236092436) (lf 7047274567) (lf 7047274567)) (node (lf 3440943) (lf 1062930883167961108) (lf 3440943) (lf 3440943))) (node (node (lf 85772108734596) (lf 1135043456478969976) (lf 85772108734596) (lf 85772108734596)) (node (lf 1581245) (lf 7084387489496965791790) (lf 1581245) (lf 1581245)) (node (lf 16577880243) (lf 990907373118521426) (lf 16577880243) (lf 16577880243)) (node (lf 3318163) (lf 882798990016725028) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 7516782608) (lf 121506572181645) (lf 121506572181645)) (node (lf 63227757748243) (lf 864791191529979958) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980598971) (lf 1098971775351734280) (lf 16980598971) (lf 16980598971)) (node (lf 13086818320) (lf 891816085010481190) (lf 13086818320) (lf 13086818320))) (node (node (lf 837765199679471754) (lf 83570400542744) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 68725718605853) (lf 136347495546952) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969217) (lf 76972793561100) (lf 8657969217) (lf 8657969217)) (node (lf 1116999920441557020) (lf 7748515319844572790844) (lf 1116999920441557020) (lf 1116999920441557020))))) (node (node (node (node (lf 1138821) (lf 819750800632234030) (lf 1062968271932588092) (lf 1138821)) (node (lf 16040452239) (lf 85769423519772) (lf 16040452239) (lf 16040452239)) (node (lf 2105561) (lf 981902372551442510) (lf 2105561) (lf 2105561)) (node (lf 3178765) (lf 7231970430594467725324) (lf 3178765) (lf 3178765))) (node (node (lf 10537246853) (lf 13086867528) (lf 10537246853) (lf 10537246853)) (node (lf 35738222026805) (lf 100063074762796) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906726059) (lf 6980100132) (lf 15906726059) (lf 15906726059)) (node (lf 3440961) (lf 846758100785922068) (lf 3440961) (lf 3440961))) (node (node (lf 1261021641035644936) (lf 1134992876326060048) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1630279) (lf 100061195714612) (lf 1630279) (lf 1630279)) (node (lf 136355885498596) (lf 846753699786227720) (lf 136355885498596) (lf 136355885498596)) (node (lf 3457393) (lf 118759872757796) (lf 3457393) (lf 3457393))) (node (node (lf 1319063) (lf 7084252369413516525592) (lf 1319063) (lf 1319063)) (node (lf 64327672045637) (lf 864793388674187322) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067245805) (lf 118760409694216) (lf 139105067245805) (lf 139105067245805)) (node (lf 89620398637080) (lf 8117414162626811232298) (lf 89620398637080) (lf 89620398637080)))) (node (node (node (lf 1409359877) (lf 13086818356) (lf 9002920942854914785348) (lf 1409359877)) (node (lf 8929061901273685835922) (lf 819740898920677404) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1876163) (lf 1117012562409291866) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 8117513225325939146764) (lf 3490073) (lf 3490073))) (node (node (lf 3422724115) (lf 117658683621454) (lf 3422724115) (lf 3422724115)) (node (lf 33538661785629) (lf 5235081260) (lf 33538661785629) (lf 33538661785629)) (node (lf 13429788193594314358828) (lf 945859282216828988) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3424585) (lf 7748542319452104507412) (lf 3424585) (lf 3424585))) (node (node (lf 10537361555) (lf 95665028186128) (lf 10537361555) (lf 10537361555)) (node (lf 1477237857281687620) (lf 1116998268757737524) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16577880247) (lf 1062930883167813640) (lf 16577880247) (lf 16577880247)) (node (lf 3391869) (lf 1062958370958917668) (lf 3391869) (lf 3391869))) (node (node (lf 1319069) (lf 783709903281045528) (lf 1319069) (lf 1319069)) (node (lf 972895731106496662) (lf 105558351347776) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445872510601273245884) (lf 120960775323656) (lf 9445872510601273245884) (lf 9445872510601273245884)) (node (lf 107212585173016) (lf 1062942977796407338) (lf 107212585173016) (lf 107212585173016)))) (node (node (node (lf 4765048839) (lf 107214598438966) (lf 909835983359918150) (lf 4765048839)) (node (lf 1107989974220161174) (lf 1116978477548503068) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7047258149) (lf 765688908842614796) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 945837291111481364) (lf 3309861) (lf 3309861))) (node (node (lf 46732801155093) (lf 117660831318102) (lf 46732801155093) (lf 46732801155093)) (node (lf 516151) (lf 1117010363385823276) (lf 516151) (lf 516151)) (node (lf 1657395039200723048) (lf 945864779774967878) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3359063) (lf 1098959680724336660) (lf 3359063) (lf 3359063))) (node (node (lf 85837127663781805736280076) (lf 102259413696528) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1941701) (lf 138546787287092) (lf 1941701) (lf 1941701)) (node (lf 16712114393) (lf 103358119854088) (lf 16712114393) (lf 16712114393)) (node (lf 107212852920336) (lf 129749620686884) (lf 107212852920336) (lf 107212852920336))) (node (node (lf 10846928735012479320070) (lf 864774696976515096) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 138003407855819) (lf 1135012667535818816) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056431) (lf 8117234002149041668108) (lf 2056431) (lf 2056431)) (node (lf 85766739091484) (lf 9002902918560800620594) (lf 85766739091484) (lf 85766739091484)))) (node (node (node (lf 11476770955) (lf 105557948629027) (lf 1098997070428012626) (lf 11476770955)) (node (lf 94905178124558541550600218) (lf 1116988373152940076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781959) (lf 846758100181942292) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 8117333085738890510356) (lf 3424565) (lf 3424565))) (node (node (lf 5838675991) (lf 83566373568528) (lf 5838675991) (lf 5838675991)) (node (lf 581699) (lf 9297996778346138517550) (lf 581699) (lf 581699)) (node (lf 9224480056519836713138) (lf 120960775348316) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3228003) (lf 118758664650788) (lf 3228003) (lf 3228003))) (node (node (lf 8117414157133615939732) (lf 117653516173328) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 102158438020456222074355730) (lf 963870381587365942) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846250171) (lf 945853783786012680) (lf 16846250171) (lf 16846250171)) (node (lf 13086916624) (lf 1098981670956531750) (lf 13086916624) (lf 13086916624))) (node (node (lf 8633913991695749628042) (lf 1134990677303263256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1567320846287716380) (lf 7516880968) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105593) (lf 846753699786440716) (lf 2105593) (lf 2105593)) (node (lf 100066497314860) (lf 8707746011679214305340) (lf 100066497314860) (lf 100066497314860))))) (node (node (node (node (lf 1138823) (lf 981880387217866798) (lf 1062952873401057340) (lf 1138823)) (node (lf 1573038) (lf 6862972507520915324956) (lf 1573038) (lf 1573038)) (node (lf 140752254075040) (lf 1117012562409111630) (lf 140752254075040) (lf 140752254075040)) (node (lf 3408145) (lf 8117414146134136815628) (lf 3408145) (lf 3408145))) (node (node (lf 5301739535) (lf 7516782627) (lf 5301739535) (lf 5301739535)) (node (lf 33539064504365) (lf 102260219002924) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846250155) (lf 111057050353702) (lf 16846250155) (lf 16846250155)) (node (lf 3547567) (lf 7453367392674450538516) (lf 3547567) (lf 3547567))) (node (node (lf 119307280507029) (lf 4832198672) (lf 119307280507029) (lf 119307280507029)) (node (lf 98531217785703672605851654) (lf 102259413696564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121147507) (lf 76972793364488) (lf 8121147507) (lf 8121147507)) (node (lf 3277173) (lf 1098981670956531748) (lf 3277173) (lf 3277173))) (node (node (lf 1564827) (lf 783709901133545496) (lf 1564827) (lf 1564827)) (node (lf 1761367) (lf 9298023806540972556346) (lf 1761367) (lf 1761367)) (node (lf 141304224719085) (lf 1098986069003108360) (lf 141304224719085) (lf 141304224719085)) (node (lf 878304192119652376) (lf 7305793452179133595690) (lf 878304192119652376) (lf 878304192119652376)))) (node (node (node (lf 2483134469) (lf 13087146036) (lf 8707809066472044118084) (lf 2483134469)) (node (lf 29140480991253) (lf 9297996768450533867548) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892547) (lf 6375637000) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 1062968268711362572) (lf 3490077) (lf 3490077))) (node (node (lf 10134659219) (lf 13087146062) (lf 10134659219) (lf 10134659219)) (node (lf 95509714816837451367415836) (lf 7516782636) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1957999) (lf 1062952873400721468) (lf 1957999) (lf 1957999)) (node (lf 3260747) (lf 8117513229723985657876) (lf 3260747) (lf 3260747))) (node (node (lf 12550627475) (lf 102258474123280) (lf 12550627475) (lf 12550627475)) (node (lf 12175328519692063694914) (lf 117653516124212) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9150697582724241866934) (lf 97859890610184) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3539325) (lf 1098989367538040868) (lf 3539325) (lf 3539325))) (node (node (lf 303139) (lf 837753097467363352) (lf 303139) (lf 303139)) (node (lf 16711885015) (lf 105560633049152) (lf 16711885015) (lf 16711885015)) (node (lf 1056863) (lf 120953259130888) (lf 1056863) (lf 1056863)) (node (lf 1135014318682636312) (lf 7453331380370105925682) (lf 1135014318682636312) (lf 1135014318682636312)))) (node (node (node (lf 13745036271623) (lf 864793393975787578) (lf 118760544206918) (lf 13745036271623)) (node (lf 1499289) (lf 981870486714171420) (lf 1499289) (lf 1499289)) (node (lf 7852564549) (lf 891789698409218060) (lf 7852564549) (lf 7852564549)) (node (lf 3260711) (lf 1062930883167944724) (lf 3260711) (lf 3260711))) (node (node (lf 83418980840616371454885892) (lf 119859854573658) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564855) (lf 138546787516460) (lf 1564855) (lf 1564855)) (node (lf 7852679219) (lf 1062958370959122502) (lf 7852679219) (lf 7852679219)) (node (lf 3490135) (lf 107756703236132) (lf 3490135) (lf 3490135))) (node (node (lf 103914386186389) (lf 105558753935376) (lf 103914386186389) (lf 103914386186389)) (node (lf 1941645) (lf 136347495825460) (lf 1941645) (lf 1941645)) (node (lf 8389615731) (lf 846770192460890120) (lf 8389615731) (lf 8389615731)) (node (lf 13086654480) (lf 882798990016725030) (lf 13086654480) (lf 13086654480))) (node (node (lf 88859811120685952352403462) (lf 83568118792216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1126020867820241098) (lf 9150566950839874437184) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1958079) (lf 76968364376076) (lf 1958079) (lf 1958079)) (node (lf 107212853329948) (lf 118759202029618) (lf 107212853329948) (lf 107212853329948)))) (node (node (node (lf 13624369291) (lf 107215269249088) (lf 1098993765584797778) (lf 13624369291)) (node (lf 103916399583387) (lf 105557411659820) (lf 103916399583387) (lf 103916399583387)) (node (lf 66527500755017) (lf 945837291984273428) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424567) (lf 7305712375291212873748) (lf 3424567) (lf 3424567))) (node (node (lf 14429659287) (lf 83568118398992) (lf 14429659287) (lf 14429659287)) (node (lf 1630403) (lf 95665028399150) (lf 1630403) (lf 1630403)) (node (lf 68727597867093) (lf 120953259155548) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178857) (lf 1098971775351734308) (lf 3178857) (lf 3178857))) (node (node (lf 270363) (lf 7516880912) (lf 270363) (lf 270363)) (node (lf 133605361344659) (lf 1135007169977581622) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727732019293) (lf 1062947375842476040) (lf 68727732019293) (lf 68727732019293)) (node (lf 119859854393360) (lf 1062957271447273510) (lf 119859854393360) (lf 119859854393360))) (node (node (lf 33538124898317) (lf 1116976278525575192) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832853149) (lf 117655261069384) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 7231889365801174908940) (lf 3195139) (lf 3195139)) (node (lf 10939334700) (lf 8117459208518689669180) (lf 10939334700) (lf 10939334700)))))) (node (node (node (node (node (lf 286725) (lf 117660831105068) (lf 9002920938456868274236) (lf 286725)) (node (lf 59926403915789) (lf 819740897712635932) (lf 59926403915789) (lf 59926403915789)) (node (lf 16980353181) (lf 138546787516488) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 765688909446594572) (lf 3318163) (lf 3318163))) (node (node (lf 15944059559941) (lf 105564055928896) (lf 129756868477032) (lf 15944059559941)) (node (lf 138001260044443) (lf 7516618796) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925227) (lf 6375653412) (lf 1925227) (lf 1925227)) (node (lf 3440955) (lf 8707664924895688933396) (lf 3440955) (lf 3440955))) (node (node (lf 14429905047) (lf 1134990677302771728) (lf 14429905047) (lf 14429905047)) (node (lf 46734143692805) (lf 1116988373153251374) (lf 46734143692805) (lf 46734143692805)) (node (lf 112434676557187077582389300) (lf 134148204068927) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3260781) (lf 97863514603556) (lf 3260781) (lf 3260781))) (node (node (lf 221199) (lf 1117012562409111568) (lf 221199) (lf 221199)) (node (lf 8929206034056095482002) (lf 1135007169977679926) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68726792364093) (lf 945859281344233480) (lf 68726792364093) (lf 68726792364093)) (node (lf 138549404860432) (lf 1098999263142838310) (lf 138549404860432) (lf 138549404860432)))) (node (node (node (lf 1335435) (lf 107214597963828) (lf 972886384317087812) (lf 1335435)) (node (lf 92487031319405306755432466) (lf 864776894657495068) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 942183) (lf 119854284357716) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 972885281047347212) (lf 3178773) (lf 3178773))) (node (node (lf 9346855575561) (lf 136347495497795) (lf 9346855575561) (lf 9346855575561)) (node (lf 68723570860061) (lf 105558351282220) (lf 68723570860061) (lf 68723570860061)) (node (lf 68726792478765) (lf 1098971775352168490) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293509) (lf 8707745989688981749780) (lf 3293509) (lf 3293509))) (node (node (lf 14563942553) (lf 7516553232) (lf 14563942553) (lf 14563942553)) (node (lf 117661100425350) (lf 1135009369000722484) (lf 117661100425350) (lf 117661100425350)) (node (lf 7986896951) (lf 846758097832804360) (lf 7986896951) (lf 7986896951)) (node (lf 3449251) (lf 990899676335603748) (lf 3449251) (lf 3449251))) (node (node (lf 2214830105) (lf 83568521216024) (lf 2214830105) (lf 2214830105)) (node (lf 135804250415315) (lf 1135009369000837178) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664527037) (lf 1062958370958917640) (lf 139104664527037) (lf 139104664527037)) (node (lf 89620398850072) (lf 891806191687614506) (lf 89620398850072) (lf 89620398850072)))) (node (node (node (lf 10000375941) (lf 107214598111286) (lf 1098997069488488516) (lf 10000375941)) (node (lf 64325524299797) (lf 864776897878818844) (lf 64325524299797) (lf 64325524299797)) (node (lf 1990851) (lf 120952655151112) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 1062926485121990668) (lf 3473695) (lf 3473695))) (node (node (lf 14161207443) (lf 119859854393428) (lf 14161207443) (lf 14161207443)) (node (lf 105565801365660) (lf 7516831788) (lf 105565801365660) (lf 105565801365660)) (node (lf 16040943791) (lf 945863680263340100) (lf 16040943791) (lf 16040943791)) (node (lf 3457359) (lf 118757188763668) (lf 3457359) (lf 3457359))) (node (node (lf 1286173) (lf 119852807651344) (lf 1286173) (lf 1286173)) (node (lf 1053962173196812426) (lf 5637783604) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1693423836756623464) (lf 115454224138248) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 3473791) (lf 120960775323684) (lf 3473791) (lf 3473791))) (node (node (lf 1466531) (lf 83570400329752) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 105560633098304) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 666609713080860684) (lf 909407) (lf 909407)) (node (lf 89620667072540) (lf 8707709977384637136946) (lf 89620667072540) (lf 89620667072540)))) (node (node (node (lf 1138699) (lf 963877535123947578) (lf 1098987168515031110) (lf 1138699)) (node (lf 16711688345) (lf 9298275991627431346204) (lf 16711688345) (lf 16711688345)) (node (lf 16443547845) (lf 76972794044428) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 118757188222996) (lf 3326251) (lf 3326251))) (node (node (lf 85772108734610) (lf 136352529055856) (lf 85772108734610) (lf 85772108734610)) (node (lf 11806492703664705601568) (lf 1135002771930906670) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443662547) (lf 1062960569982378058) (lf 16443662547) (lf 16443662547)) (node (lf 3277149) (lf 134148203528228) (lf 3277149) (lf 3277149))) (node (node (lf 121506840682645) (lf 5235081232) (lf 121506840682645) (lf 121506840682645)) (node (lf 12322920488879339945998) (lf 864791189248278582) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980599027) (lf 118758664650760) (lf 16980599027) (lf 16980599027)) (node (lf 105564055535632) (lf 1062947375842476070) (lf 105564055535632) (lf 105564055535632))) (node (node (lf 102816082649227) (lf 1134990677303164952) (lf 102816082649227) (lf 102816082649227)) (node (lf 1810525) (lf 117653516173384) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 945832893064970252) (lf 8658067521) (lf 8658067521)) (node (lf 89620667564060) (lf 1098976173398753330) (lf 89620667564060) (lf 89620667564060))))) (node (node (node (node (lf 286739) (lf 136352529055788) (lf 9002956967253887303740) (lf 286739)) (node (lf 11142328850567594819598) (lf 85767141818396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778319) (lf 7516880974) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 972875385442549772) (lf 3211529) (lf 3211529))) (node (node (lf 9887652990688889487364) (lf 1135012670153392192) (lf 1098999263142936668) (lf 9887652990688889487364)) (node (lf 9224227824150619963546) (lf 100060793061420) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040960235) (lf 115455096930340) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 7748479269057321205780) (lf 3350935) (lf 3350935))) (node (node (lf 18143619751945) (lf 864776894657298448) (lf 18143619751945) (lf 18143619751945)) (node (lf 11953940565910645915652) (lf 9298276001523035996206) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135043461982863588) (lf 76968229961736) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3375473) (lf 891816085010481188) (lf 3375473) (lf 3375473))) (node (node (lf 778255) (lf 702645107706527768) (lf 778255) (lf 778255)) (node (lf 64327135158341) (lf 1116992771199991862) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672121417788) (lf 1062952873400696840) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (node (lf 89620398571544) (lf 6936777505910978658346) (lf 89620398571544) (lf 89620398571544)))) (node (node (node (lf 7158066364012550996100) (lf 4832264227) (lf 9002902928456405270596) (lf 7158066364012550996100)) (node (lf 1089973376620322978) (lf 85769423585308) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1892581) (lf 1135043453861691476) (lf 1892581) (lf 1892581)) (node (lf 3408153) (lf 891789699013197836) (lf 3408153) (lf 3408153))) (node (node (lf 1224996691971784712) (lf 138546787188803) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35738221912093) (lf 105560632983596) (lf 35738221912093) (lf 35738221912093)) (node (lf 13429734148749317144620) (lf 990889780932476978) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3227975) (lf 8117459186528457113620) (lf 3227975) (lf 3227975))) (node (node (lf 6107144219) (lf 837765192095219728) (lf 6107144219) (lf 6107144219)) (node (lf 40136939708425) (lf 963875879145439284) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712130775) (lf 118757188075528) (lf 16712130775) (lf 16712130775)) (node (lf 3187075) (lf 118760543928356) (lf 3187075) (lf 3187075))) (node (node (lf 4362346521) (lf 1134990677302935576) (lf 4362346521) (lf 4362346521)) (node (lf 135804250415255) (lf 102262098264122) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345000124) (lf 990907372917112840) (lf 9445872513900345000124) (lf 9445872513900345000124)) (node (lf 963877532842246168) (lf 1062968270724628522) (lf 963877532842246168) (lf 963877532842246168)))) (node (node (node (lf 1105927) (lf 981884785264377910) (lf 1062957271447568452) (lf 1105927)) (node (lf 11437512784544503578646) (lf 85767544700956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7315726437) (lf 666609717040283660) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 846758097832935444) (lf 3195173) (lf 3195173))) (node (node (lf 1220629) (lf 138551552344148) (lf 1220629) (lf 1220629)) (node (lf 138551351550108) (lf 136347495596076) (lf 138551351550108) (lf 138551351550108)) (node (lf 13577380161132323242088) (lf 1062957271447494724) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195219) (lf 8707854076080038838292) (lf 3195219) (lf 3195219))) (node (node (lf 51131384569869) (lf 100060390408208) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663117) (lf 138546787237940) (lf 1663117) (lf 1663117)) (node (lf 16712130777) (lf 129749620129800) (lf 16712130777) (lf 16712130777)) (node (lf 89620398407696) (lf 120953259130916) (lf 89620398407696) (lf 89620398407696))) (node (node (lf 10773348923200854310916) (lf 819738700702728216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 104576584825608357357961242) (lf 981890277923520576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 7305577262904345001996) (lf 2105583) (lf 2105583)) (node (lf 878304192388087836) (lf 882803390479368242) (lf 878304192388087836) (lf 878304192388087836)))) (node (node (node (lf 5033517067) (lf 1116999922454822970) (lf 1098989367538286666) (lf 5033517067)) (node (lf 33539064487979) (lf 95662746484780) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274535) (lf 81370236108820) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 1098959680723795988) (lf 3457327) (lf 3457327))) (node (node (lf 1237015) (lf 1135043458626453624) (lf 1237015) (lf 1237015)) (node (lf 1581217) (lf 837765193034842158) (lf 1581217) (lf 1581217)) (node (lf 16846315731) (lf 115455701016658) (lf 16846315731) (lf 16846315731)) (node (lf 3514795) (lf 891806189405683748) (lf 3514795) (lf 3514795))) (node (node (lf 121508719730837) (lf 136347495497744) (lf 121508719730837) (lf 121508719730837)) (node (lf 102158438020456222141603906) (lf 9150449851752004452406) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315739) (lf 846774590507466760) (lf 16846315739) (lf 16846315739)) (node (lf 10939383824) (lf 118759872757798) (lf 10939383824) (lf 10939383824))) (node (node (lf 1053944579064422562) (lf 1116976278525296664) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 68725718556701) (lf 138546787237960) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050873) (lf 1062926485121433612) (lf 17249050873) (lf 17249050873)) (node (lf 1135014318951071772) (lf 972885284268572732) (lf 1135014318951071772) (lf 1135014318951071772))))) (node (node (node (node (lf 1204357) (lf 837765199141748782) (lf 1098997068951617596) (lf 1204357)) (node (lf 131403384971407) (lf 1116978477548273692) (lf 131403384971407) (lf 131403384971407)) (node (lf 1777825) (lf 117655261069390) (lf 1777825) (lf 1777825)) (node (lf 3293453) (lf 7305757406889440149516) (lf 3293453) (lf 3293453))) (node (node (lf 85771370446980) (lf 13086916680) (lf 85771370446980) (lf 85771370446980)) (node (lf 35738222026797) (lf 1135007169977434156) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040943819) (lf 129749620613156) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 8707709960891962720276) (lf 3473729) (lf 3473729))) (node (node (lf 1261025489527685128) (lf 95660598984720) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 47834058006599) (lf 100063074762804) (lf 47834058006599) (lf 47834058006599)) (node (lf 138554908754148) (lf 882782497342062600) (lf 138554908754148) (lf 138554908754148)) (node (lf 3482023) (lf 990895278289027108) (lf 3482023) (lf 3482023))) (node (node (lf 1319055) (lf 702645109585575960) (lf 1319055) (lf 1319055)) (node (lf 51132995510293) (lf 7896071256936496496698) (lf 51132995510293) (lf 51132995510293)) (node (lf 139105067245789) (lf 990899676335603720) (lf 139105067245789) (lf 139105067245789)) (node (lf 107212584681496) (lf 846770195413827626) (lf 107212584681496) (lf 107212584681496)))) (node (node (node (lf 2483101701) (lf 13086916660) (lf 972892981386952772) (lf 2483101701)) (node (lf 33538661834789) (lf 819740899725983772) (lf 33538661834789) (lf 33538661834789)) (node (lf 1876131) (lf 1135043453861691504) (lf 1876131) (lf 1876131)) (node (lf 3522841) (lf 9002956940865608237068) (lf 3522841) (lf 3522841))) (node (node (lf 5570207763) (lf 117660831105102) (lf 5570207763) (lf 5570207763)) (node (lf 68723570810925) (lf 5637734444) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980484331) (lf 118759873044540) (lf 16980484331) (lf 16980484331)) (node (lf 3162443) (lf 8117477200926966628372) (lf 3162443) (lf 3162443))) (node (node (lf 10537361547) (lf 1116988373152940048) (lf 10537361547) (lf 10537361547)) (node (lf 1477220814650114056) (lf 1135012667535654964) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16577781975) (lf 1098959680723648520) (lf 16577781975) (lf 16577781975)) (node (lf 3416479) (lf 1098987168514752548) (lf 3416479) (lf 3416479))) (node (node (lf 1319065) (lf 783709903683698712) (lf 1319065) (lf 1319065)) (node (lf 1108004270019068054) (lf 105558754000960) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1056891) (lf 14496366600) (lf 1056891) (lf 1056891)) (node (lf 1116982327987077144) (lf 1098971775352242218) (lf 1116982327987077144) (lf 1116982327987077144)))) (node (node (node (lf 13355835527) (lf 1116999922186387510) (lf 972892981521170502) (lf 13355835527)) (node (lf 1581239) (lf 1134992876326420508) (lf 1581239) (lf 1581239)) (node (lf 7852630117) (lf 801717705861644300) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 118757188206612) (lf 3326245) (lf 3326245))) (node (node (lf 46732801187861) (lf 1117010368419266646) (lf 46732801187861) (lf 46732801187861)) (node (lf 516143) (lf 119854284357676) (lf 516143) (lf 516143)) (node (lf 1657395039200706664) (lf 118760544133190) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3408215) (lf 9003074038853966594068) (lf 3408215) (lf 3408215))) (node (node (lf 85837127663780156267462668) (lf 1116994970222805008) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613965) (lf 117655261069364) (lf 1613965) (lf 1613965)) (node (lf 17249018073) (lf 120952453382152) (lf 17249018073) (lf 17249018073)) (node (lf 10939105296) (lf 134148204068900) (lf 10939105296) (lf 10939105296))) (node (node (lf 10847144912193109418018) (lf 864774698855563288) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 120410684874907) (lf 963875880890449984) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056383) (lf 666609717644263436) (lf 2056383) (lf 2056383)) (node (lf 89620667236380) (lf 972888582132416562) (lf 89620667236380) (lf 89620667236380)))) (node (node (node (lf 11476787339) (lf 105564055601216) (lf 990907373722501202) (lf 11476787339)) (node (lf 103916399648939) (lf 1135002771930857516) (lf 103916399648939) (lf 103916399648939)) (node (lf 135255904018630) (lf 882786897200971796) (lf 135255904018630) (lf 135255904018630)) (node (lf 3506485) (lf 8707628896098669903892) (lf 3506485) (lf 3506485))) (node (node (lf 5838921751) (lf 837753097467133968) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 864786791604420654) (lf 614467) (lf 614467)) (node (lf 2007157) (lf 14496366687) (lf 2007157) (lf 2007157)) (node (lf 3260771) (lf 990885382684229668) (lf 3260771) (lf 3260771))) (node (node (lf 8117414157133615939724) (lf 119852807864336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 133605361377491) (lf 981884780365283382) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846119099) (lf 118759201587208) (lf 16846119099) (lf 16846119099)) (node (lf 117658683621392) (lf 945863679390810150) (lf 117658683621392) (lf 117658683621392))) (node (node (lf 33538124898341) (lf 963853890657894424) (lf 33538124898341) (lf 33538124898341)) (node (lf 1567320846287667228) (lf 136347495596104) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 2105537) (lf 118756651352076) (lf 2105537) (lf 2105537)) (node (lf 102265520603180) (lf 9002893916859104002108) (lf 102265520603180) (lf 102265520603180))))) (node (node (node (node (lf 1204359) (lf 107214061568046) (lf 1098981670956892220) (lf 1204359)) (node (lf 1466419) (lf 783712101901647900) (lf 1466419) (lf 1466419)) (node (lf 843877) (lf 1135026961187029070) (lf 843877) (lf 843877)) (node (lf 3440913) (lf 846753702739410956) (lf 3440913) (lf 3440913))) (node (node (lf 5301985295) (lf 10939662408) (lf 5301985295) (lf 5301985295)) (node (lf 33539064504349) (lf 102262098051116) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772246187) (lf 14496292902) (lf 15772246187) (lf 15772246187)) (node (lf 3178821) (lf 7748515297854340235284) (lf 3178821) (lf 3178821))) (node (node (lf 14563877015) (lf 5234851856) (lf 14563877015) (lf 14563877015)) (node (lf 98531217821732469624815622) (lf 102259816349748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121147495) (lf 1062926485121237000) (lf 8121147495) (lf 8121147495)) (node (lf 3342709) (lf 891820483057057828) (lf 3342709) (lf 3342709))) (node (node (lf 1237135) (lf 83566373732376) (lf 1237135) (lf 1237135)) (node (lf 12617996332616565440534) (lf 102260219117626) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141304224719069) (lf 909835981346619400) (lf 141304224719069) (lf 141304224719069)) (node (lf 864780748853870616) (lf 972885283060613162) (lf 864780748853870616) (lf 864780748853870616)))) (node (node (node (lf 4630618117) (lf 138549404860468) (lf 9002956971651933814852) (lf 4630618117)) (node (lf 64324987412517) (lf 864776895194464284) (lf 64324987412517) (lf 64324987412517)) (node (lf 1892515) (lf 6375653384) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 1098997065730392076) (lf 3522845) (lf 3522845))) (node (node (lf 10403094675) (lf 136350381572174) (lf 10403094675) (lf 10403094675)) (node (lf 106115557187741) (lf 136347495497772) (lf 106115557187741) (lf 106115557187741)) (node (lf 7584211051) (lf 1062952873400983612) (lf 7584211051) (lf 7584211051)) (node (lf 3293515) (lf 945837292588253204) (lf 3293515) (lf 3293515))) (node (node (lf 14698111123) (lf 105557411659792) (lf 14698111123) (lf 14698111123)) (node (lf 12175256455500754599946) (lf 119852807815220) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2039929) (lf 103358119837704) (lf 2039929) (lf 2039929)) (node (lf 3359103) (lf 118761349333028) (lf 3359103) (lf 3359103))) (node (node (lf 319523) (lf 864774695634239512) (lf 319523) (lf 319523)) (node (lf 14564384921) (lf 1116998268757803072) (lf 14564384921) (lf 14564384921)) (node (lf 1007735) (lf 1098999263142838280) (lf 1007735) (lf 1007735)) (node (lf 89620667007004) (lf 7748479285549995622450) (lf 89620667007004) (lf 89620667007004)))) (node (node (node (lf 13745036271621) (lf 102265520717882) (lf 1098997069622706246) (lf 13745036271621)) (node (lf 2039991) (lf 85769423847452) (lf 2039991) (lf 2039991)) (node (lf 7852564517) (lf 909804096918732812) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 1098959680723779604) (lf 3309863) (lf 3309863))) (node (node (lf 86321931657363) (lf 1117012567442522202) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564847) (lf 1135043453861691436) (lf 1564847) (lf 1564847)) (node (lf 7986896947) (lf 945866978798223434) (lf 7986896947) (lf 7986896947)) (node (lf 3391835) (lf 14495825956) (lf 3391835) (lf 3391835))) (node (node (lf 121506572230805) (lf 963875879145439248) (lf 121506572230805) (lf 121506572230805)) (node (lf 15906611341) (lf 138546787516468) (lf 15906611341) (lf 15906611341)) (node (lf 8389615723) (lf 882798990016725000) (lf 8389615723) (lf 8389615723)) (node (lf 100066497314832) (lf 909820588183601190) (lf 100066497314832) (lf 100066497314832))) (node (node (lf 32438747504683) (lf 83568521445400) (lf 32438747504683) (lf 32438747504683)) (node (lf 990912328639266970) (lf 1116998268758130752) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1153058960071049406) (lf 765688905285795852) (lf 1153058960071049406) (lf 1153058960071049406)) (node (lf 107212853379100) (lf 1062968271261499442) (lf 107212853379100) (lf 107212853379100)))) (node (node (node (lf 13624500363) (lf 105564055699520) (lf 9003074072938827055186) (lf 13624500363)) (node (lf 138001394393259) (lf 4832264236) (lf 138001394393259) (lf 138001394393259)) (node (lf 66528037642341) (lf 118757188689940) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506487) (lf 7453286327881157722132) (lf 3506487) (lf 3506487))) (node (node (lf 12282159251) (lf 83568521052176) (lf 12282159251) (lf 12282159251)) (node (lf 1663171) (lf 1116988373153153070) (lf 1663171) (lf 1663171)) (node (lf 68727597867061) (lf 1062970465587028060) (lf 68727597867061) (lf 68727597867061)) (node (lf 3211625) (lf 846774590507466788) (lf 3211625) (lf 3211625))) (node (node (lf 270359) (lf 136347495596048) (lf 270359) (lf 270359)) (node (lf 1089990970954113218) (lf 100061195911222) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926889492573) (lf 1098976173398310920) (lf 70926889492573) (lf 70926889492573)) (node (lf 10939662352) (lf 1098986069003108390) (lf 10939662352) (lf 10939662352))) (node (node (lf 59927477723179) (lf 1134990677303492632) (lf 59927477723179) (lf 59927477723179)) (node (lf 16980353243) (lf 1117010363385823304) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 7305676342096147333132) (lf 3219847) (lf 3219847)) (node (lf 13086818348) (lf 891816087292264508) (lf 13086818348) (lf 13086818348)))))))
set_option maxRecDepth 524288 in
private def p26508 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a74322469b8d3a1a6a344c69d0d111a0634e86808c6f1a7431b46258d3a18920c8c6ef032118f6377863c8d931bbc364468f8dde1b82311c6ef0c4518d6377863480231a3c00846578d1e195a30cc68f0c31184e34786128c0b1bb430246e98dda1ba230bc6ed0c2d1c5638b87148d8f1c5c363466f8e2e19ba33ac7270ce91b6639386d88d6b1c9c35a471d8e6e1cd236fc7370dbd1a1639b86848ce71cdc33946f58e821bd2304c7410c111b563a086d48d871d0436146838e821a0a33cc7410cf11c36386871c8dcf1c34373468d8e1a1a32372c7210dc91aee39086ba8c971cbc32545f98e5e17e2366c72f0d9917263a385c88e871d2c2e4473f8e86172237cc7490b911bde3a285c88deb1cfc2e4442d8dee10b2379c6f508591bc6379842c8c971bc421646498df210b20c8c6490321191e32381908c8b192c0c846418c8a0642304c6410321004630480108c0b181400846018c0200422fec5fd002117e62fc801084e70b4c139427585a609d21e7c40b079d0e8620683a0873f10341cf43a3881a0e8a1b2c40f06c90da62078368867f0bdc19f434385ee0d0a19ec2f706790dce17c8372a2a707148a9514585b6451289ec1c5227944de16d9136a2770c0489d50fb89e643ea865c2f32195435622d90d4a193071c86450e985a643a2870c2f521c1428620090a084330b7c10c41ed838a07b20f8c1c503e107be0e281ee868f0bfc1a34519838e146212ac2dd04a90dfe180837e85230b6c148428b85b60a2a144c2db051107ce0e281f2845b071c1164231838e08c21c3c301070d0e061808380846b071c11a422f838e08ba119c1c7046507d60e281f486570bf4195432985fa0ca2192c2fd06490c9e17e8326870b0c041c2512b838a44aa872c1c721c9456e0b780e68c631c9c31846438c8606428acc0430619455e21d8510a2ab19fc36ec6ef0db919f6393867ca2a7084403b81f0a2a3028c050802e861b0bcc186514fa29e0e4c1c78ea0a29f3aec1cd9036a29b15ac20085ae87070c041c1514b872640e28a4c39b072640ea31fc69d0c7d451e099856506d60f3a8a2c56d051544d689a8f231ca20e347935081a0863b1c1cb90808e4b1c9c392514397a22f5c1b58bdaa2833b44826839120f544fe2e685d30b550e0e2798382a01f3a6480783911fed0e0e06683829c3338646e683911c2944f617f849f08951bee02384b4851b0b6c1464667891601ac21681e30df61a3c333513b81860e1256acad506d62b6289cc30101860e0a89bc56d051944d689a8e550712396289ac39707223d02899c301070544c62368053090a1c0603286ab8e02184637686108cd31aac334428f85b60a3a897c2db0ada0a3a896c13902ed44ae24f807f03e507760df805103b944a62298484a24f1324263844a86130bcc1845125838201ac0f2505da0ba410c1989026a0bb0ccc197905ca2470ccc229830ca24303f41db511f85b613942748290a23b00fc88b511b83260664094511985b61394274828aa22f116418746a78dda1a9a88ac6a90c571a3c31551139b5e36fc1c78d96a22310e421d8578a21f035c0a9510d881a1b0c36387410e2e186c36d80ad02fe0e8a885c5f30b61442626182d701360832883c7350e6e1c42882c4c30956134a173c5e705cd437622b803721b9440e22b858309654406331864ca1ff43c42f785dea1fb01bc0f146718e5e19c2829d0fd08be116c82950fd9e56115c79650fb819a0e1a127c2d5049d183e30786a0a1f300e418550f78e8219a231cc7370c7143d626a90f38d561b0a878c5690ace112a877c187015943b62b584010b6143ae26184d4a1d315940998272a1cf0b6c2bb85dea1cb13cc066823082f7138c225852d0a2905e60bc819302f5438e22a81d0a1c311c402a831ea1bf073c03187318c9e183e398860ea1bb06f4122820503a5436e3828650a1b3160425950d7800e1a7a86ac1bd007a081c0e950d3891212ba868c09702b6058c0d150cf8d461c1639087048c0f1a9c3038655039d1ade35b872f0d3d433635b872f0c990c4e01480150625432e22e804307360c3a864c4f10aee08ca863c393016e0372862c45f0492074a861c53b020e0eda314c6530e1a18a2860c6b70e5e185285fc547217b18d4377872aa17719e43a0872281db15ac1f040e781da005c07344b580ea025a258c4b5084212c285cc489096542ce05f80bd034519662328f54800311bc00084850b6b42cc32c45b38b66172c2da509d838e4272330d0a30345182e30586608d631bb435850b78b92135439f86ab8e821c3a2fdc72f0d6d001e2fd86aa8003001c000846f03b142d635590b38e5e1bf2778c48b09123bc2331c72f0cc51bfe00380030916078a369c0fd0345180e30186d28bff17fc37f46ad8bfe1ab2858c2fb062542be25990ad8d6e1cbc38150ab8bca135232dc7310cb542a606080ea8d7f181c35f46658cb61cc433250a78e5e1962852c0c301d5188638b862082070404082802e81ff040c07f802ea14703ec07c802ea14315ac84fc13b07c10ba616882e88a33030411845138a3210cc2894b95853a2e5284ec0c109d208c284dc195033205da84cc197033605da6d1c32d0666368a0e7c1bd039d425e7068de1047e388a84ac04701d5343684a8d0d006600dc6e34d0da12a348c01e8d0ca12b00d401d80411a1d) (q (ReplayFast.packedGroup 6 0x5b484a5257944e289414d8a32a4ab01d40f646298902252a06dc0db0c521a72929c33108da4946029831ea49f0cb42369128a49b0b7c16c821ca4970e9489c5249818603a2923c10b0a7e09aa922c4e72275490e26184d2a4830b4c2b186f4a47f48fc594829b163948fe15082ad172148f62f691878362461a91dc69b0e850dee21d832906f60eea276c4f109d948e60db80fd083a17341dc52378a42150291ac0fd025148ce0a1857707c148c62fa9228a45f45cc175522d8ac609ca915c53904a948a60da841ca44f03d429083a08d0f19f434346858d0a1cfa912c7150b91488e230830ca4431304269463b8e2a18ea90fc107077548762908542952703cc07a8a92818f032c06381a2a43705dc896813703e548660d79217855a0b9a90ac2db0272068a909c139051d2a260308a88a41f077c90751e381ee478a908c04b01d1483e1108f8ea41b01d490651cfa39e0c2a906c49503e1482e09c9136a41313a428a5207880e48160da912ca21f04bc1f5910ea407066c8a9828ea403159413a50ef8352188c31e90ee8c8f191c05651ff8352034403091cb023144168828150a3e747cc09f822ca3fb01440ed51fb80c2045a8f9d0e523e608ba8fcc49d03e547de06881a702a547d62b0858e8cff18d433f51f389e20f828f8c22121d147a607b91e8a3df030411651ed820e0ee28f5c0fd077147a620682d30a5208848f3c24f0d021d0a58cc1ad163119ae18082ff07bd09d60ef91090cd609d28f2c13902e9478e294824ea3c3007c07151df8bca06a4255917b81164342365d17b0d89191632286caa247448c05741558c7e0552335c6850cd547763188640a3b7049407351d980a211bc86f51d78c7e16328eac047012d474e2ff86f0a3a3186435451cf890a47362ff86a0a377175c2d8518ba02e3a441cd8feea2d718c434a82ea96bb04ec1fe817696b310c42208514969b0ba40aa8b438c7a1a6259ac09d01592c968ce830c9633130404e90d095cb04d409b802e951303cc08b4a31827605da4e4c4e72271191e3108646929728c40da894b15ca10145a18b4d013a2a242dc85e1083a2c640d689c9024a0efc0bc8b59010245ac18b910c96332d7454485ed166a252c5a6809d1686086c58c4a8992962a240d881ad166a098c4e44a8992962d3404e8b5d168628c420281b515ca462c5448b1904362cd48ba8b2523752c664a5821d04c6095c4e48b1900c203cc08b91cba33e02ba8e4c4670a292d862e685d30b612c962f68ae523160d748ba829705622c945b091c78be215b42d851c58a66177a276c4ed0bbd470e262820ca38306cc89651bf890a46f62ff864ea37744b414b8b24a37315ac1fd85b0a36f026c26190d0a36b0acc17351b3a24602b28a3c09b015928c68a38a30a343176410c5147929606a45a191b3166a098c12b89c91632018407991a1228d46ce5ae81a90bda462c8ba82af151146c624a81eea35f119c85851ad8bce0ba42c791a98e3a1a4a8d2c0e101be00ba8cac1df04e945ee36c83a295cb2d748ca829315ca0b1459a894b0bda06c48d44ae592962d845ae919505262b940d891a516692b965ae8b6105262a245728b3522ea1a5c38a917a95cb2d748ca8293057e2b928d5c061015d46a68ba918b8d2e1c5434c86c90c46462a8d3c0cf0221469615f8a8915cb2c948ae821b15c946565ae894b052628c40d49195166a45dc34b87150d321b2431185ed0352462e8c59146a3470cec1b35195a32a28c410d82c115122b94592808b233546162f69184a343045c8cfc6310c3d467632b86a8a337026c0ef80ad221243dc30d5199836e10728cbc09f06d146565188b6115120b3c10d894b15ca2d740d4808b0136130c2f29193895643428c8c57707c9463e18b852901ee0e8a8c6c4c122e1462e5a18b4d0982462604e8369066213528c3c2e922e602b28c2d1772307458c26946438c72190a31fc63f0e79380e70182071f5d43be8778154a30345cc174517f82760f8a8bec4c106cd436e86d84b2a2f72d842f28a890956134c2608b4ca2bb158c39a84c303be1c3c87b868322ba08328bcc1430aee0f8a26bc0d302a5134626b85bb09a145de0d591758bda0ba28b9c6230d3145c604e8366a2df1c5426a516d8ad60f8a8b5cb4d16ba45a604e91678982459618b8368a2c71a6c38d51618c6a1a628afc31709aa43cc1b44339862e0ce28aec18704e9451e057809d169944c686280aea2471b0c30d5117815e431426a51058162188431d50fd8c061a921e7c561079d43e6883858ea1c7005c89950df8c0a192286cc1910df1434605684d3218b189438d474b813a02ba3a4c0cd09e608ca3a3c013003e03aa3a2c04721a1199e0e086668e830cc48984737806e437a39ac5e522091cbe22b90d88e4f102c8a347218072448a173c2d105cd1c5e17991168ddf0bcc87c46ed891a43f2370c04121891a760de90e285d70b44175420d85ae08320f2c1c103c9078e0e081e2868b0bdc1a2431985ea0c6218fc2f5063d076e0df81da83af06fc0eb41d9837e07620eac1bf03a9083e16b820e86830bdc1a041d1837a07420e6c1bd0399074e0de81d2844f070c11342e585a20b92171c2d105c50c2e179830a861f0bcc187431b85ea0c6a18ec2f506390c8617a832086df0be41b7437585f20dd21b8c2f906e10d9e20783668c8b) (ReplayFast.packedGroup 6 0x4640bf8114a33b09241cd919c9e6f3d546a783331e553c0e4fb831713d9394e79b8e5304823c0a1ffc3ff0b554ee60a18290a17f148c85f8a88a76f01449c653b59a7a3542994c2e92562151a6dbc4ff2651368e6db8da31b294ece6d48dc3065a3672166c14302760b329d8c059075a0caa9d7c27904654eb60309112a3d3158c8f453a98baa173c9d453ab9d4a3f5476a53a9880616aa9d3c5e309fe150a9d2c52301e643629d1c55508d14c0e0099302a1c319940ec46b18cbe1ac4870539ba736353a9d0c3bf23d50ce618b833907461b5435953878bd24e1a9cfc0351a814e7613e81f2a7370cc479a5399862e0e8a0a8c113030a05429cbd0b301c540b6198833320594e565418ad109fe2b3a9c9c025012d0e1e0638386a7230354508538f8a46151a9c6c03900c64e2e30786eea71304e414653878a464e16267854727071c9438952a38d4e4db2551d2a3055a0a5455152a395320a8455940dda54603729c0c5030a022b7a9bfc0c50461089e26e80b5044d4ba6974830aa6fb01ec0f846678402199a06dc04101b52a260d68a88a2bb0a948ae535581924d528cec46123394a6601e9298a54b0e34952533d88a64cf2972c1bd25c94dee01f830ea6f3116485c53778362451a996c46126594dd601b91bca58f01149635239877e48e28dac1ab23692d760da8b5ca23b0bcc88e472185e61c82376c1c10dd94dce0e381c526e30b249b7c2cf02720a429b6c45326414dae0b780eaa6d342cc07551ed8a7647b29b3c523049d4d9602c8326a6c706640ca817286f7007c080837aa6c3125c1a3535f88e60ca29aec5dd0bb204141dc935b80ae068a9acd3591d0208dc72b5359848608e47824fd5872a0e6c7664eb388de076273ece7d047e08f47594e7d9cfa09247ea5357a6ae3f9c1248e84a6af08fc11e8ed4a6ab06749a9c4ed046545560d781128f5f03dc2948221074245548f147ad8f5a1ebc2255351835606c40d788f09337266c06a8a60a69f4d3c9a88b2d01a227529a8c0d701a626fa9a7c995144e0354521534d86d60fac75e534b8442092a8c4c4c1013a1a6434b86230d921c548c480aea69312ac2f284d2a68f02742608368a68b06e42fb841ca33b01148ce534380ea07ca9a0c5cf0baa16aa99fc5ef0ab14cf61969158a54b02dc952510189d21442370c1bd0dc24404376533b8d62195299cc16b23a94bbe02092eea66f05ac0735335a14e1832999c04701d12c960228b24a663014424285b503b14cbe03a81f0a4fb118c93e528f808a4a3a996c04506154cae02490b0a3a7474c24151cd822645841745129a39a44a2994c50118594c9e01280e28e6f014439b532584320872991c0c101c54c8619986eea63f11bc241527b892a07ca35fc45524f519161aa85aa86cf19141b3400f87920bdc94a86bd0d7e180c324800f06e54c7624a84baa63700f40e7531987924ae298bc0c104654c5624a931388c6169c25d51d1a4be474438b46f78a821c9437b53118d6e1c5a987c467261b012c85852c985da0b3a8cec30f233a4b2294bc201252d4c2e2208386a61301fc24f8346a60f0304982c4e904654c0e00e8096a60309dc16452ff84ee0b1a97ec25504d54bee06080e8a5f313a428b51c3813e470a88ad11501b1437e05b84db21bd4bde2f684c103624bd68b782ea8d0b159434291f0a5e717b4172516fa2de1a5a58cc6a90c262c6494152f181860e0287dc30121f54bbe12481d096331a842ff86a90c261a7c003846d063a014c2418b1900c54bb62f8840724514bae2bb8143051d12be2448459095d4ba68e68482a5cf01540ec529580da4a52972c2070dc14b8e0fc8d6a9a7b34f411f82411a4534f669282491a794b8622081f2a5bf0f146dc52dd85da0b2296dc2450406074a96cc56b07b946f622a81ce817346f40e7408f80da023a034c2f9017201a42fc52d7824e4b5608f81a2a5a711bc02881d8a5a309dc119434180da0d0218ec46d0662014c18e434189120d02967c48b04024492966c56d0b5947f623791fc8cb711b419884848bfb196c2fe52cb8822424290fc53b243d4b2602281d2a15f01b424490af0681481e1619206a58f00f401b8d16a58b43f418752c38cb6193a960c2e9257f4ac42a14b4d83562d3294fc461008a4a7a95cc0bb25714af62308045039d4aee23080450c0e0c3a95cc4e106e54ade24584b2a56b0a6c53e52b38aaa144a958c69b0e594abe29f8484a55b17ac2a1872d0d360baa955c6a5061d4aa62189280a54f030c92c52a587920dca305c60b0d514a8e2fc8626a543429c0ec44af861e433c257529fa5360742938c2db05ba47ba38fd2710e3d4a760288064a5371954353830ea533081c0e7529789161cba94ac3c906854a4e1989282a523139c899528f83a24674185528d80720c343078062a51719f43205289866644a2943c0f5243a4a1685e8112a507014c03252818882144293fc013003e03a293ec5a70a2d2c9659281d0a4f7195c0e75279806e08fc34e5277a3a6121293ac48d068146fe22a91bf0d391cc639881cea4e71ab42fe40db816a08f406d52718cae0742937c06d0caa185c048431988da0c62936c06f091a0d0a935c06d012149a6273850ea4cf1c14259526585b60b7c92a526385b60b7c8d8526189d208ba92fc06b0121497616e82d9024a496e2aa826aa4b3))) (q (q (ReplayFast.packedGroup 6 0x3bb40fe8de29a2307dc68854999dfa3bb41c78ef2a92f0e541c48db2a92b07f469d54939e8239641c98f529e7b3cf43768efca92311747ab548f88aa424a827c45908a63d526bac45508b6118482744dd89b613746ba548da91a34a4696838f1a6d5236a46839b072236caa46cd9d0726364aa45c3911e89522626d8508a90f3c8c72883931e59521644f88a3224d51e6192935f020a51e41e9935ca90734440fd8d0ea90307e47da52e39a3e4b8c6a74e0383f6380aa3fcf2b1f4a07dc7fa547d83ee4052a3dd04520e7422c1c79072a8f34d7c082801f070913ce10390da819b13cc0665477808234a28bbd477147e2a941518b90a2df17b48b79176a8ef51dc1578299153551de5068297147551d60d79414a8e7387c1038f189c4338847cc81f91e3551a62f5946905d551c60638380a387077c8e1546f89021352082c5d908e60414a1f546d9d7a0e3c751546b88c24edaa0ac5ed05d51c2e230870aa80706bc08853679c5249061978e2ea37f11bc8df5137a28a505489b51e98bda134a2c7c563025a163a31fc5d5027a1774148458f8c7e163a5b5c5e309fe47a42078b6b0a42103c2f1921d0e561c8c36e92411722500c5b151e997262d9c8f48bc496d72e5c5b582a10ac61a220a2c01f02891a26169852304421d0c340868904e74d9c0c28272a8d34ac42a2546792ca0ae449f44d787de135a19cc0610902148407a8338a8cb0a7c1508a4aa8c70ff48bf5461a82e2f3428a521789fe178c0d8921728bf4ac490e52cba596422aa2ec1af034e243a066c0cd0709516e82e83baa8b3148c99453bf80aa4efaa2bc4ff0a02260248ac915055a0acc4864915922a0aac4a65455a5622542a29c5eb0bd225820a8c1a701a20542398c73100c925462a3938f0a422542a28c32d1ca5513e72b803d1ba517762ee93c1818a4f02a26c5eb05d1512e06180e4a7b712042f493daa89314542d54f099cba0904784542ba85639f29eac4e90461266e9ea899a9d0f08fc74353298bd64ca25c4c5210a462e22a23c0b50bf147d68fa8f48a88b411c11f8fcca8870ae45f15441a0263fbc1998d8883eb12640fa543f88e60c925e6c42f17990086010801d002603fc02d52878bd606bc94353d5a7aa035c4f949f58a0227144fa4f2f9e5e35241988f48a87b03d40798b74909b17ac17486950e4a4e3c2a38521109928f614a82ab055a28f29ffc0f527fd2f3621884ca96d32edc5e68b690d962f0a533c2ab055a299aa09c43d28252dbe5df8bd917921b2c5b7543b85560ab45325439a09a423c1969062a86f12046de9435a0c20cbc824407396ca0e8c5b3407180e601c40d140498092025aa19c0c904f208b282ec05706510e8e290831720ba0e8aa18c49903e150be03d81a2a85b0ccc68d542b89ee1512a0cd4190c5950a69c18544a84f12640f7542581ea1484a004a3781a2035451b542389fa4a12a10c523283f103c342510f8556443a19bc1ad00c20cda362c7ff0ffa112a35ac6c90d310cde18b80f5232e1b1431886b50db2044419b8391073d50760108328a83706ac15982e725625022a0cc12f0c11505e21d844109954a160798523250928265048a05053229ea504c2ab052a28229bec28b26fa0a32a0ac14103e150462ea85d90456504412a52bfa43213fc95f53eb87de4faaa09c443099550460cc8290a81f123c25d540d89324cba39fc6df0e7d502e50a82b315b950262f184fd0a85501e2f68684a80b0ae4505540381ee4e629ffc1af27fd500606a850125094ffe06882ab23990ece02380e4820b0edc1d9810506514ff618082fd07652a3e9a38a8ea7f71e3c3c8844a901f2034407844aa7f3091c7a653f784823c12799cf33065e3ca2811c09d0d95046606a8501023116e69ab899f134e035c4c7454989ce14522a2c5490b7215126cfcd9f20aa0ccc81153f582760e129f9c29b0ac64fc627e858ca7a30ee49e883b2a7df01dc0f853ed98122fe42808b44943703540698a1a8d9703dc36549c589fa13fc4e253eb8b1a18fe31f8152a7d3400c80f8ff71eea4b9c2da924ea7cf140c4a553e58e4a1c749eec4ff27b91b2e18b85290d954f8e200917e8b7f16fc2c45285a50a150a9f0c025003e02929ecce7d1ca60cc40be53b581ee0e829c8d3b5272228ba9dac0d101a62d4a9c8c0d514bd4d5e9ab939114094d5e06880d315051a1616a86849cfb4d5c73e93d91ead05f60be93b4a7bf13fc2f1862f0c6a1c7439593dd8b1616fc2a1538789024e1a9edc4cf270615229ecc24104923c1a9ebc2c104651ac635892e6a7ab042c068899a8d971b2c1b453d381ea2d5a9c2c5e927094f4608083849d5b3a84756832d1d8d4f3e07993668f5f0dac3d753cda2c2455273ed3571cb5394e73e8e52a7970fec1f1505d83160da26d1d05d1b454f2615a8a46a78f0ccc1988f1ea78b01141874109a16604229e1d1dd02254f0606481a2a77f11c419050c78492431a85ec117217a150a359c3690d861aca9decd111bfe0cc470352a1a54219329ddce471a3e0cc471850659b82413c19790649a7b17542e782c30b611c2e0228d3c8dff1c0c38586630cae1bfc0e752e788e24b9a9d7ce67047a3d928facec7047a3f72866c0c9275d34f6303932c82ff04bc0aa91f482fb34f469b823d1afd0566866834282af055c0be8158823315243958635022b) (ReplayFast.packedGroup 6 0x225445b81b1090214849948293052e05d409c88628747248c26085e90902135438987190db2188c36483a30ef206c459a47098e1221e2491c76d106a027415494bc8e13220c3b4887d0cc31484a6245bb860e17841e185bb111a1e1445481b10bda0bac8c488c08b77178408f8307060a17841e180810e12198444587830b7648f404e88be8e130c1c18285e10786087409283bf010225bc5df81b10b7645d434c868f0e12026491e470997fe2fdc16f81b5034648540b0813b026a2e94601838106ae1c9c1b58fed072e3a3a330c307036a17841e1821d060a0b7c1df866117a62f6449181a3242a058409d813517362f741c0835712960dac14e8708924702645e484c104ba2dba330c307036a17841e1821d060a0b7c1df85bb097e26143308161034602644bc84c10d9609744a946618bc20efc1e1898512fe06d4092840502ea04ec09a898707021982384cfed201a0ccc6c345bb8552252a25fc2df0126025404081b5247a02640d18135005e52b402d4307836a17841e18125060a0efc0408405097e0c1c6028c3317be26242dd8161027204ec09a8bb3186a0e0414b866186d640346c3833306ae3fb22ddc175052616ec6104307897e0d5c18344bf860a17841df83c301022fd44be8bd1172a16ec60743078bc204941df8307043a10140da834f082a12fc09d93e322f20b240ba44bf85be0e041bf80c709de13ac10a85de860f0c1404a80930bc20f0c10e8125077e10140da830702ea12fc3848ea3207219841c990a10a264502384c4bf0416024c20281b50e123a7c1cc903f0a2615ec2d39135069e40f46ba94ad2062122425690250e06429c9738f768e1310140a3838b071a3aa4289857b0b4e44d41a78ea71aea3a7424484ad07921c2437483f48cc30b7c751903929420e4c8a085130b4e44d482581fb1f4207141088660897f024c20281b51246260c1c7839122823b3428984530af6169c89a834f1d9e52b475b8489095a12fc75749839246024c20281b51d7a41dc1cd84532282144c2bd85a7226a0d3c83c94ad20d2122425684bf20b1248e0498405036a0e541cb83891d863afc28984530af6169c89a834f1d8252b475a8489095a3aac25fc709065a1a9c9964307810210140b08139027612fc599914317320a7418344bf880a12fc5ab8b2316b60a5c1b58306897f17ac28082a905ca1a543928983243a52dc60b43058bc20f0c10e812505be0efc0408405036a44348af8175027204ec09a838106ae12fc1828927155e2b4c5668a9f150e06c42f585210a020a5496043058bd20c1453f8aa51536247455c8ab70a020a540d8921d25620b8a25fcacf12962ac456a8aa1052a0c1e747900b072e3fb2182c481060a2b244918a85155614040d89468860b12042908307090210141828ea520920e3481d43079552248459081b126510c1624085e9080a0c1c7ea8305246e529439485130e2a15ec89a81cf09aa134432884bf24cd457e0b092d4a21b02640cd8175052644344938aaf158e16ec55e510da21a246c48e89291246247c2f684810982457a886d23d15622aac5528aa70a424432a62c09d221925864ad895912c2257c4b184c10a42514c24085410e561b74a60c6c907454a062319281097552de04e85bb180a45962f591868b7702740d89187015a16ec2f5861b18661b0c8b24b9585522d4a590cb9516422a0c14a8a9c96430aa414b8b20972b2aa45ca8b2c930726244c1894928c7140490e541da5620b92886c31722194896a5290508bc310140da9345083a4bb42e585d10bea0d5c1a794630bc20bf404980950ffa428ca5b94c500ae46923fec43f283917862e691eb0ba217840408da30ffa530491294c9a98e29fc55282ad1581531ea638b2905622d12a63c2a9056e2f02912c25d297e4892a60c093012a0264a6294c121451ff63fe876b1062224c43b82a9013a52faa62c0930e8a04a2886d10d22cd530e260949ca303460405854c18eda027444a5225977e2ed45528bb9177a2f045dd8b65081e1304290856105aa48949a454bfa30e25b44b38971123a12ac2609182a97b1db443c923d114552ee04e923ca9731ff43ff802ea96f48d49b28128a96b10bc21c84baa96707fc78c54b1898250ae24085e928564e0c26a54af8982408aa56d43f064a4d94193843900ae485495ac1f3043129ee53d92b5151505fe0d482bb011605faa55c4910975460e2f6918305c951765a98b2d128a4bdc5a3504f88c2413a9e5c1ad28b9465e2b593ca8a6713148cb437b8a660dea34ec0370d394a6622d9298a7c715ac9f1520b8586482a58cc33116310d9e20783669c43377c710523b8aca48ea6fecdfd040e08047764dfd9bfa07ec6f154a191aa23741b588ca9bbf377ca5054819eaa52047234ddf841207fc1028ddea94352846f081fb1bf5528610394a0a953045c8b082e2a94f0c3ca4fc3f129331b943514e01a9363804a4c81fd1bce0e3c6f84e01840607dc700838f1c154a3e230928ea937527ca4d54a5a0fa0e4476a549f83ee080c6fe548ba93e522c72f549f871e0e6c72a4e039c06527aa51c1ab22c7458ca0a54a1840208247755483a942520a701ce031dea08046f454a18402081c69d549f9f5e38f40fc8f4a899711cc265549da2c645d268ecd19065a3472833c333065e419a8b1d16323d149d60379274a937)) (q (ReplayFast.packedGroup 6 0x6401580e4986700549934bc7881e102c5e34c31872a33d260ecba517ff052c35e8bfb8dce0fca249c49308952fae01f8ba50d6e0c2a1a2c40f081601bc2468344972b2e9c5ca8bb097bb14bc2ac4bdba49633c25ecc65725312f5e1029102979742bc28190d49793122c86d4bc78d5e001c35d869f067e000c1854ba5881e102c5d244f989f2192a5d8c40b17612ee6205840d09b60dba5d9c01f22652eb6205840d071e136c5d68716976316041f84bada1fa0dba5d3c40f0816122419e4319881e103418c4ba580da0cfa5d1c04307220c245d0d0fd17312e6e0a583f29733102c20680b706e12e5e19f8b958bf61b8a5c9c05306352e3e2448342971b0f04369453185ba14c42ef4b6f96de092411f8e7a97173e747d183311abd2e265c493c71e652e266a68d41065a350a5c0cac114fe13fc55f4b7584fe47e25b7ce5104823c025b6c4ed045d21069f68b6b167613fc5fb4837906e233c4778501108120de5b588cd09fe20da5b5c4fd27cd13ae27784eb0bbd2da61c58f2296cf0e3c7a044e389ca138c2ef4b6583622d8e2f5945f05d52d6e2b682908b1315841f4858896af06c459fc2b105d12c8e0d4917a964317142a34b1f8c721a4c1714ad58a5a14ac2254aa185d6062c34a89878c6225424c2c1b122d62a224aac1b112a9260e9c184be92af06c404e85ed0982445a4aad22f015d254e07a85210bd60bac34a86310db21c948aa92270726150a4a8c1ad23f520f68b0941489ab171426a47af8a164cfa369c52f07710f961be83e48d0b0c94a1f866188ea177a127c4310882093a14ad23f0529178623290b089a742842b589c90b550c462fa83c308390c161c4839520f9093e2b4944881bf48948a493aa80e7253c10d80df060a10140da8073024a03860bc817302720b22039c0df077e0f0c4a78305080a06d4903812502f205cc9b18293033604ec09b8135070252b403984a106aa12dc25c85a70b3607cc330821901c2176425e84f50622252c2f085e909a61c6c342869b12a2093a342cb2f16520c1c59545e1907620f48934311843212f418893d929090c4602d82930622460c2f0466184ba08b22f0c04d285621e443b802e8623460c12e895280e7253c2028305036a037c1e183bf082a481c092936302e6066c09b94ad00b604d409d817905260b7c33086d3005e0974026822d0622255427b85150b32138c2ef84bd0bc201cc342942b12a64bcc3d78987183a2e348118c3092a7258c5e4809d16dd1ebe34c86910d921a0c3d78b8112a645a45c547afa3e22eb44ab902317611a163428c2b18662ecc61a87af171d1a165c489830a861a143968bdb0d360b924c1d4530bd62db45eb9023178d1a162a187230e5a1a0c34d82e516da47c45cc407380e62ef45f58b79180a30045d18b890bd6507a039c07317fe2efc5d28c0316f61034294940680e717a40398be717422feca108b7480e71034290921d0e561cb436e86c90d360b945c88bbb0d0a01ca2f0c94b13062cf458e8b41167e103429082d30bc217a491d498392d625245ab8b4b20462c5a4b5c481285212fa4aad13f0b564ea423b90f08da7071421b8449043214549a0466185fe0bec1b043a38ad216c2070d1a104a9037e4a782df060a10140da841d0b9a173c4aa80df01c20e8c9fe80fd274244843fe91510da6485409d81372276110495a43a3836a1014182894f25da10744aa85cb074619824b3c42f21610e8e4aa80e101be0e8c164937322a2046c90a4661836a10742fa85cf25da44b45ae8177213642643308137295a086402d81c52349258602b832692bf130c25f495b8a023f847a68237202d198628982fd05f6368c458923f106a226c330889692ab446c0b9495183620ba24a7c26304390a565e08295174d248e0d885ed0e13462417446618a060fa480d45e1965225040d891748b7741bc84783c920f912fe2f4946e87470bfc17d8443086a12ec1b0430584c60c12183c4c10bd2120426a87130e321b64a6043058bc20efc1e18093080a06d410e8125060e16eca5683a3060a25744ac895f12b6120418b89611d620e648304305874606d42f083c3043a049408f85bb060e0c141df8081080a12fc09c921502ea026410882c30a2619845da8bc316562f2c240850109560d7484946618a261304330825d16d21404384848127b63edc0fd8f568e1317a45e08bb926924e0c90e44bf8bc20efc18283070b760e8c12e85e9097e2ed45e28b9316ce2cac2408221271e42ec8f144bf8102103c260809d16d2198425f8b63172e1b2c5c846619652198459744bf8bd214045b5829d097e1204a1484d4897f2f045b285230d0a0d3c9f18bba8747178408f83070b7617a418283bf01020e8c25f825d0e1206c404e884da45e02b2384c24f052e0aa449e424f8bd20b9434a867d0e4a2544240896b129e25044aa852101ee088412744bf8bc2087409281b5080a04e40ba82c3052616ec18382df077e02040d18099247a09742f494bf05ca1204a2a43a3860e16ec2f483050bc20efc1d1897512ce25cc290848112861404154941d0a810e8e1d185bb060e06d42f0821d024a0c141df8405023e097425f8293052e0aa40ba8139163d12fe0d885e922ea1a5439287090902213425f470997ca2f9ca318b38874716ec18381b50bc2049418283bf0102101438483a30ee2) (ReplayFast.packedGroup 6 0x487c3cc4d9f8c3602a219cc2fb05fa0c046cf8dab062e0ce46d0941900c21e049508784a8330bec17e83010f721ed4950c481286e0f2482d4da185fa0c046d283c91b410ce63be88dd0f620ce446f4dab888e10d422182fb087a0bf418087ad11ae1de446a88d100c2120495094369b3f111c21a8443087a0bfc6cf83170f5a235c3bc88d500c212046d54d9f85f60bf417f8d9ea5630bfc18092b090930bf41808849243e22da098c131079d501e198833320494b6e17e830101ea03cc96d53ed8a464b6a9f3c8d1243e21429f2c5e712a94f1e26188bca717219c74788d0a63315842f3858c969b022c5a652c5840e3c52943c04508c24a1a719ce331c4d4a1e96293189037224440d504f82720a227fdcffb065a404a1bac40d08160dd2765c24504863b2a035c03d00d51ffe17d82fd1b460bec41a87ff1e4a413c17e8301243e226412f825704ba22a43b487a50bd606bca128896a09f0bec41a8447005a211c1188fcd047e08f411090471d424e2c43047ff906a111c01682fb05fe0c043ff8f3b1e7e4a1c42382311e0a08844c1886107923d1c9e38f1527ca413c44b53e5805a006c9b553c79e0a08ec9ac938b1e994a1e3ff83011e7e4a1c1c78896a50f0c0479f93c7250d1ffe41a87ff11464f94448889505521db4a5d84c1040e460a9f2c7ff0052110c0f8821d268a0d6c1ac8e02a78f0e4444b538f8bea46629c5c447005a10d400d8517241603aa9c1c89913060dac44b528785fa0c0490f825f04ae097444c88a90ed24a1c3d2537389822302994d38b00c94c9e377860b25cd4ba617d8301229f453c8238ecb072241d296dc85b243e2362966c0fd25994b561fd8888a3ef39e4744464381e60b5432191f690fb0bf4180840d081e1ea445b83bf10f94b3617e8301077e0ed2958c7b11d1e1e724c1c2ff06022184747889a8ec31e043b684810ee2130417e830120560c5c3bc921f0ec21db424085e913064e3a815c2fb05fa0c04830902b0712416a92bc8eb10e6230c47188ef0f7a216c26085e905a604cc207809d0aca34460d693a49123086c3b4488d9a2a3444687488985fe0c0496c48838fbe495c3ec487d81fa0ed243cc0d70a064faa3fdd00d20320e247f947d3888e00b421a82fb00360c04075851501bd1e861fe92368ed31da4958887d1112130404e887900c21e8403987d3110622448ef87fa910706dc17e840324720c44441830711194b060db8310a5631da4444887d0982027495880af0c36188c43c86c30e32459c25f8883111a4ad629783bd27f94ac60d481ad0fa601cc3d052a1879236c2945c199032a05d2757c2fd06024a2c196905907223aba945d07707223b326d7c2fb05fa48bca1c82fd06020e3c82c832f1b5d499e8389041071e421292bc78d05f61d540308d2d2476365c1c88d30a4770e341c48d289a5b0bec1808d2d1b5e0e5c6c95237827619aa917c2fb05fa41246cb921d866240a2903c4c1116547ee25090d0a3f3027445951d785fa0c0407980f52341469610d81f0a343212c90f88c4a32309147825181a60a1d2406480ec89df13bc1bf517b9d2e3c6c12490209c9b39341228e889c9b45ec72f823b1c9945ee11c82471e150f562ef83d522053e7603e834696df2dbc7ce448f891e12442ef460788c2181a740cecb1cae08fc740515fa722266406b89c6a09f3c9479f83911cad0406080915e9e57139c1c24d759aea413c795844f1e5145ae285850d0895181e0228607061945a62f992cc9c6738cc1c78e3ea2c305ac1d9515f8a5e0eda8a1ce5b04723c1a894c45308de4ba24ead03d13a92c962308b24878303f429783c1076d448e0798b10a22f0ccc894936c9f3b3e74796510d854208848f8868723c50db602982f9000e17e41b69252a217082c97346ab8d56121203fc07f093e07c2881c4eb070943f623385169cf308fc12282491cf13a26744823d04863f22744ce99046e3a22856d0ad171d43b60d882af01164602055d173015543ae079928b279d436e86d81ce947b495c51e946514712c9e5938b37052e2a2a870c39526f52f265e481ce846b13b411a4547820e14ec12a418188be4b6a058c38908c24dea055c0ab030202c226ac5e90d2a1a5c392871509aa151a85dc56d0be2481c161835d0b6141f60d8809d22464d1a837c56d2215417e217843b0a2d40f682f8257207a273a139c2a104e540f64f8903d13bd41a609d93e3080243b41a88176a0bf09944f9503d8bd21204291854704361ca44db871521d540c60f6902780ee50ba811c50314013ede0d7916a9c1314ec1e246cb89821b2a084c109034537be6f781f71c113e765b78fd1047a3aa27bbc45908a611748494e2b88a652421b9c373204d37f60e282188e3f37f47d28f2b03f238aa2fec5fd03b1108622f871f29110b9e2f382e70d2a4f943494373a0be0e3c82b41e389b60dca035c06b1eee108420f90e103c53dde0e786790c9a109433181e28cf34a840e742738442148c2b182730e464e9a139c6790d0609ca7a0c13b036a0ff40ba46478136191a36fc6df0dad3ccea0c81129a430b7c26485de9a27344c690823f1a1d05560aa858c9d6f16348d4944c8e7b050c2bb828c8d371cf434d82e89d6b0fbc8eb84d69d3b119c85880190895124e17f846309253a3e0a191908ae715bc2b9844a9abf103c2058c0c986b)))) (q (q (ReplayFast.packedGroup 6 0xc5c46287dd10ce100c4038779217623543f1809709020fac0458e4086cf0bf41809057078a0c0417e9057082241641b192d5067201cc82d8481119623741f587e886c70a6c19c82fd05fe0c043b0879906c621cc74788e306ce23641b588eb1162120418b905a86cf0d8c18082ff053621cc74788e306ce1fbc0978799081e1d8417e921f259a216c3de82d501e6069c06993c3013a1e221b3c36306720bf418087b900e6487c3de88eb10b61e242f488d111610d8e3b0829b06ce0fbc3a8836306ce1d841f7857d0f320a6c19c82fd06021f9446e87b90982487c428938713050d8e19c8799081e178c2b08447086a143c3b084fd07d21f242be85890e660dcc2a283630dea148c39586f7210a1f042dd46f78672111c21a850f0ec213f41f4857d06b24b2a2bec3670ec20fa42be83ef067213f42f18799081e111c21a850f0536260c3a887ed11ba13042408d070ded1d4617f83011d1e1e843e743678ec20ce427e87510e56158422384350a1e0a6c17d82fd13060d9ca1c472b8f8a111c21a850f0ec20ce427e87c90a8a1e641b983630bc6103c14d82fd05fe0c042c687330dea146c29085230e563a3c3f688df243e4ff42ddc33905fe0c042088dab0b751f7617f830127151f163b0833909fa1f123e4ccfb082234023e2c761088e10d4287802d05f6006c180807301d61f14974437385f60bf418083730822418a3a8c761067213f43ff87510ed2098c2088761088e10d4287802d05f6006c18080e922811d463e082e10ea24b3413547518ec20ce427e84110ec2111c21a850f05360bec17e830120f650e43a847c185fa0c0490f8761067213f422384350a1e00b417d801b0f821da412c80e90f8b10448a047c1855a0acc3dc87c88abf157c2ae86f0879f06141e74799912a1d8422384350a1e0a6c19c82ff060222f44618863090213f47479089117210442dd47619166233c18082ff0536219474788c70ac20ce42f1876106020bfc14d88651d1e231c20588570672232c3ee88968ec30b4416b881a8ea322641b589828a8b0bfc2a2906c8a87148c2a1473fa41216ba395c2fd0602219c90f88448e473fc41c7900a8df3174c2d74545882241aa174c1ad25090a6e37c82fd06021ee4039921f05361eac169c84b112d0a6e39f86f9080a0bf418087b9243e01cc223844304da1e842bc83390f32178c2b182d309fa0a6c448876905b217dc3b088192826177c28d85450e561c8c31a86f5031a102c43e895111350a6e2b1829b05d206c40d7875085d313f42f182e91d6e1a541f487250fda502237cc7990f821da414d83390df21f7c27e8447086a1cfc287826d05960bec17e90031fee364419787d88f831be417088910f8a1e643e0915d0fd1206640f93c710311e6637c873f05fa0c043f78799243e1ee603988de8f331cfc37c87ef0f4209b403992570f111be619c873f0f321ee437c85e911d51ee617f83010ab6159447183f907b91be639f879911861cfc3cc88eb0e7e1e643c4840f06721cfc3cc93ed05a6130437c86c9025a06a404e90d925b61ef496688d922ce22c23ccc2d306720bf417f83010ac6178c3cc83e707da0fbc46388570eea232c33583dd0332174c45991f9240e0eec20786f9118a1b248b388968f330a9c19c85e30ac61cfc3cc8857106e163439c87250a851ea620883608f33111c21a873f0a1e0ce427e87990f52104497447a9828e1ee23ccc147005a0bec00d830101d6450239fd2d505a60ce4454840b0aca1ea439f8857112e2124465473f91521ea419c82d30aca2334201813307d61e64423856508160b4c45188990bd21304290873f0e4d211e45488cd08060fac22384350a2a36ba3ccc3eb028e102c19c802d05f6006c17e8301243e4b343cc80e501a6211c7578ea2919b1ea419c8403119a237c03987df0fd21f643f18481062e40aa46fc3c50ffd233616988a90aca1ea4201813308160ce417e8301243e4b343cc8847119a212e19c87751196212c46bc5e911a3120485f484791461db442385e90982027468848cd85a61d8404e81ad00c2230442a80f323ba2a22460c2fb05fa0c0424094371b320e246d8479988160ce43da87990f4a21262f487dd8982120485b47a991821dc619c87dd0ee201cc97683c50f52225445e839d0bd2120485f8848918322a419c82fb05fa22cc1f58403117a50dc44a48b786d622da42bc33905fa0c0442b48a9867223742f488c705fa0c04201877d113622e4240902b062e234490f92cd10a242fc3d8486f86d64ed242bc5210a46468240fc4c1098a207a3f6c2fd0602148429193e68f7300b400d80ea8f0b10447134339919a111c21a88a90672143c477878511be1e843f683ef07f236ba3c2c33911de111c21a850f1152233417d830107d2230446b87b906ce4eb43c2436788221ffa19cc8a925aa237c46088d708064b5445488e726e60bf4180836710ae487c19c43678f7222a417d82fd0f0a01841b386099b2e36941968dbc86cf1e140d6809d01e60b5496a88df081623341f587ed217621bc09983670c120f2431691a71a59235e46682fd06024b3446b831706d6415c208905907d601cc3f645458a8615142918daa8eab069c0d68754a7db0bf4180852127d94a8615f904e9b57211c24088549b430bb474c4799888e10d4221843d05fa0c0429085230f5a) (q (ReplayFast.packedGroup 6 0x1dbc45d887b0fb622fc2f6808b09024d9c87642fb85f61dfc3b387530f061304240916e85f7071433d88870fa2222c26082fb011612043aa8e0703f637b233dc09d12461f9c472808b22c90f862248437088a10fc3ab880110161fe4362880d036217a438441a5853200640138097089210dc222843f034a10441de83c3186a0f84395867b0eae200440586c5100a1b4c3c7472b8fb61d4c3f3878b0fae1f84369c31700c241f233dc449005644cc21b801921621ff4369872b0cf6224c3b58673113d1cae3bb88b50ce6234a369c74f0f6619cc3d3467b838a19ec3b788bb01160184a41872a8cf70c5c33d877f0ee6130489a80d3230a081c6e7467b8116018468c43e18032009c04b87fd0ece21ec3fc87d10f3e21dc440808b00c20c5c68c429985261d6414c87f90fa20a8c42e42998ee21efc14c87f6834b17d400c8027012e10dc85887fd089200ac22286d322661da420e938f034a064c0cb8dfd097a17541f0834706c212843b691630cf51dc614b82af0f9919ee61a8449005644cc3f388c90f66234c33d88da8edb30d4224802b22661f4443f879f110219ec44247698032009c04b81c508060d647018449086e111421f87571002202c3fc87bf10221b142f681b1231246d2369c52f0da64f440ca83f908391d960d894148ec3151c1e2475d880a42623acc1c7038a0a24145819b0baa37f23aac09d29861f4444585e916451d460d894c28e5706c491e8099293a12f46fe47278aca04cc36fc1ad0bd24e92343c6df0e4d19ee069934c8c5f18bc10e4673811652ea335c56b0b5d18be3f888130d0e095c40a82630f260994410872b0cd618bc40b822104e64f3c411867b058a19cc3e180d126951a1e12b881504ca2084395862f102e071c0e28813044209cc77f8f8f10461a1c0fc85f3103a38341778027003241a404b473f8bca12ac2c5466b8cd61cae317881710260a743f8466b902619ac41184ff04ca2082335c8130cd61f0c27b85f3058a453440e86878c5e205c132826304ae20843c98815044247c434393ce8cd7204c1318793028e00ac00c80d101c619ac1768e4e8cd7071c1768e788c5f071c0e292a10f86112421b881305da451414488230326066c15c862f0cd6145c36ac1c71d123c72335c2d90032098c9cb462f8f86204c15c81c70056006427f882104ce1e4c07180d11cf2393a17ec14305f916de26382188b2717ac4aa45918b2616dc2c845bb862e1b0c36a83690b8a4e622bec1af01560baa2a5c28d05121274997450f8982039226ec9c70956272a26bc54b0aa2177a223d0d70615110e2378455090910f62ec85cf0ab110d6296847686c7010c05b911506190c065f98b9f17f22fc48868b7285ff13746bf84e11b650bf60e381c50aee0a4217dc1ab03521d9a166d35105c503962f692f481bf037c6c083311fe5037e197832d1b1900b68c49414805306bc41e91548037006c2be80e504d2099412f87690eba1e5c41385ed130a20d2011c45d0619006e00d80e507861ffa00dc0e5256a00b400d87ff01d2104417e802301be135c3ba91d700c225448fc81ad2395008e21a801b0046111c016802908860bfc1808e8f07ba19ac91b8889046607cca5582cd012e0bea17ec7ff01ca104495a83630f42143a17dc5171c9a3882011c01b0ffe039401683c301d21044011802905f652e4401879101aa0bf421e80610eb1143e00d802d01d2039417d830111321e9444b889b01aa0dac74f8ebd0aaa0e5476144d785f6035417e843d00c21de41b5877c887b48ec69842fd85f60bf41808d2d1d560cbc74f40df81ca111c21a844305f610f417e83010f561eb43d8836b1a5a1554a0380de86c703941e1850f003600b407492b5060222643d2889701ea1d54068934d0226226c4c1862f25aa0d8c14f863909ae22c22bec57d10aa16ec4518781035a018454486330c421d2c45e46f796de514473e45bb8ffe03941e187b48b13356c69c823f1aa515f612f80e48a5314a44374311836e100c1884545a9064b8a1b9c5d50b5d0d9e1998fa686c704cc096889b0f421f6219cc40b06710b4e2808b64853700e499440e586c60a6c016843500360d9c96682d30f561e749588373080603943c683eb0f4a3abc91742d386c6100c169433981a63cca169c367259a0d8c14d8339005a008c21a802905f6006c17f82d30eda218444a81ad06e6228c04b94b90982027428785e906c2022c8fd42d386ce4b3400d82d305fa0c0490f836325aa0ce40168435109615141b980e50a1e034c2be88dd0f020fac0308d308afb0bec17e8481286e0e24752454585360ce443585450ec90b4e1b392cd06c60a6c19c840305a642ec432886110d61d943ce854580c22302169c367259a006c1b1840305fa0c0490f829b067200b417d80e50a1e0b4c3d592b10f6a1e941f594368a1f00b400d80e511050b4e14d82d305f60bf41808d2d01a63aac74f8ebd065e0fac4c143738ada17c416184070e7e482a1b3c36706e60d8c96a83390602225420188b30ee222e445e83eb090241da1b9c36706c64b5445988b711710d9e1b192d506720d9c20188df29420dcc039850f060e2312287c33909021f4a1b9c29b27050d9e1b38363053600b4011802900360c0420188df112e260c3b68073012e1f64a5c83eb011638d21b3c36305360ce4014801b06ce) (ReplayFast.packedGroup 6 0x1e6601b929c8f2f03049b54795804a07ca3c9c01323c11e4610091d08f1f07ec95b41e3a6160d1a006cb8f001a078a3c6c45300860c3a3c5c09d0982464a3c4c34f02e51e1e1c284e70ace16ba3aac1ad0ea91e0e20292308f033c241248e868eff39240fc8fb88efb12dc25c872a896b05a425a477b818245823bcc1430aee4bac146807f0eef4394747420d841a17048ca43ff8ad60ffa3bac2011eb11dce9ba80370c9a195432790a70c221dc62ff91fd049a1d7a3b7c54704d51db6132821c8ed7025c0d2876984161d9e176821c8ec714849d3475f890a491c032405980b24d6a0bfc3ed02fd1d6e2f284ff0b1646a497947598116461a3abcf1d04823bfa08bc18b022d18be2b1862e8eab027407a80610b76367a3a9c0d501ea4f34171474f835a018489884be8cc3012c924447388e61982343c6870a51006e00d916a8e9b006c74e4573803615ca3a1c01b15c91cae00d8ad48043006c01047278036449a384c01b21fd05ee00d817a8b8b006c87840ff803603fa267c01b2145040e00d8102805f006c017444b8036112a015c481099e17142a040198056006407446ff83f6081c6f946df9bba080476c46d59ec207e46fc46d3835e52a2362c19d0bbd1a261c4928681470a4c726405b8146016a340c5eb27fd10de0fd8436830300f40c0467b880a42ea339c45d21c1190e2308e2a87cb04fc1f2452b8a561eba2c9c07516e9163e00d820b034a45422bec2d5274915962399478895b178c9ee4449854e163a222c5e7257d10fe2f393f2886f116c37f42fd8356443a138cdb903f6359a071c4590959025e21b80e3012e09c40d281c7038a190c2f981b320d210fc12b82fd10a6483c41d443f887e025c1388643036617cc834843701c606940e381c504ae0bf40ef8f8f0266213c1108838826704cc900443f8c8606943bf84c304ca10fc2f48782887f10dc04b8271036617cc834877b0aca102c071826504ae1e0c3af86890eb510de0d2820b043a071c0e28271228a10da071c1c7038a09c48a2864301c610de3b1886904ca098c12b886d0f36210c46b885e81c709c404b86430be606cc83480e3053a0bf60d282d7089210dc222843f04ca098c12b87571016202440793fb0fea026c261840b0e4d038e04b82710c8617cc0d99069034a0b5c3ad883b1072026c261840b02661594132826304ae252c3ca86df1049025e04b81c70f8e071413891450f9a164c071857d05fa06922bec1c7038a3e3c2be8eea85fb077c3df40e3805600640754097834a082c10e82e101c6071c0e28271228a069401380190eae1d8c04b82fc81c7069416b8449038e10dc0138445087e006404d81a90b26190c17080e3025a025c339825704ca098c3fa87f3101e4fec1108ca921d519ce17e81a481c7190c2c981c7038a09c48a2802b004e006404b87f7011638346f0826301c620a411e8dcc8cdf17c48dc42fd83be0bf2336c2371cc1164e0e381c504e245142c94643851206922bec23d1ce10bf60e381c505463e3c6fd808b0ece095c3af82210eb509c60d282710513082c10e4275807e497a138c1a5038e10dc22281c504ae19b4138885304ea4a8442184bb0fea12ac15281df1f3109d6336827104ae1f2c21b8027088a071400c84bb012e1fd415d8e2084e319b40d282d704c6099432184c30bca19ec3ad894b0f2a026c29181ad0afa0a24414856304ea06242e487430cde1a048848271279d09d60d284c3013606b4144882904ea1fca144c1a505ae071c0e282fd05160a2433988388afb19b42be87c705761fca2bec1c7038a15f233dc26304ca10dc2248511038e00ac0e280190cf63934071857da54215f233dc66d04c6099421b84490a22190c0e38445038a19ec95086c504e613fc25d87f709564082362c1a5038e071443682211f1e077c406467b838e00ac00c80e30daa13fc73c87eb0f6e0344727464390761dfc0d2809b038e07143d988e5035a09cc43482fd25420a2446d87e70256102c1f682b90c8519b612b878710b2098c47487bb035a099447681a5013619ec438866d102119ee2f481a509860b5c0e381c505fa0a2c14488e10ce7156c095840b274919b63dd826511da06940ef91090cda19f49e78221107d18be09688788bfb06cc51845938b2617f43fb82b50f9917f614e829f0f7d164e3f9882905461f1a2bec57d0fe620a4152883e8afb15f415082b70fed15f6408829d10e10f8607e8b8c85f70cec1b24299a5922d6c16342258bce2d5a0ddc09d12a90696317821b0c5e0694202807300320a640e3802b0376089445d88870f660274030859311ca48c42aa80e902fa20ea112c1c5044a200443d87a7036217b4a0a80610afa1a5c4aa80810e2a0264a418dfd097a47a2112c09d098200b43fc879f035a01843a5861b0c461b0c38c9167269212fc440888f11160ef4976402d836217b401641bb8c5e06940398405053211240e38437088a06ec21f81c511261d3444f88770d8a1e8c04e84c1036217b497b9163282a2554255869900be017445686230d92482c056934710be0214103820108da3ba476c8831044a17f214cc76f0efe1dac3a7821b0ece06bc26080e5282a120434a87830db248c412f83bd0ebe463c3bb41a58c5e086c31787fd086e009c00c90b1012e0a640d283e105f6224c3b587d7113e19cc43b42fb85f6))) (q (q (ReplayFast.packedGroup 6 0x1d5e3ab8245046e3f423abcf2d04763c02051c0a30ead1fc63f88ad115520acc50848eb91963c62370d05120663e8c3708ea48eb306643ac48e982d205840d148278b0e3d4a412d0b301d11ed641287b50732209a473c5f50be2144a25dc463091e165425d48e58b2e15ac46cc6f306c122c61ec88b091034f5427480c581920314440822e919b4eac46c88cc91c7277c59d80d1149d2386a0b84e2902b125c40a48df8de64d84298449b892e126c40340b98886115405c472b8a561c9c39548dd85760abc59b48db893a126440948d9a7563f541cb908e91ab17048d6483985ba20e2469c38920e91cae2f7872a91a310cc25d48cfa16a493a466d05107324122224c1a701a60fbc22448cb9196090c11b8e8491973f1411e8e948eb306540b8462f855e1d62262c2a10c5d0cde262833686c70e441b148a38bc6508a035c1f900d522660d78952852f0a5c504485990b2226214bc2a9052d1e3e22d878e8a8717ac2a14791807e1e423d9c4f1114515be2f987b281f70114911405b81f6016a1f2c56f07c90ce60d383389193069c75a4879857221e2215c2d521d50db6215836c918f06bc8e648c5855e2d32269c40109a5230e11f8f849183410482383991d4122fe4e980d1147d22f6a218a48904f0e34413903e916b28a445a8a5486f708b41bd822e91772d0c0ab48b9a6b23a4478a823d1f8122de08183b6916b28ec52b8273146920968a0882522961ed2459ca2916520acc5a2430186022cea458c0c72205208e41185de913f2a2c44f8a7c915b2a8c53d48999132501455948a9835e0b9e15682e68bbb177411648479712205c12187ee8e571cac42385950bbd228e13d822e913f0acc502489b8baa16c2316c5bb0c59226615682ab1431225e1cd83931fd90b962f582e48aef48cc1c18576912b2ac450b8acf05fa2b62449c473107d1d4e0d78752912307e46ae41fd9bd607f477b488f840607dc702488b90b2289c1588a3285470a8c51348898706453a14bc297055e2892443cf951c3a07e478b488585ba03fc01781a30192095229bc53708ed0df61be80ec910707e47cf488185b6068a43bc877040a21dc0fd8f9690df21bc6a7486990d23b92435c86b03f608147ad486f90de35aa36ac6d51dc921fe022912890fb07ec1038e0690f721ec69d81ff1a7d21ee0fd82051ab921dea598ef890e738846f781fd04063bea3e9cde90fa6386a438c42f22ad21be0fb8d8e90db51f47d7486b9db207fc76d48699ec207dc7b941ef893a07ba433c05300a23db2432c49d0bbd1f4680a87d11e95218e1038f4890c337b41008ef88fd701643f581a290bf0c949b2922a90bb35241038d1a90b728f415782bb05462e7242cc2a9056a0adc525485784520b222f0c04b0bc1215603d939c90a70e646cb485184ee08bc2209342909f07a413b884b899e0952424c07b03e515d650d899101ae26c22b8c2910ae215d2384d3410e11211e39585588aef15dc9dc484589d644ca421d39122be27c241fc059065514f62718515085e14f241dc523283520e626785de905320a468e8333248120de6dc8835a08a0ccc843483186b24d12414ce251c520cc468b4827872e1ed2412c7b507364502248c4910ae2112a411d1c50a6e112a3e7ce810f9e4fdc7a6482186660cc4812902f071640a2032d33500c90ebe1e28417075e068a2bac5750895207e7698ea7066634d240ec0c722650b2e13e81610595206e1cd8399208120662398328902f205c7528d33065e3ac240bc81706660cb469548179a520cc474d44cf8a7214d422542df8416069416f81e704fa133c0d148158936177a409c54d0aa6177a408cd491e920ccc792480f96de05f41998e7c822b035408a480d89da1462405c27d00f649ea404c59b0b46177a403c54f0aae177a402c3331acd200e832902d1b360cb46d343679716200c1b38d6090070cb41978d689003022c51f47ef81be1fbc7f547ff9c7650b471347f98b5e174c23b85c48a9701d42a581ec8fef0e5480f47f58b023c723f9c19b032e05d23f8c7f105620abc53147f197aa0aec52147ef9ffe0ccc6c147ed8736092459247eb875a0c9a3f4cf19066634fa3f3c2491c451f96060802e82ab04bc2b081548fc71f8c3f288f501ae23c23f2c0d301aa24323f1c8ff128a034448947e1827205ca3efc5c50b551f762ea84f50e4d1f6e22f92ee82b312240ac47d98492405a3ebc4ed04610f6e1ed86f28f9b1f343eb8e3103f23ea23ebc1fb040e37fa379c49b068d0f661ec86c48ae715cc1f1400d88ae122417b83c909b61bcc21686bb0c0600323e9c2050fa3080c71e47cf9d02092411e8fe08f9b379479a82011ddd050677b8deb04023d4209ec141027a00ba145d36f05151d5e8fb87571c9d1f2e13b874887a717c41fd841c87630ec41e883d30f93177c02c935e8f8f17c4201841c8f8b0fbc3d7459189fa0fbc2c847c388c24f123e0c58f04311ef61998b248f77155421785148f7311748ac47b7804a03a23dac7b50f6e3b0c1ca8e9e8f6f0e241c58ea88f6b51b476847b38ada0b042d747b1836604e415f81708f5f178c9f842fd83560aac58f82fc870f13ac1c347ad82b64e5a3d5c05906511e9e2fa83bd17b91e9627492d08f4711c432547a1887614523cfcb2f062e2caa3cec16f23b5183e01b92230c1e1e623cdc2070e15) (ReplayFast.packedGroup 6 0x28e60ce819b147112ee2e985cb097528e69e093d487af28e415141e3971220a410187ee80fb01f41eb81e29b8721842a283310f9936a66be8f5508ae3d5a6bec45508a2113c7ac4d739afa353c11f8dc49a87350c6b9823f1b51353611f8fdc9a673f6c842823f1e8d135624084d490fb08246f64861a902218443e948095a3370c69982491a9929be0fd8e0a85bf084416f4a4383f63e4246ec1ad0c8d222e3a580af1d6a29ba3abc75714851f5e46e888a85b70b6c3eb4a9d95222b3c5688a8304e62a7275ac09b013e247a757d49b1e1936fe15a8d1a9a4314e46904995a6a226526bccd4b1b7e08fc6bc4d499b7635dc11f8d489ad738fc707823f1bd10c161828d6a973b2e7468d814b1d5d3ac65ce8e929d5f08f47064b9d9e2e08f47e1477388aa1dca551c4d906fd1eb60ce87ac8f1717943c5437d973a2a8a09fc13f06f93aae15f91c0967f179c59f41eb814207aa753c2c122d1085e24c821687b701f41ed47e5838e1f92427c1c5109d05561f68154801b0e2c00647ad83261eb23adc2ad0eb53a7e4438e229d3b23446b04e9b8f6e49ea703cf9103f23852447ce07086644e2443cf9b03f23c720fec88f03fa221a71ac373281d37566ea8e45072638d2744d4951a7d3a1e15a82b915a117ce0458e2285b30b641b9856f0be64d4a742c74302ed28e615a8297053a28e2740cab10bbd2e76154829d056e2e7273cc35d02f1396e9e48aae9c9b125489b91b0845f08d42ef40c9846208bc064912e94fb12548d242a3852e2c6c1518a7c8cd717c41fd866a842f085c9f74e47842a087271ec1ad2335223e44788869a5717346954d699ad2444a71cd3c104591f663ec8ecb27f2395a45ec8bd129538c64ff89990566275a715c5c1230538967498f170492406a3ecce910fb23c52710d0cd02e538767629085072641c2703d2f10276373a702cffb1fdd1d863b0826a9ab7356c3218f2d08a23ca2458c3a9074e22c213dc25304f6177a6ffce8b04923fda6fec52301e642f216dc2db045937ee37383f687cb0f943f74def80b23662442c249102d1dde1968d728cd337bc0bc402180422212248c52127090a469218669221109e63bb822e8457124413c822b052136b66dd838f1b5937ce073918a9bdf03a405f81769bcf00e40218d229bcb030c6804ddf91c214526e7d13925e210ec2b94dbd874a0e0a5e7c12525f5182e30591fc90974aa4425826a82e3066c0cb817092f730344bd8bcf0ea2309a13cc19904f20952533c7b701d203fc0608254850b094412982850d8a068a45eca6711791a26344900c9b6704a48884db1891e132c2ef43738b9e0dca37cc5cd0df134ee69d913487cb1e541228b8882cf0f94116415f82ce057c0d14daf8486091475447b7802a1eda33cc46f0cf1359e6b390109b5717142d74a439e1a3eec11f8ff6850b068c1428a3c9227297c52189130ea229626d2c0ff04a913be2b584ee9b3f1354a3a4d5b8c86117c22a905096d33c743858ff696cf2d9c6ad8b689b372db4a0b822e9b330ef41934d9789d644e2344d0051f8a3fcc3448f189b27362c7f8833320310c161828d9291a7234c9334b6996d23cb26c9d03b071641423fbc7f71fe52d9e7a98b671e4d35ae8479049071e41da391c723203535a6a4b8d930716367268ed0c9213d234e46983951a39234e46990469acf405c1ca8fee8f0f45343c3412982760f7a07cc519046203e40944d6182f244b498b4d5d86661c2a6adc39507123d12323c2d70c8d354e72d82471ead34ee69d8d5b1aa534ee1218d3a9ab708f43858fba9aa7393c3858e8a9a7708dc3858e7a9a5b34b4698cd3104764642698cfe1046e3d32696d0171f8208fc78a4d2b8ba617642ed8822818b03141184d1d871640da68dcf171c9e052c6f04d19a44a452475f838f1d491e569d99067205e0cc48284235893a0a0c3ca82348e03014423787009a2f010c01c8d269a23005c9c9411d823a341e03891d481c70e542c080e29a030e9c1ea4a7b90060d9c0fd8b8890b7216c456452d8a5a29ea67dc59909ad21ee0ba835b02e1200640089588af30a0c2bc486f90f621ba48acd2f073636ea071c0e30e2d22ce48a9467121d1f4e3e988b290cb49944329342995315b416340e3a19e038a380c701090520167d688051f3d30d6275837e9867405c7f7838f20112fc62c18ad08af312742bc4bdd80964da229ec5990a7a177a5eac3330f352e368418f47040e38e25c5cef31bce08047a141eb83d60862458c8b103452d5e96992a30cbd2d367a5869d25864b4a5a1c2071c4d29ee297832a90db29ec436820503f63e4a53dca7b1e950c4e18981f28eeb37c43ba8efc964b12ac5004b1f98664752572c34d22f12b6691090f3268d05fe25585e502fd2b5634b871514c52ace23791169563084ca184a7b9dea07fc78a4a6389561342525c2b709561cfc88384d0947b4f0411941018462439408047d38fa62f0415c8a3e946b00048df4a25944a3a82518c23d1f752896792823d1f99286e7508ebb07123b1250cc2031c8d218e71d8863210d254ea39901c91a3110446847d3855a0aac52b4295a47e0a545a247d18fa2254c3e94a099e963b2411e8fde93633fc47458985871a3fb24c1d48b290d1b863708f2892a7082496248ef9e7e138478248739bbe21ca13fc27f059123b612882790345)) (q (ReplayFast.packedGroup 6 0x11da048c76b00e6033c97684170be2101c2bd814703a2005c0598025003e04d406080bd1d0a0a4c162924d21660264052820b0746085c10a85df101209542cc8361216210bc226826b0f5614fc1de865b060a00f498d84370caa185c048925f00123d7c33c8faa860b1aac9de830527751aae55a8aa5123a52ec55e465b837a15143e68dc310c200dc02982f50e82273432d86ab035a044c37e86330bf2188404280ac8747174c2ec84c7096e12e41d144c7940616aa21bc03d24de4c6a182c4370f1d085e5ba82170bbd074692681d085b32ad4552891d0ea22af20e8c76b00e619ec97684170be2101c2638849033604dc0ae8a0506aa12dc25c927b140e27841de88b11ab6086410e92c705b2095c0e881cf0caa1a9c1828acf207a2b3455b892111ae2a42182cd69060a4db43ab891914fe01844cf41d182ba19ec2bd814703fa07447008e9f14170e5470341d187ee1bac37386570d4a07443e1875693c3057420392ed00e6281409b867b03360f144f0876c940f165441184d7078928162d98a03a61e0d824f0d27b0431131e03993e325da105c20385dd02ee0b1472384c70346041c4c7c25f078917762ec807325da101c0cc815d06e649142ee83bb0aaa0f122eed27f26bd131e2ea85d90ed601cc33d92ed082e101c0bb81a3058a087490885dd098e0d8498984b90e4e13d41d48dce9093101c976841702ee01cc9088361097212dc2cd876b0be220241d1c8230efa0f120fec5f1080e04dc0ae81fd24f60e8c42445f39c8e068a232c55524110a16418828487c73dd476d823f1ec50a162318465050a12e416783590fae359c1f1835d0fae0b3c134944110822adc4b485f3149d0f8e232828506ba118c1f184b9059e1f5c6f99441156e2cec4b48a4f01161f9a484c94b133e2a1c53f8a69099224621f1c28501cd0ee61dc83b50b9a174c1f1910282ff2984617817f18511efe0d4808b22090a162328359086210bc418924d050a1e0c0da922900e6173c3df932520ba368a3dfd1531e5a368a142c831043a119425c846304161e0c4208dbb208e42245ab8f84818b0a14062462da1ca48cc8f945bba42a2782082c105131e242450a8a0d0b76285c1318565141516ee0828f928acb13543b24105820a242229ec0f512a114ae0d78b62822b14f42894105822a280c0828a13141a018404d81ad01ea02bc30f863126ae0442264c09b09861d3a08ac10514262834484821b141603d44a886310d2a1d9450a4105941a24240828a17142a283c0168265141504165068909020a281c46b8a14820b099c50585f7037206b4030810505ba151c2768a05050a0264057861f0c6204545084267835a01842f58aa112a9041650a8105142e283425e85d9097e1c64364890904ce263c5078307268e284c18a93a084cf24240828a17097a283425f87190c4601840d6874b141d04165068a15020a283c48482670f7d0cde04e874b0b76186a082c5cf0bb215942ac8105088210c42954105820a283c2648a03131e283431683bd1426284419b89088c5b18b408247bf805a282a316c5cf0bb2156421d842f0a571efc2958516820b263c2e785d90f7e04142b28559268a006c3eb82cf26ae039c7484565931e28341de8a1301ea4d5c4848a0f00c206b404e862d02210416208898f141a173c2ec855926ae039c20983531d5a159427381048a5714ac28687270ed93e4e134898e9f233f7411b90129d0342640734dd996ea3a026e4c48b03c9371e6e48dd903f6371a7c7c39b253d226e2e7889a9eef0e243e14731872e4a7a120c0370e61089e12082268cff2a2433f93ce8a6f0e9429b457d813a15f27b6ca53122229343a88a3e9ec32fd45db8be50ea225a27add2d31b293a262f88403097236aa448c1b5243522364468e890406224254bc8d7152d3d4e0d3878a904335a441083049e9f44ac1b04f499b223fdc199901e881310242d94f4783e207b424e93889e872b342408ace9e6b426c89690308fcf37343f38de09e674a3c69f4dff9bfe3c322d1c5a30b3612dc4114eef9dde4232796c26b1e5a3ca429c83249e5b09ac7948d7d26ca0952463c5ed118d29ce5398533158d1d663ac90310eb248526bec2511af93ca62a381071afb01ec0d146ab9b861f3443086ab0a89221644287948d5711b402980631afa1aaa784cf4f06623cc254cc52f267d0f5ea058aae85471ed4208914e852f0a5c1eb8a990545278651e825484e729fc5608a8d04e62a6a40ec3a9103915e627685790bbd2736a1e89e101ee2732780c46f03b51c261ff86f30b5510d69a084350e1116b62e785d50b5913ce22d84f325313bee239832a92cf0c9c192801312cd3be60368b8e9def252c5a98b51168e0c1c59d46c596d64e0454542878d8a0a1c43247818f023fa47ac823d1dad3bd679381fb1f4126161cb89849ddf3d3c0fd8fb28fbb082c0d283a507561f7410c4eeb841234fa654c5ab195216ca774c4c123091c7e2a2871f066621823d0c42f0f4101ee03d828125c228f2343ca9b156e2a3455c868715753b6669583ba9d9713a40644ec3898650aa75fcf7720a517462e891ba9d7b07dc1028fa48faf21643eb4eb7913e28341558aa4946328c4786489f85520ad451f47d78fae227a705cb8906ce07e441448eb9196450c4754a9995320a7c5054deda87e086203ec0cb00f9) (ReplayFast.packedGroup 6 0x6c97684170be2101c010817902ea2d8444d8135012a0a1c3e081370eda4bb403983c4826f101c2f88177004216c404b801b25da105c0ba8179012a1d0c9458b610336174444d88b107760c8c2e2844d0b660ef403985670b7604e49aa8315050e04d43e0804f0ab613dc09580811e8209ac09b886f03ba058416e913502824e3494781ad01aa0e0457f8af915d22bf42f4840f098215f21c0c1ad228e187c30d86310d86044c29980f316e10b766af8b7312d22bec07988dc82c301840b0893312fe2514761897c82c344d40a0833302c1077681e913502820584199829a82c321dc3fd81f71f69050675e89b0826f24240a08137135a26ac4d284c112d5050669d8ab6826f04dc48f89292962249a09bc061035a222c30f861b0c621b0c5448a8f14e500860bb801b25da105c2f884070ed600842aa854f0b56175c09b836102c237bc9d18434804301cc3b58381058a0b0c0bb801b25da105c2f884070af6051c135824d00424d0489f85ab07fe04dc1b080950126219407f8255043a1d24234820b0f6a1f7c235814103ba0b741c383f70dc6429c0eb8d3906663b721c3cf270666352a16ec2dd07ee0e1c0eb865f0d4e1f0c77a904a870f355c1998f7a85bb1b8c37390a70d4a075c3e18f5d03f63df20eeceef28ba0fdc56886e30dd6429c32b81dd1f163b8c3ed8e6a82831ed47a186e12576050209bc3db0f1100860bb801b25da105c2038599070e00840b98361026e04ec9b040218bb201cc162826b05ba1dac97684170be2058404a80930f92391c010438780e60b1413582dd0b3217c41c392ec870305dc00d92ed082e17c4203838102e60d840ce813702760d1c384849b16b10e06162829302ee006c2f892ed080e0204926834f27c60e041de8555268230d43da8969176e2f94a5d8bf487034bb40b0924d01260254039876b058a105c2f8826b01fe068c7238381070f38242ef4381a5da105c92681610346026404082c505860a4c00d84070ba6166412a87490f6a25a45db923d17e90dee28581d083fb21540b9417786aa05dc2d38d5b080e006c926859b058a0b0c149834d27c64bb420b85f1028e0e0423988190d0a4ec482e87ab009e0eac474880b091e36c4686820b074a1ed482e87fd094215ec25c897b0fba112c1bd84d9049a07f4187869f0d521a94853862b0dce07541fb8e691f023b848638f8683fb1ed40fe8387206a40fc1e4904c870f0e1c38686e70a120fdc1248ea2870f194c32e87db03aa39921c0c407003649340bb82c505860d349f192ed082e01cc1ae84b709721dac0b99363026a0e041e28d2b077603343b7438183361dac25c85a70b360ef43be838110120c1427a825f1c710c163b581d18e4e08720bbc4071cf2006e00d834d02ed070640e81a282ef006c97684170be2101c0bb815d060a074416284971c8e07040d190a10752134a0e8c01b0be24bb40e890a11bca134a182c5f10bae49742d541d1803617c4976840703a244fc67d8b59038307041a341d18bbe1bcc0e0c0730f6d05de97684170be2101c83485b1069e15a47ce817681235264187401ba7c64bb420b8407003607040bb8135012217c420392450f0d050655b8acd1596248456189a7155207f40308957065a41f2048c40727c60504048807303a22adc5658921134e01846a28d4b0792351a0e8c40725da4f8c00d81c1140a12e425b8355082e05dc0ce80910ed601cc2f881d116cd07060a093e3003602443b580730cf64bb420b85f1080e15ec14982c502ba493410e820b03820d84263930f009642c4908866107461edc97d85691b5210bc05e81f30f5609541dd826b0a7e0c1477884b30e061c1c331870d1e7a0e1c26d85070a0a0e2c6bc8f090d0d0e1e79c86ed1de50c1616c939b0cb10706162924d02ba0a4c0a0809125da105c2f884a106aa166c16c83870bb21f245c44141a49a0c149f1801b01221dac039867b019e4bb420b85f1080e07042d985ab227e0d8414982c502ba15a4330804b216248443db842f017a07cc3d583bb02822e2c3ba8dc30716277c5db8bf514ce50f446341c180e619ec74d830506aa356c0e041fd9e4e3c841e48f228383051c20392ed27c601cc048801b060a07f4162815d0cb6166c25c83550ed6105c2f8857b0bba3c9c7908eed05ee123410e81c1070e176439387c91dba13642f98f1f08e237ec2164387a7c6006c3b5807325da17c420383868cb7166c25c876b0be20e1c35286e70d3e429c2cd8355082e17c42bd85d90f9217cc1fb8f31043a442c77045f38ed62d9c6e783a90be517769f18091060a07f42cd815d25da0d5400d876b00e6105c2f88407070e17643e485dd17120c2a2eec03f0072343a1c3c3a30bbd07f625b92ed06aa006c3b5867b082e17c4203857b028e1d740bb909b06e61be4744889103fa3abc1c388b107762d9c1918d5b07ee3a14373803125550e1e00d92ed06aa101c25b88911d5e19ec20b817703fa17c41b9875d0af6051c1c38b6707ee1b9c352888d1ab600e41874305a7c6006c3b5807325da105c2f88407261e0d842d384b7097205dc0ce81d18bba281a00dd2ed080e006a048d3e325da101c048801b82d60d7404985d10b662d84922801b008e1dac1de810307761d143d0905c8037101c2f8816b06ba16c42b492ed0b66226c5b0876b00e60f1400d927f064e))))) (q (q (q (ReplayFast.packedGroup 6 0x19e41dd81a3028a0ca233cc19f28b513be92684ef11624f84795465d84c62422309d24d0bee0fdc12d84b90436377a2c3c08b14a50fde20185b30bee06e43b58e8906ba0d543e3825b0036476c2c383bf04ae49342d983730ade2db410d80a31c9a14dc48487b5111a40f41fb8b3a8b0f49342fb801b23b60dcc2d7856f078a13bc12c87b516da028c77b425ba49a06e43e38403003617dc1de83c301ce0bb42c3825b0a9e15541aa84b91c6a177c2b784ef16da1ed40518613207904ce4b48bf5173e2fcc0998afa8c272cec4a28a8316a22d1c516808b0ea9161e2aa85b289f30d5c6e144a5835a46aa1a8c4c10e9d032606491448477493493f80a5104908e611c823b00c50bce20280e6857b21746dc426f88aa19e20f2c0d700c5074e0929248800709bc11b845b0b0e122c15e868b0d1a198c32981e50006074a143ce4f05e63a2c1438e9706ae0d241a98dcd1d1a056474942f39a4e393c74a8333251e0a1c74b83511cc64db435085ff0d3e0ccc0de845905e621fc23783430886129427c43519aba3a52148c39500c50a1e1aa8e951d16393c7318d2726da1aa432b93751a2e06f435085ff0c261a7c2fd90a70666114c2508c7318ea014432e91fd25a6110ca3587990bd2148c079820b01360a1c56c82911b9a0d449068e8d24ea39c2148c1f905210a1e0d685e90d3e001c929831d1632488414387188e873adc53f8b29055e28a2395c04b26451c26384872b1e3a081c810472b840608247ac47099be239241028e228a13493428446f993960acc4c946f3828e034445d82cc8dc306b441e89508dbb3fbc80a879b1e291b0e036848923b11afe7db915489a7134c9e589948d57114c8e7468789ce492a33dc3a5252117762ee820503ee39da2eece5d03fe392a17cc5dd28fd037617c80b701b9197619991288cb7225c80746599c3a0e641c690748c23230440d8397210917ce17a87a282e305c43ac45dd8bba081452145dd9dda07fc78645cba69212ac2f290f88b8b343c7758d4e8897097c3d988068803112c2e2848f0b610dee20080cc842f49c440641eb872e1e32013c02703d5056622d81588343068410b41fda49a07f20e2d24d06f506760e2819c846b172c11a45d983361eb21ffc5f107fd0e062ec83808bb70b0483745d7832628e22ead101109508ae219822a875f176c1d740198032299a2e8cd01108916ee2ca88e48afb493468342358baa08d2284d02703e1141e02590a489eb10dc53f429f853e2a6a279c5e90bca3022269c1a7035206ac47c44cf9baa133c031838d1c6d133e1c583991ba11256a4984951cbe0e347a2449587160e6472a447589a617c425c84f3036e0654418821d24c612540e2872b04d6133c109825508ea20e2279c7c709a70a1498e44758ada49ec0129352876b0edc1da84750651133621d87ba886f25040458a28885b0924828435f8fe60d7c0b8434380a200e422c936d066611bc34f9129271a0a6c88b90a7099a06b494291fc85d30cbc9934279840e4aea031cd371daa018c72f415980da4a640ac8489040e10dc1f684f283b71afc36040639cde09e40ed8ddb00c60d5c75441db84f200dc8de864d0bf611542168ed703b62f5475441db86923ae4244806d086e13cc1a1835307da3b42031c46f00a200dc8de864d214e076c32785ff0caa184422a83332512018c98f81610bd20ba2216c279006e46f432a86a726da0d5475442799cde09e46ed820704063b5c74c83551d521da45ab42799cde09e41ae8ed684f3115401b805108de08141ab8ea906664db434f86a90d4236842164167a1ca09e47478166898f014c9399252892f066c0cb8172891b0494073801b256511ae4b08dec87734a7c81c4103805e0164081935d077109ce1398abe886b1a7c35486a1085b429c3098770880f05b42d943f780c225121d4ca7f1502246453c8a87295e2a121d1c37d164e15ec45682a505622c6a10bc077042d031627680c487430e8410382051be90e867b982031bf10e1e01e80b883d7112c39381ea8703173412982da86f705b408ec11d163d0c8e3d0832885bb0e6c3dc42c580964bea161c4632956503c40992808483118414d80d5251d048e161812305ba3fa41628f0b08b6090432887050c9a17ec1a483531fb23f8c03690b9086e0fb45c742dd86aa0b0e7e88fe704821954353936d1afd09067f382c3058a3f441918e1306f635fc12082dd1f910906785820504810c8e16182c51fa20c8c1bdc3331afd0c8e16182c51fa23c2c1018fc91afe0b76785804508aa0c2c35085ff0d52184c34f90a71ed211bc02891fd049a0bb43af42c59e160d5c709820706aa3fa2161cf0b08aa4af498d8fd102470d5c709411d82460472143c6dd032201a41d0424186ba3fa20fed33702d6048408d8d0683eb36ec0eed04706664222055c0ab0ec9067639381f482ef36bc6ff416180a209020a0cab71572247455282d3157d04d6710817880430eac449401b80420d5c203817702c24d0401085f102820b0c00d92ed082e05cc0cd85ab0ad204d4162932482c300840a082c525da05dc00d84170be2101c2cc846706ae0d2403990b102e64d8c3b593e30026005c0ce88191e5605841bd8cfa82c30f1409b8ed88283006c203835702f104d600d92ed082e101c09a4137887210c45ac87de826b4d0c0fe402182ee) (q (ReplayFast.packedGroup 6 0x19c434e845106ba316c0338c7706b2332c5d286bd0d72180c356888d198e0e2c5dc48919116224a446c88d19862244449c319199922464468cc3111731041988ccc868b19c4228869d08ba0d1442a8beb071e0e541ac884919da222c66c888da4960e9421d832491170cbc62343458ce21144033835d0d3a313c1a2839511150d161a2888b86b231921a2c40f0816103442e869f0d4a001c2fd86cd0dce0cfc19e8bb907e200242128c610af60c841a28c5c90bb1f0c628467188a20d541ae869d06b2332422e8c3110aa318a228c34d0d3a0d7462f8355198a019c63d845106b2338a228c6730d3e001c2288cd30636310a228c85d072a19cc34f86cd1772337c2bd8ce1068b2344925406786aa0d341ae869d0816019c1a28cc5073622321a2c69d06ba0d341aa889308a2019c445889511261144033888b1121089e2058b9a80cf103c2058c5b18be0e6c1ac90cb18ca1a7c35286710bf61b9c1a2833f067a0fcc62a8067090e05340f98c5904da09dc1138c569127319c44b840b11263314446c3592196338c44686a4912f0e6c44ac39906b2332a449c89108ba2152448c40b06b22e945ff8cca911b052c5fd488b8736215243fc40b18863074623485d881619cc1ca949e90ab2e9435b937a909f0cb4467831880470cb4011884da1ae0c62425c6570dd521261ca839b1901206e19683188d3b313434e8d0b06ba0d541a68c6b19a233a45d285fb0d3e4db4684469d99321a74635884919a21e6c626884919a20ccc684469d8d3a19342fd8ba710350c6e207840d00a60cbc18d469d9a1221246688c4d06661a749ba81fb040a329c66080752672018c11e8ba302461f2c679484990920d5c635484986a60d24681815919d12116236840f081a01540e7933b064120f6207834117b21b0240dc34f19d10ec61df912123d606dc2fa83b12581206603084a5233e0442111c2230aba479a409d2150f11203609c82bf02e91ad63b286b5268d1f360d8884c8f7309a4289464580b20c9a2b4c01b0a25127656a822486a30d4424e826515ed1276499849d136e06b42b482e30d32188c57d80610e962c0a2b4cae3055229c2271c1b70f8d0d46583893315f62c0c04e849d136e0d44582449d92662c0c04e849d160a130400e807314e22c248ef8a20893b206c57d4313893a135a0f7cb531b6e30aa0e8c3a11bb9065e22d90da8063191440c801b080600742f88197036e0c441ab834906aa107498791af077e005400b80312522259c96c810b09ee14543dc84e3041612f444d8293156209740e88813020a096c0f78141112a20344b582fd155d07462a28dc310c21f34029929308da1834003883d24a2074421b8313108a39b2189c0d7122228fc1698a5483a32edc4b48b6517ed065e32288190ed6006c201801d0be2212c20e8355032606540cb83130b3215a428581d10d1515a618982c70ad2447c424456984d60b1c427821c862716c42b4856d0ace0c4c424484b8c8a15541e2881908ca00743b748498ed608743939324908b371c10082071c9520fe7648dd3040e395a41ed0a70bf63acc0ec92e7084a418482a8e2f252a416a21bc4371045209611e8122904725045948b4129762ce240ec46b04391916201864506aa16ca322c01b080600742f882c70ada191240dcaf7160a2c0c0168932903312e420185f108ce16ac2b685b3102b006c00e82c683df2a440f78acf28b22aa2409c105035606a448d46598cb23874031838b1d7520365628aad15ae248c492480b856a0344143444ba49a112a200d24d0801040e926810290134934412411da49a0472403d24d204d045692681148043493401042c3a49a0b0a3fed24d1bb1168e92685a28fd7493479a4171a49a05c23efd24d1df51f769268d7c818b493406247c9a49a23b23ddd24d1e511ee69268dde80f7493403d47ada49a2f722bcd24d0af109ee926827a845f493411747aba49a365a0afd24d02bd1e8e9268d9a8ba349342e84799a49a30d211ad24d04691e3e92688448f13493451e449ba49a126a25dd24d09751e1e92688da8ee34934474475fa49a20523acd24d11c11d5692688228e9b49343f54745a49a20fa346d24d10311a2e92688128d0b493440343b1a49a0ec232ed24d0f91184e92687aa80b3493402c4473a49a11ca26bd24d09ad123e926848e87ab49341ea45dfa49a440a084d24d0211176e92692d68b0f493481844efa49a51c2038d24d00e113ae92684ea89c7493427144eda49a1a12266d24d09d9031e92680c687ef493485943bba49a177a0d1d24d03450ce64b48ab70116293a0e0d24d03810a461cb8290853f4934a0b84ea84b7252c53f8a8715020c1c542413f804a2d6428a813f068d07be7a18ab6828b116c5e4401d85da0072099c587157903be9a18f4e803b086c2fb84030c2616c42b483f709ca226c33785db03721f1c246801b099a1d34277801d03de098c43982f901024c0c1948a7b028a03bc9479135167503be15a80ef02650516488899714a6287c71e8a3a81df0ad406b8286803b17dc0dc87c707ee100c30985b10cde226c10d84ef0bb6096c5b0865d003a098c1e2401d89ca15a43e384cd0e9a123400d83bf028a00741948847077603bc0828a6d13462adc55d82d71d6a0ce20a2c4e50ad213343a6848d028a0eb42dc8105108e0a7c1434145a49a) (ReplayFast.packedGroup 6 0x35c86a433d86a60d241aa840f1902321463d81fd0ce20fbc636845b067d0c760a581fc8633052c67a41fd881e29320fcc02300aa4c3c20781f9199e32241038ab483f3008c987840f19122ad4011820303f232c498a8ca283b70c640488c4880ab008c02a8c4f03b64c3c62d40bb89c202ec1ba41db9872318c011805518ce076c63484f70686314a0edc055189e008c0ed81fd0b4a31941c48c6109ce492c62e8c6718a6114c1968845178e0d3462f41fd83b6008c2318055189e319c1ac8c65071231842739269249614fc4278c5c83b7008c23181db03fa008c2aa926883fb076c02a8c4f004627241d28c5d081615ec2d28c6507e230e422386e283b7008c2318055189e103c205840d18c2217434f80070bf61b341b792b906e210a421384d918ae002c19e81c724124c1c1908c5f0926145c2a8856d08e6317202ac05518cd019e205839700861164a53405580ce31940ed8c5d03fa316c1cb805483fb103c61c835506920c746348c5f0d5e1aec5d341db98c6019c632802303b60e341cb8c6118b6139c1d290e3235d076e61c803500ce319420581fd18b60d241aa8c5f18a231a45d386bd03b61b9c10283f307e231640a3857b259107f6199867080cf019c1a98c5a80cf319c1ac834b18d2317c5d385fb0d3e4db461c4055865a213499e4023804601540fe806706a63192033c02303fa0e3c627806718d2015434e8399172a0d2462f438f804607f46288c39004607f402a8c670096019c634869d08160d241a98c5f18ca2e9c2c086c10d7a195c373927907ea315c0a390a883fb0d5c02a4091881e10345c940558046019c34e80550e0602440fe8c5b199e332c1cc8cc918ee32241c7864d21ba0604658438f8bf60d3c16ecba7198907f6048870300aa008c033869d072a0e3c4248c3119fe31946768c9303fa193400385fb06362e9c66c807d19c507f686e8cb90303049499b40918e060154383803908ae0b7404880550e0e1c0c01c845700ce060467f40918d3a117418786a50dce019c205809107e216140fe8cbe85bb015438387030072019c34e879d10960b743668bb90dca432c35486570fb6325a425c7070e0600e434e845d0d3e0c3a3cec0670d3a32040488c848e0f1a740338ccf00aa332c5ca8cc500460d3c62d47039882015434e8703072a311a381c70700aa019c3ce8cff192601140c0c1810e051e763ce804518791e76033869d0122312a383c02318711c0e1a78ce28123117404842dd865e0c6c86b82dc8dcb1a7422e830f0d4a1b9c0c08bb119da338c66c807d19e9115e34e845d0046019c6348c65012302445d84447800e0c6a0c0d311174d015601180670d3a0d6c1a58c6918b6317c2448ba70bf61a7c38190cb189e008c6318c510046019c634869d17ae1e7462c40238d3a008c22b844700aa00fc5d6830f10aa1a943738bb10302337c1a58cec8303111c02a869d0046115c42a8181069610446704671881e2f920c0c03f08ae0c3c35286e717621aa432b869f0cc62154671867121aa060411f8cb9195e1d243e5826d259e3292338c34b1925015622380230d3a19c4383834906a60154067884a80ab19c438383530692338c372805519c1212e6468ce318f62ec442592e48dcb1c1c338844700461a744498cdf17721b443728bb106a6338a449c3490e0f19c466284470046019c34e840f111a332c2c08bb10dce1c1c94b8ca326120ffc609488d88223322338c4470d3a008c20783410d7a1b9c5d886711996103c20583f9181919c61a9840f06821af43738bb10c062ee46768c93081e0d0436086570c3200f410392e524d632040a38506888f008c34e840f0ce2111c4468c3119960d24649889519c522362238023111a224a44ac3410d82195c22b82071795224e1a98cc8911b103c446834b19c20d043608657257a3242446c20719212116207840d277d111e42286710d3a008c22b808100ce1044665803f175a33b4665836100fa3364623832f088e0c6a422c67100461a74422850306a6103c64990d50c9a17ec1a0834919c52116011869d08ae19c420783530692324c19f8ce28ce31a740118457081e16041ca838b073219c402a8cc70692323c19f8cde8ce30e542c08457081e33241a48c91067e338202ac0230d3a16041f384570102103c02a8845111a31b41a48670911b103c1a4930d0866492c645833f19a521160338cc300fa0d8202ac58108ae01546448ccd040e00f422b8845193501561a480548ce331ec19fc207215d0156207840d067e323464a834108da1ae4356832100aa321a19fc40f007a081c8578ce5108a3272011c0670d3a103c205840d0046333c67c888d06a633fc1c5839919e2321498683490866339c682924b00da0cfc3388cdc911b019c67c8023199e223466e834919ce224c1a98cfe912701b4033869d081e102c275833f190a1af4025860321622ee42198bda911b019c6828023199e22341a48ce6911b019c207840b081a01b419f86718d721ab49298c4a89d701b4207840b172e089a011c06719f21a7422e8067004633743388cf100fa339c275885480fb0e94193807d082e0162338c0670d3a11741c788551772339c301834b0d4a19cc67f402380ce341401f869d00ce008c275c395082233fa228cc8907a3081c9ba434589d61eac89d83a707a20eea033c355068a))) (q (q (ReplayFast.packedGroup 6 0xccc0118c79008e07140928cd903a6002c1c48cd48047001402a8c8b19b6335c05d8023054e33641cb87bd04864acc659857b0b4e019c66e4055804601c402a8555015e0a9c2468ccb18ee01f4663833f029e1b4203ec2a70046139c1d2867b00fa0dfc00f80cb22da21c41954071817600ec0488cf7192201c467580b307120522059cceb030631fc199800b0216183c64f40718076008c0598c7f008e272406192a72492425407e812102b61dac038834f020502ce01d81db0e421ef434f823d214e32b4872824d23fa327a048c023081e1034153848d012233f46418397016633bc1d28c0a816732540c486030d4a3dda048c023091a0a9c05d8333031a02440c18c81071202ca048c0bb066602420c6c40f081a0e945f340bb8046102c05d8c45187a0a9c2468c4718760e5c3e186a50dce0fc42bd92b2817700ec01180bb1881060e1c88ba10e4102ee233932a8167008c205840d0e421a7c85386cd06e202ec0598c7127aa09340c6400b88a600e418686a10bfe1a9437386a90cae1a7c366803b0102171c2058183031e16f42069375044e0dc41b7800b0166109c946916107664964241814721a20fcc1028cb8844f00ec99b8cb5040a089a0edc397029101560578cc8800b001402a832d065e312202ac0af1115001600280af00aa331c048c09119be089c0ed8c8e844f00ec1ae8cf083b72e9c35b932c81230d3c01d4055815e015462080910d5e053e35d803b06ba0d3c16e8cce80ab053c01184e700aa114c236881b000e1bf401192af0a29015602a80070d3e4cb464a414f889a076c01d8007178e1a7c996834f191902be1ab803a800b00ec1ab8005015e053c63b40af815e00141138b98815f001401d814f015e0e341ad8cca854f0d6c01d414f800a053c05d82278d9e1ab4448414f8076011c0678cab018242a4039814e831b47f4637414f80764ccc057c03b06ae31da002c03b000a0e24057814986b633d2057c00507120e440a4831b000e1a7c9b6803b015e071467e40af815e00ea0a4c03b1876071462340af86b63202002c0050d3e001c02a400588161034057837106de0014211830e815f1b3c3568055908a0c6c61f403b82920d2c0a780af18fe02bc153814f00aa103c01d81fd0632296201dc18d015e052402a930906320a9c01d8055223a1a94373840b07e61e44652418d831a0d340a4418d99f202be153814900aa00ec20582f3015e06340a583f30dc61b9c36686a5067e44741a6814919ba01f4678418d8292053c01d802309ee0d346378c8518760d0c64140af829e089c6418055007600fc207840b030606340c7840d02960fcc37186eb0dce001c31586190d4a0c6c9bd8309083e0c84004800b011a036405789870c3d0bce6238c930076118417982a700aa00ec01f929a85e733f40a4805507a20d3467f42a780760bcc1cb8cf5072233b41538cd9044e33f2179c14f0076320463f838918fa0a9c63c822719050a9e03e8148844f00ec2298055007e0cb4426830a829305240a780550076102c1138ce318f6052c1cb83f30dce1a943c68ce4844f052402a8ba50d7a1b9c153803b00aa2154229814f19fa089c64142a780aa2e942fd869f029e00ec1538c8326da30ea153c14900760e5c67e814900764db4623414987f205220c4c391173105266af8149081e102c2028a5c8293008c2e1840f081606240c185bd029216a460f887916910526208814f18fe01540a48cb6829f008c207840b081a053c0db82a7248a30541e083bf0f8e144a153c023029e06dc15384e722720efc17983d30a250a9e19e814f019e0fe4747807325b20f7415385d3077e4482179c52f0761053e179833d00760c0c011840f081610341b083750b4e053c47380e70a2604a491483bd18290dd6067840f0816060c0c6818f06ea27ac5f4881912ed0dd65ae80e6854f008c27b85c3081e06240c185bd081a302c52d8c1b054e2eaa19ec34b0046103c2068323063a0cf40739239258225d45f38c190a26007460b856517890cf6011834b11ce123491443238e8e01cc93f431d91ce0c7428992c11b3248a4073431d8036039c9608322854f0a9c9f5414f89ce49f201dc0550076053c1a48355063a008c987833d18f6321441e8c6c867b0d4c19e887f071e0dd464984eb19190e3e67f84eb19cd0dd6205883d07a2338c32a814b0dd20fca19ec02308ce42c400b833d19c6324c41e8cfe867b008c1c6833d071e139c8998395074a0dd41988c4b107a310a1cacce1107a33e21c7ccdf107a33c21baccdd107a334a19ec023187a3244647833109ce44cc1d28c8a863b3394682883d1929053e666814f199e015418e8c410ca6114218ec603063a3314664833d199600ec62080230662330c03e8cc7067e123463b431d80aa053c18e8cce829f332419e8ccb00aa008c231834d198a2e9435e86e7029e12eca0784d72501053e011840b0af6169c1fa814f19610cfe1c68b98867b0cf41ac8cce867b01541a58cc5063b20f464441fd87fa04ec0fcc1b502e500ee0fc803b18ee01540fe833d063a332a19ec03b111907f620281f9067900ee0fc803b07ce07f419ec1b502e604ec207840b17d100ee0fc835303fa051c02a8c81192600ec1aa834919fe338c1038ba5218249aa0fec05506aa0d241a9833d03fa052c67f8ce3174a1b0432b8c930ce2) (ReplayFast.packedGroup 6 0x2abc16382e30ada0bf411dc69907762b5c36484bd0286465c19d892722e22b1a0d5c10515ba2abc2f381ab153e1314543417593ee27e425589a882db27f459289ac82d7086c1a84163949e25a455b8bf506722f947a98bf8818f031c14f415b8aea0d4208dc2ed01d306cc09d85fd003205d2049c121023615f2048d097104500ee4b68959005223ea00cc047000205b40b1803b268a10742e68073003100ee000816d246100060178073078a00bc0748441227201cc24d84310872024c1ae8555012214fc0238bcf02d605b40ad8163010209944048745261a08ec75f8211041612d401d882307e24fa4239806b05f211bc00086aa81d301cc017809306ba1554048854f008e2f3c0b5809702da056c0b1808106ae0d3c44781290c8a2024132853f012e454c6d284b5209e5324180882307c60fc46b48ab30ead00be0b5816d02b6058c0398047077a2f3c924880924fe00bc82780e907561dbc00d85f7069e19746d9867881d301cc074921f04d6086c9f044b590061fbc53d879510422fc2249cdad1b29120e7f98f6b1b02115e237845688e72b042818ab68253223c09444658dba386a157c0e70fc60a1c23282ab12320abc48642ab85560aa40824465927e246c15a890e872b234c2f0865884430e54a394201840208820edc1bf0be500862e9802080ef01dc0ed4037808a00da230c4670a9101ee0cd807a88bb011c2ec437386e61fe222bc0510ee5114e0678b9c845710ec115445185ea131a010c5cd0041111e25c85a280f7064c03d4435813a303a215c01d11a110a646a949c884701849f2818b0dc1080e28e80c4809301d4024419d833a171410382031b1d107e2338464881f0c943f7440d836a1014896440b836206b44eb4407835606c448643f5877a48c21f9c92b135e2b0456e8a9715bd068e08d8121034500fe01f92c71a8200cc6f141a58bde06921f8c689203102fe05f80ea87bb32a416741dfa1ee1a0c0ef43d981ea00a214fc29f0709031e9f080c687230bdc1c842dd8b720b721e9c5e70d364c621e8c1b510f50f063629394876b056478c402f812e1bec03a815b02c61f94017854b04220fda1d8c953072a28647aa4395840a21f21c8c033089e1b0a1c7c0450e2d052604e86d902910dfe305872086131654184437b824a0b121bac22711c50dc62898b6b00c505760ae816503450dbe613812f11890cfe1de8782867b01146f34041808601049cf4337a722039c143433593fa301403089888197032c9fa413f827e41fc1cc8ec0865b091c72e43218692401a18dc243048a018a00cc01904d50c6613180e6861f39d472c81fb1d9d0c3637f86d4861316741dd42f38366203200bc277268601d422081db04661e2400b84b485bb039c031425b8a06018a05dc54d0176142c2868726807f00fc01c80451a1d089e113825b132d08362cb859f0775077e09681df0419082607a81ad00c20cda0e8c1d11dca082476d42a7843e1cf213ac5f12331096e06980d71381089e06980d51451088e05d827f0d15088601f84590caa194430b86a70e0a09d438b83ef256d07b618b86b30669071e2f587cc833b347c68782051a29048e4208b7316762e7c1108122806f00dca3b41458ba21e3c2ef8573074e0f6209fc38b071a018a09bc7d724260e8a076c7dd110101ae4358868804f01ac28685a10b3203b429881450b4e04fc0138e03027e169c013806b0a1a16842cc80ed0a62051400d8136828b13a413b87a5004a067209bc57b04c216e40738e571d9239cca27814481db01ac28685a90b32169c2748231002e42c43168027004a07b4345406b8b5216842d384e9038e01ac118862d004a145409b8467004e02ce1a3836080d701ac12980ba80d7169c0188027003601ac09f84e9219a16a41c180ed016608cc01281eda6c20d82059c2770582087412e846b01ce380c12d85b91d5a0502035c53b017604fc8f690c30b5216642d0868d0b4e02cc3a3804f038e04dc3e58027099609741058e030b72374c7398e6700d6395a09fc5a703da13a486685a1027e005c98293d70446169c09f801b01ce009c018804c844709ec72385da83db13a411880170b4e04fe018802709d216a41b08465086204fc118862d004a0d1a09fc031004e16a41b085a1027e09ec2d4802700620d840f6813f8b5216842748233230204fa0f6c46504522f342c784170f91009e2d08599003613a40f682c11a2208c410e8d210446119c0138048844707b416084e9003634441189303010216a41a79179019a16842cc868d243e089c6d18222844f09744c742238526208c10f84f704ba089c1118911149a52ec51f42238446092c3f1934f01ae52ec5f2422793c6294c068824b044719dc33a863d0c6a1a540a882cd13a507b6274801b1a2208ca09fc025068e237c218813e83b708440f641d3843609aa0d2c77d077506463b6818f84160694393418d8426509a002c00504450626002864683070014215414f800a42da0a4c0050c81040e002819081fb00142e440c5800a1bd205dc5a10b320eea059c37b1a7a1d22057c05108de10d2048c16b080d01f6460861105223b12038c62f030e2312033c3b5064d01566ca8db5072e34ba01dc295209e1f4a011c0c50145002e560892b00c226ba002c0050076015400583571985002e00280551916336c66b80bb0076)) (q (ReplayFast.packedGroup 6 0x30aa091c26b059209ec2a340e1844e032e4208062818f01cc8544097a2f245fc16340918cc201cc283403f874a052201cc01901262c7a000c35d007200c420184b7003a006c2f8800108c61dac0d5817b06120c142d384a109ce13a43ac821322320a5c143803f012238644c28d9309e902460488f60807f0a1c5188eb108a60e5c4894039858600061aa803904ca095c131801d085606e42fb8831078a00fc1ae80011082025c07387b7080a00bc53e827305da086c5ae8e9f018e380204bc097044e018a000c35d007210ac418801d296a000401f826304ca0f1404b826106b21ed417683a503c5025e0dc840502e6032c1514001803a098c13280e70f6e49fc0008a7d0652382c1e08794807f00e400e8831296a098c13283c50856095c01f80e70f6e146493f8405005e000453e8329153a382c091403f8072099412b8263207a00fc00e81b9085612841ac835d012e058c3d881350245025e0a5809716fe2e0c5c380e11709025e04b829304723a1c0bc867f14c1052e4b9898112fa25fc070c4c109fe4f6a04bc061035a2a2431986210e96304c9ef8c10807f2cec5a98945162a235c4a540398072100c00d85f1012e12840a581ab007e0a8c87281a101c20b647b68437043a035c0be8b6f1ca6356c105829105d239a2070c8cd0f2a205c1cd8399243a1e544298816807f00e420181ab0be2006c0a5809709423d8404880e1062a00fc87286f681c300e42f8801b0806052c2508f610356025c0d2821f0c5a03820d5c01b01ce476c13a41a5807217c400d8403029612847b08091012e394c01f81a1880617c40a483a523322a64135403f894200e400d84030be2052c1a6835d0972025c96c82a3007e0c547b080e10122087c407414b85260b742d740e180361dac250897b122603844b9895d1dd225f2070c1a901c22f0c5e88aa9013a4d1c04591b281c306a42f882e30d321a44311868321d2038407b8c0f01162cd2070c1a905c61a5c38a86950cfa12dc25c84a1005a46142688b7f175212f424091e30ada1d540d28c1881232d4c5968945005a2d1a01fc03f0af61dac1b982931ec2244c41487951712205c124814b08420ee201dc46f0d5500e6a5a803b04d201cc16787d7007251041df840e807752d404b84a104d600ec3c187a7059e1f5c6f983251c0a3d8201dc09704d617d42a783bd11a252d43b584a1064a024414982c9059e04e40da840506ba0d340708129019e44e428c927f021202640d0828b0ab606ac4e68f6105b200ec1428bfd13c62d043a98bbc850b0a145da88c713b90a16260875117822eec1f485ca8357382c41080f715862a443658ac8812352d404b826b077a0c9425080910fae039c14387ef044e3d82048d4b5077a0c942fa854f091e234404b84a1036a10141ae80e116ba10346b0921b22720e8c3f7809106020b644438b6714161c8a04bc4a104be09741428107062206ac04b94b5062e0abc01c81b50fde0ca419180e0807321047fb901f0c8636447ba8039059b02bc37742af81ce0abc1438843269e0b3411387ef074a0a8a166c7511ec227a41338c10812f06ac142810704ba097c25085f1003612e420180970cd616bc07382af24560b7414380cd10864d3c3da82cd0ea23d8426a8c1083570a1429d876b064e006c25c8447058e1dac3b3821303550c9e14281070a7652d446882c9059e06d420292150cf20d7424b8ae522750c5e3eb83a3036a103490a800106bd0c4614290c30a8e1d2406683f915c90a1612e825f0ed612841e2831105260d641a68317050a3d8218bc07d072a223c0734285850a0d64149876b09420c5c2f8801b096e166c073883909da01f475684bd1226210ca51934e862f52d41928da28623097c12e83c508ea0c4440e8da28623097c12e83c5062234b44a58b3b1652270444c8b3c8623097c12e83c50622039c0da801b080a006474e43118fb2222459d42dd852e15b43eb42d58af60dc2153c495040e133a14fc1b7077e48d2070c35d06b20382130c3c105b9092e12587771af5092e19783331fa500be15f840d005e0bca11dc775040e29ba115c45b291d06ae115818e812f025c6d54149864a0c9c21d8bb281d70304908807301d503de55e80f7135606ac569892704122b1a07bc0f700e6041207bc927159a06ac56980f715ba00741888aaf15b60b4c54340f781ee2af40a48adb04760ae45434149924e06a456681ab15a64b0413083f9152a2b5c56382d50a5204bc0a4423b959a06ac56980f7124e14845639399013a0c5c36b86db0e3a1b1c3e285c106d103de56681ab15a603dc54a826115b61484a0d8259155d06ae566823b1356098c11d89ab00e62abc0d58adb25822a1c08282fd07f22b5a0d5caaf047626ac4938073020a06a414f8add07ae0fbc8da84fd0d2a0f4c33a8ad703562a1c16780d7054e092a14fc23b13560efc271423b84760ce400d83e3077a249c5668add15b613f42f18abd035a01846fe829e87c70ce411d840526890ce6557823b067e2b6c19c8926847708ec1f183d702160b3c19b43e3820a08ec56e8a870572042c1768336847708ec543433984ce2af214fc257152908ee2f88105034e042c566829f06720cdc00e8aaf04d60b1c17182fd0a5e15b411d433985560074557429f853e0aac12b8aae853f007408583370a762b342f88105034e) (ReplayFast.packedGroup 6 0x36446b7869f214e0362076c03d06ae36041ad8d8b06ba363c69f814700720a1c1cb81eb25761a942558dfa808f011c01e835701da36043148f3281db0d746c78d3f06b60d3c1ab8d8b1b0a36043988489008a3ccc94f828701c6029ca2083891b22037e3438d8681b300f49ea8d55049a11bc0eb820b016f095c10e40479a7e000405b82870032011c081886f1b1215541ab8125038a512c6c08d69257502de69f8d8906ae36042aa8d9104923e3a053cd8306ae037a04fc45526ea4c6c68a40938eea08ec3bf408f84963f3c7e583311ae1023622a844f1e3501be0d6830500e6274a021c0e7055d00fe021803f052605241768bbd00de01cc4f18b410ea60cfc5fe406f94a600fc02182ed177a00040a4876b16820b3c16382fd18020fec1ff814322f2009c05d807f0531010e01f804325922af40218c07007e01cc17689e3180a05245a08501113a22845de81af088a51a4454851f0a3a113c25391d28087006c5298b41007e00040a48043177a0bf460083fb07fe06ac013896d180a2ef40a48b4105a62ff414f876e80870bb401fc03f14a601cc01f8a53168205244f1806f011a2ef400d8c07044e00640d781490a060ab4021408d80de05245a089e301aa00fc52980010812301c132896d035a052460288a304ae2de2037c03f14a6278c0378bbd00360994289406f82922d0406a803f14a60234143801900dd0236156801b180d01be0d784f7007e294c021c14916ba006c6008c0707d20f4a01fcb41007e0ad407b403f828e25b40998b41028e052406b828701ce042c55e80931a2a37840e581c91bea1c040214033819e04340534011837e0e42007cf15001e0d5c6f0400f807a020469f835506920d4c78d8f111e2e113c2448011261a4c3c2198f1d0b6616040078bf900660e2c78980c316ba0e12007c3311e1e492c78992950716136c35e800f0e1a11f428240338b0212240368a5712e22fe404583eb215a1cba008c3551e360d24788848900da0bdc1a98f171a7e00cc040828702f2346c01f806f1e26185431380b7252a0e3404680d90d82018402e87d5002100fe78d8f111bc2023c01f803c811f027c6f08f1100da00cc35c86bb0d5a023c05a8eff07060e741d28f0f24a600f204fc0511db5023e78882f70c0206fc76d403f891201b417b844f00662e3c1e3803f019a3c3c77f805308da070c05a860508a219241ce8aa280df122403682f7006617ec94a8b8f1e260f1c01f80cd1e1e3bfc02981c3288d00f6000901d007a40640a98ff3011e1044a20403d80de0a1c0218081007901be000901d0086054c7f9839704f23c6201ec0010079010e70f834f025e010c78c8103050e0c34000901d008603b41ad90190e623c62021c35b008600e41434043a0323e5c000901d200a32ec02183970e2e1a7c35185fb0e0a49d493683cd079621dc331806f08b2122425793791b921bb4260857f013e42ac0a787190e1e1b2487b86830a66083c91684df03b5054e0a983552039054e1ab83532032387c1a483b5200904be1ab8ff2811f3c64385928f01da21da01ece1f019e3c6480e83b1007a0d247f982790f361fbca20834b20321fec34387f6807b4a6432887050caa185c32685fb08b600f4802815900da1224047926b0682434c2598b8f035204bc26081530c7642aa076c2210072088478c828711d63dc4124901f06ae3fcc18880ed05de0d6c80c8397071e1a7c85386cd043a082c1a790051b1a01440ec81d5084e093495290e520190c46274915308621e1c28a430d86ae3fcc1ad9019072e4aea184cf071c22081c7f241738502161a081c0190df503ae02580ea81c3144c07040a78102029c0b9812b02050c160d481b1147d0c060d8822522e61d2a174c609286a0ccc90e422b88be08aa172c98306361d9c16cc65b050d0b0e48a8d94855f0dd414342978b620b7414342918fae04e41d141e783ce1ff2145c75b055a38aa142d06b210a38fc0ac8f4c84b71b5418686de83430d840d083468263122423682f5089e192c02982f50bf617e41b68131171d031e06392fa848f0bb406092ff04ee059403b87dd045908e60258796845f0b9434a87250a85089e06a825a83df084c11741df83be018c1228d2283bf090c1238d508343127c2db417b88821394274937c82c7144442d84e5051905562ee82868297130487a917c8083010472841498292058c52f897d01ee022c0d48b53056a052c96083e721de1a640aa82e317a1052e0b180f714be2d4c15a89f1066e05242fa897d011606a43b5800104ca2f4416786f305c60f9c34c83dd0c4602ec0a5415584ca05260a4857b02f6058c52f80f702920aec61585e30af625f404581a903422f4410d83510136451c30d81df175e07bc0aa8c2707f24d148bc83bf00fe15da0d0c14902c6297c4be80f7011606a411286990c4610d40564149985a03dc0b18a5f16a60ad461585f1003a2f442f581a1029227c43408337000209ac61281a59952009c2a341a182c6297c4be83e707f60dba0bdc16303de144c073884300c5058e0b1807313e1058e5a9816317a22fd44be801b185a486434a86310a7a309419f82671855058e5fa897d00e627c403081ad0bee06cc07b8405083a303c3a582090c36309487b802f175e470c0b5414ba6ee0d420a4c07314be05244be80f7086a18ba0a4c5eb2582)))) (q (q (q (ReplayFast.packedGroup 6 0xb84144414b82962f040a88c09168a00fc2f6825f16fa03cc35f80d517f105460a58bc102a2295c0da803f0bda101416e42e3a9762fba0a8c14712e200fc0a58bc10eca1a6431e86950c622d143e9815101162b0208bc1af05d61a54318811712a90b760d782eb05ba13544b842dd835e0bac34b87150d321b2431186950db20b4413388af11562fbc04e874b0d6a143c8c692210f9a017c02e847f08f21224019806d05a61144078802885a703d4295922721be00a2157c0d507b10a9e95987830a2505363dc80e6811f026c0d6818280072e243f7881705d20d9c401808f029a000a13ac1b523c907fe40387fc83db13fc38441db866600f20c2c2930309073612985788093012443640a58a8e217a03cc0790149072627c8a7a831701844ed4137852609ac3eb8291074604dc0da828d24061f720c3c2cf0fae01120c2c1910fad052e10d8b008223417410c40a98a261c2204bc3bf233101f603e8b3716522cb449f8b331656130404e809721561c4c38c87250c461b242529347137e0c543cf93a107c2146ca04894a812f2ccc594848112962cac49f8185013a025c4df934f03fe097c891409796662ca42408269129501f649f8097165201f44a58b2b166617a4240808100020274018840306c20cec0a54097965224fc5958b330152100c03e894b012e09d41df8186812f2ca449f80a900fa252c59984810806025c0c2934f01ce3b32054cb29165a24fc0c28a2703522cac04e8b37031626fc9a780e700c20b54054861f04be18c458880f30221062e1348b37012e2cb44a5851316d6062c1df908506b638fa04bc1c916522cb40c28a27000224fc59983e707d60fbc1cb8b31166e0ffc337807d1296120404b8dd7091a38ea04bc56b069e025a0e4cb29165a06145138b2b1666130449f809d03920fac1f78b31166e00c403e894b090238a482181ed069e2cbc8cb83bf08ba076a0e4cb29165a24fc0c28a271656000459984c1013a20ac41682a7166e477c0e4835306ae390c6f584a9039a193472080011c86128c254847b0c96136427d90fd1c89072615381c906b61e120e4cb37165a0724960851316d641320e4c18503910a9e594818516662cac260893f013a00c4201807d129612040f69041165e0efc0e4d34f01ce3a8a0c5cb2b16662ca40c3c307165d06165968185165e2ccc00d8b37030e2cc41f48405067e252c2898b6b165212048474187830a2cbc1fe83f500e626fc5998b2b098224fc04e894b0e9e2ca20c2c93f00e626fc59582091651026624085e901321c6c3968b21097d02663128637094a062c4a8407d84d2061c04c80310036039c05d8185080601f20c2c191052606120c3c2690002026400d8191052602ec2f783bd07fe039c018840327521e643da818593aa052449189e8813302642f780bb0002100c89f85588133006c9e583bd01320614522820914810616030819105260b8c34c8623094a062c369409983220a4c00d93cb077a02640c2818701a607220c3c061030e187c31086310d2e500c8ba93d2830f0184252874b0316500c318869522ea2d2a0c2c185013a061c030819105260a9c3df8aa6854f034c5e1418581320ef400d810b165e4d3c07a81fe8133105c1de806103220a4c06882a7013207fc0c280f50f7e2aaa04cc01b0216039c05d8099013a0abc00083ff09dd0abe01882a317850a9e03086d3031647fa09fc2a7027e3b3c83c83932121064605d8001080616ca05dc2650322006c96080bb0aaa166401882dd2882010a05dc001032217bc2d880bb04390646285850d0322165c34542a5946e273a14cc001141109e61558e5a84971fa40a24173833205ca11dc0271d95067e000887280af067c02b422780324252111c001274507160e28ea680df06c403740e987fa03a2110c54d04450016293800483ff06b440c406786460c7202bc05700cd000e0ff8002841f1f7410c41eba23203220edd34f1d4907564ff82a513a1072659d8149128a2d1c4918b2c82f3389c792817920860e1c7bc41c586b215ba0bcce2711063c920a2c00f1e1902c62f180b08187030c1a2814480831f4c0214037867a00dc0204153a2ee010a0a7c2371cf504a63b5812881771dac05d41458ed6051209ec76b080104ce3b5813c825f1dac2ea411d8ed615c207fc76b116d03b63b580fe81bf2e2440b823d011d03663eb82dd0b6102c627e88c8814f4d0c24c8864813f0d843af8346808b01146c0809f06aa363a04fc0451b020d246c280091a2a027c6c581591a7d027e02283531b01011669f8009008a00040ce40458606002401e809f0caa1a9c38592bb0fde510402284111b1501160048d150ce602c41cb8044808f092414340459b22037c14340098072029c68883571b0200f469f8455008a0024185869f214e011c1438249047a364406c8d6e814f36241ad80471a7e00e414387f32516092411e80a71b21038e255803e801334fc1ab8d81008a0d746c7834f1b0a12241ad8d8b008e510407680e31b22002401c82870fe64a2c11e80a79ade13a420b881280130d746c7834f1b0a122469f83571b0201141ad8d8b01da038c6c89441014e011c01e811d1a220a1c33d823d03d6361c6b7869f07924f5485385fb1aaa2e3c12680091e0103b61ab94411b020d6c6c580471a7e00f4076811d1a220a1c124823d03d6) (ReplayFast.packedGroup 6 0xc2894079856e001a038c07911e2240c4798003120e0a2415d88fd098201c4132890526921c4438e859111fd01e603882650006001c483890509fe01e448188fb0902292c4794071800601c448340798006241c2b188f70ac2240403882bf01d101c648188fd098223e403888f30956460c481407191f20ac4479406d83fa0ff4094405f86ee0de409d80030002101428981b50646024499980d300be422c7a6904700cb38fc10381f50e15017e20a83a703820f5410a807880b70bcc1ad87b0809b051c003800304ca098c28980e7009a016c81e89f503c9016e0a3826301ce09940018513000e018406880ca809b051c13180e704ca000c289800705ee018c026806110810136811903c800f01340a4804d000e01f4132894b00ca2cec02d806d13a9016e003807d04ca252c02d85e3009a0194039821b145a2a0c1a881a900bd016e06c804d800e01f413280710106013400185131296016c00380de80e3020c0268003029601c45194083810601cc026800700fa0994001851312960194000808702a22104071908b08220f1410d8ae1005e45740504087800600040418073009a001c03e82650a26252c2408087139613744e29092810f0134003807d04ca000c289894b00ca0184264821b15ce2dac2558dc4810701cc003807d04ca086c484404d800e01f4132804d00062d7c5b5800700fa019403989c7035a09944a5800316be178c01f80611bfa095c58b404d800e01f4132800304c60132038c0650352001c03e82651296000c10d8a8b15ce022c4af90c5228d01b6264816a80bf12ac04591b680bb1484a04400780ca01c400380e100ba01cc02f89c3012e248a02fc06500e20384211800680bb001c03885ed00ca0174030805f124628ac8768a8080bf0384003806500e20acc0168a2a80bb017c4a58269000e01c4032800313861be449140079672000c5a2807100ca001c24e8a7e800f01b44e0882f1066000c5a2805f00e20194003822514fd001e04e84c10bda06c416886990d221a5c31186c90e2a1d2c1b4922100ba11b425484a324ee12142ae86fd018a001c292831e80db000c5a2805f1296019403881b105c2042c03992c114521f4c1f391b508521a6425486230d9243bc0438b39098202743a583690e8245ba02fc06500e206c4170800301c203bc4178b390982027402f810b00e628a43e991b522de1d444118699010e020c311868f0d921d2c8be8369250618342fd813107da3be202fc06501de2ce404e8071098220bc41980e10bda06c416889c10eca06ec07286b522c6071c34a86990d22017c02e847f08f2128c36c86c922fa01b416992530d5a157c10186f081df0194038826701de00b44e140ef81c201c4039825d00ca00b45898a2b10762d1a070c06500e2000c0a5802d169d03660018b54812f0ac44cf4071807e01c44a58097138e099c032409780e209740018b5f00e628bc4a58b1710760522038c00316be179c032809700e64b0451783e700e22a1a04bc03f138e0194030800316be179c08b4065812e0194132807d000603844a64097929201944a184c1012e099403e81af00062534a4e84ab1231025e032826911e90196001894d00ca036447a8073012d0386158891881b301944a58003129a038407780d9012f025c48640d99292000c06c40e1929625244a084811b3e01f204bc3ef128901964a5806501fa03bc4a48003129a086c49684c31232025c2559349057e1c44070890c81fb01944a5829301df086c07782d7125903be4a48003129a179410d8257123224b449d84c30e6a025c29187150ef203f42b0894681c31c742c8894480cb2524001894d00fa246425582b1085206bc03240df84c601f2026c0e70099036615f894d012e086c49640d387be02441b040a7a1de1c62050c9bd09922c7204bc93d22ba2462032c407036201cc47a405b81ce14fc16a805b01a61f8c0d4857b04c2022c3c589c280b7039c29f82d50fc615ec4c9821b02b61324070404d90860b545af4031a13a10f410b401da5a6014403240038806000400182eb043600742d985f10b62159c5b081910f4204f4233824f238e226c2dd80ef01424c92001c5f1003a006c175821b01b216cc2d8856716c206443d0813d08ce113444d91c7014e344484a8233052e0444688909501020114001886702a6208c085829b14610076000801d017617c400d82ed07b900762f8801b009a0074018805b0ec100c6026801d04d617c400d81a50061016e0138ca8806317c420e8195009a0074135801b09a600c40d588150ada32a427684f7004e095428d82e923ea0a645128da306ea34bc1a18e66809b0bb42f8801b07ba17c48cc80270b3213dc04b81ab0526006c276803104ba0454a3082150426016c2ed82c7028604cc026808105fa08bc1d480df028108be00d81c9086e0b7406b830f07d62ddc5dd822f18050bf608281c914aa29444888b65147d0b7616e8f6085ef266c4a542eb803a0872174c94b255a01f2171c42d1d4904562d0811481db03b43b842dd8292038c4b48be5003a52ec5db425980e6214412c92fe814f2d848e380a68513241c255890281c7038c0a5c151178225c401f814b13ce01cc52b87d31582022c17141518296098c4f3414b82962f045a28971035a00fc12b826516fa3024279852301e650045fc414b8296)) (q (ReplayFast.packedGroup 6 0x7a402780070006037c28d85d304a60a3409b80a311d604e4004828709ee134c51892ad066622fa06fc2110436008c0278003000e040c10980050a7e037c10785130145037e001819508324bf487381cc80ef084c108876f0f760a0c20c83ba809f001429f81d2804701d40f984410862086c1ab81030006001c002853f000214441d1917b007a00246ff833301c50016011807700060b3c03b821d01be013c3c183bd08d6001400081c881bf013c3c18077043a084c0018023009e09fc34240d3800241145a18f24815700047ef82071c1d01de1768023809e001405580d301be0d5c00080390106026c9a1818d00ee0c4c01140df843a0d5c0278005000215542ab854f04be026c0f780070072028a069c04f03220014000819d01a60994134800705520adc0c5896481a7001402780ab049609940008873043a097c2aa85570a9e001c38481ef047e425c1038fc6815700043e880ab01a6001400080391022001c1028243103d02ae1ab80aa81a7000406f9441000902ae00087d0809f000c02740a98666289203fc00108d6370a024c0070002011401e824b0666034c024828701ca092411e80ad0e12107c7e382071c19013e03f80ab009e0014000807304ba001c0c382cf007a092c19980d3050e092405480e5849609241ab8d111e924f5451840498002510402487d081a7000401c81250fa101fe055804f00e601fa055c04f000a02ac00180d301ca01844b182b1131903964ec82b11401034e00280ab066a013c06940e18002510406fc3570fa101fe03f8006815702ac022804f0002000c45e886f033a040c14883d08157000c06f804f01560a4c00280e101ca000496f40e5859200040e482770edd038607080e513122f7c1808c3681cb12ac5f189231319038661084ab1845037e02780de8157013c05580df866a0a4c00280d381a601844ec802d13dd034e4b1800301a6460c26089788157037c00082bd0156164c070804f00060b2c322841b09d9038606f804f015603a407283150006144c16180e081d3091c3b740e581be00041ab82bc81c305245e9897f0d6a304206fc0ab078a0eb41d58415082e07fa055c04f043a0014000846b0006037c38f80810072038407283a50a2652340a48bd3015625fa072c811000209c2070c0050002013c10e846b01be1c7c01c8003066a034c41a8003074a144c15180d881bf000c000835706a6151470183a5075a0eac95980d9027e0dec97e40d993e601844bf40d3895605b4030898c81a306d420287e0815b00040a28e15040e3fd203fc2ab056a2922027c2ed000a086c03f8083009d01fe0688319000e0bb403f807d014501fe1768001000a086c0cf807f0fa2034418c825705e20bbc0b9823502ce439406981e306a6107c2d5813f0159034e010865c81a30bb417780050002086c0648019033e1f4420887ea8193086c17682ef00b6013c0b8819e809f000492a835701350016001814b01c600040028dc11ab2353c22a846f08861bf485380c5043a082c51a8eb325ce075c15b804f1b4e09340c3804500e60b2413585f50a5a079c19f846a818b0bb403c8044800b031406482ed114e229401f800302961794071800100f2086c12b8263007a3dcc65e8f1b000e2bfc5bd89e5011a11bc22184c301e617fc00286f1090e07847cc851303e21edc8bd40c992de000c0a580e3007e2efc158875117d9031600180e304ca087410580072992031416480e103960324068803901b208fc06f40c984ca001c0e58003059e097c000823d0492034c06482a71f1903861328003043a082ca6480c5059e038c0008ee51eaa03241538da881bf000406f9301061203247b340d9843a000406c80df0426088484980c91f19037e00088610192096a06cc0011b8a15142a9854d03cd034e164821d00023f9484993010f664f54430868b02d2085431f40d1800234d47698e6d01930874105846f266103160008191007a01140718f1b1ee6110c2da92d2815b05240bf897e8143000c1e18512813721bc17c833310ee00f47da81f71e6d025e00182ce80470bc41778023000d021e4c1831b05b1020e1768083003204e40d9887a8107086c1318d110766001c12b826500020b843bc85f70106021c1ab80a3043e033411882db05ca13c4a06828f10de05540ad82a513aa04ac08787e305ee026c0c140878a26071410d82c102f6095c0648b59265d020e132800300db144c130405f85da21ba017c00313fe03dc0178999057601c404581a900be27b404e80ad0c3a18e44218156805f017c00189ff029203dc202806d04ca4d144fe83c513da178c27e802f13a207542b1858d0e6643dc8e1808280db017c00189ff029203dc038840b13ae2cfc15886950d321a4c36c868f0d921c7403689fb0ac21ebc4fe833f007e27dc781836b079e0e7a036c2b10bce10140a4807113da027403689fd087e1ebc4e885c1234645e2036c07113da027419f803f1e06461c1b28081067601b202fc00313fe052407b807107de0fa44cc89fb13da027402f8265067e102c4eb803f1e06179c59f82b1230e1a6404086c905f601b202fc00313fe05241f489fb07de26641f3811b029227f4038800313fe0fa44fd89ed09fa178c04e83ef13320f9c07b840b13ae0ac48c3808116ba07f400382c905ce485c919805f02e9020e10d89b880fb) (ReplayFast.packedGroup 6 0xa52005c1250042002c1118557007200043db80e7003609940068e470d0a00b4014915b059248cc46c402988224262006c00101ce49fc3db80210016153c2ab803904be00a4006402d818614dc3d54029833206541de8108801b05740af8b5d013d002e010853f000a001c075809101ce484405e854f04ca095400581b507ed002e986842f0862454c2f0801b089a012c8d78357019e0874723820b022219e420283490016344c6a18d791ae60bfc2c4807705ea199c0df8d651ada00346b1400b81ee002c2f28059005201c44d0802d134900a607b8a9300c200a448d4059954a268ca1e86be804301ec01080eb0ec10086208807b0006000428984690072087420a802100b2021420b87b7000206840448b5d0f25016603a800707ca53245c08b688043000c20a826b0002087416482cf027200841b080590ba614e429a8253227a4dc202cc1e700b250440c7405984f611dc08e402180060b241678139082e105410e805900424d7c0f3812308d501ee01c80cf000606e428982ed00f61044046804b0cd2476a046c2ed0006000400383e5029602340f68004811b000c5c080f70f2a2afc48e89a309e606b49428257151901ee17680010bee06e401c808507ee01ec908801301131ea43a683db0d1902162088e8080f706e440440778b1211c46a1405f80be098c03d405f80be012403b407f84ba146203dc07300061f5a03bc1252881017e03980030092098c03e80771e920a1c1258249000d0126131805f0092000c039851300ef001c45e805d090250ec52382b917c101d6004821c80df44040b1406b89022992024c35506ae017c01e800f050e01141a9834900e60974024800726ea08f4124864d0d9a01ac71287e722f60564803406b88c2119c28a920909b23ef47e192a51f7d017e039804b036e0d54986842f00be011401e800f06620d4c1a4835700d602fc309406ba0023fe470b81591ff9017e092800300964c3c0398263000e031c45e895b0fe1017618d8d52808f052400180070f02011c1328bb70296277c0d782ad22c645ec25e844a808f011c0048ab6808f104400180070296277c5fb804711520c6c5db82ed22f5011e28980071ea2353c7ac8e5d10820e640a480d906a2515c26489f4807700ec011c00305da008c167807304d500ee01d80030a7e099496080050ef60b3c011833f21ca0d5c15189a715922b0c4908209156d00ee001807d04ca15543c182ce8047094496e82cf0ece08a404a858f0ee1007611e8d76802f06a40d380708023086c00882ed000221cc0d9817100e61edc7a381f10182110412b82308023086c008803901910046041925506ae000c000801125ba0be2008c0070106495401c8357010206cc00082f105da095c02f803702aa01ac6ba87a300a21bbc9db887b11d60a6c34f81ad025600ec8948479021a429c0c481d88013008c004821b003a005c0008e030022000c98040118002218c15e833301a60d4c00082bd10c6011c19980d30692013c00380050a7e0004029930f107e0a6411e80b51dbe37a479d801108c223ba029c2852115011e02780070002218c15e833301a6001423e84f70f9e0d4c0488349008e2e32027c0ab1e09011e0e1823f1e963cfc0068f3a8067009c980401786ae002400e8001106e20440fd8805003a086c004802306ae00cc6d180050a7e09ac00b80a480670d6c01c88110216096400391f5015234bc02a80db1aed00be0008033106d008e00480010fa2002400e80e100120074000802306ae20da011c009003a08141ab8810801300bc0048181000e0d5c00e8047101e005c011829f0436002404b821b000a14fc1358001005e0d5c00e8009000e0604023880f002e29ec01183ad012a1dc42c7801b10ad011e0178009000a14fc10d80a104d6011c108807500060b3c04a80ec808f086c002853f014209ac004802f06ae00740008a7b0046041c2a38027059e21c482e8770805f00bc10982110012086c002853f0006105413f82cf05920eec039827d075d00be00e80050002218403f85450902000c1df92b3029200bc049806109fa262a004c01d0012011c000809a808f0024000835710e500ce102881080470074000846b14f5007610d801d0006531a00ec0030296082c00e803300461ca439d800500023e0c2569087169a36e2011c0050066008c01f85e90e2a48845da40238046000c0a54023806600fc01180048067000c071401d800a00fc10580030822105c071814b003a008e1458006803b000c0a580e3000a00fc2f4895910ea2ed4037809d09822b64910878b16461c4c38c8801010a022431886d90e4a188c039874b13a6014c00e802301ea489c02e876301ba044a011c089010a00043588451194203c40198112803b00047c484910d610026004810b0422082c002821b0bb6097408f8127024a01ec00388eb003a01cc024848104f100760118357006e011c0228287003a3d8c11e8eda808f227c14e82a9242a2e42011c001033a343400e83a103a1002610d800100120ec40ce80030416001429f8001000e013c1d1808d00464b4c32f86a7264202b40a280470a26009438481f3049210c49868286808f001c00080ad028a144c90880470e11013e002853f04d6013c03b83c4809f001429f826b04a61d82011c00107423b6a004c0050a7e040c1ab821b0046))) (q (q (ReplayFast.packedGroup 6 0x240908073059e0b1c16f802d16b5004e0048fd71ad634cc0ac8fde8023001c004807700021e04031823f1b960d241a98e7f02b23a0a004c01106ae0022008c01500260bb4008801589d2002487e80bb2391004600880138012004c07587d9000d004e000800700120dec18d82870fce45ec12483531c4a056419040118002002410e80110096030411c800b048e163c3e085cf087a4d041ee82c900e605943e4826a8023000c16780d1059100260088009004a43940098015002e007c134807c803f009400980110436439400a801727aa007c84e84e9000e00046ba826b0322496c82f81010656211ca64802a802f001c0008049001600e4619849328f638cc12281dd005d00560128017002a13a401881b701f100c601280150bae498400b80110026176c10881eb2565005600b8025000e00046ba80110436004c00a800b007247bc28c8073258e09b422084f1039e480c0d18281043200cc2d6860700a1005e0128011043609ac00b800b0bea00c200bc0130022086c012826b03224394003801509d2496c2a9854d26fe0edc0f78007002e11ac42340518fae120a012c01100120092013c2110fb90096012825d04be001c0008051001600e407385691aea4b1c0e7864d214e0044105801300062d740139381019a01948394051804a097412f8013000e000c289806d010e3d0406640258022086c12f80090049009e7bc8f5b2085009600380130006005c0129441048a21642b481f4804b000c00380130016144c00a40178c0e53242414015802a181c0bb4011800e00040098011004a005c01380c1044e02dc872909d1c6630cca3d8245005f1e6c8234027804a00440038013004e13a405b937f043a0bbc1328b590a26142411d402b850e035c06a8fef06c64022013c31b2315005e00880070026510412281f509d200ac00880070026510412281f50486368c012801721ca286c02b84131101005e0008d750022004ca20802f006e073c32785ff0ca21c1432690a7000e09140fa82431b4620dc0128017049a094c12f802705aa2d6428984b1032e132c10684c3084a420402a896b251100960008d75000e005c009821f037a009403d807f048a02dc872909d00724b1c38481cf0c0e1934716903f20a236747bf90a7017247f40b0873700a201a4047407f80f600940088001002600e4232407b804a004400380b7043a0bbc03d831b27aa4f84440407b800e000400987d924c2020c23240258022001c0099441048a090c01781f509d20094015d09d00fe097c2b480e6804b4aec7504011802601ec008855525662d6405b93d5047600940f84027804e3a92008c00b006e00046ba8007063637fc0228287007a1fb47ba80510482002c0008007063645ec3cd87e7008a03ec303837f0c1e02bc008802b049a202c1328083116901ee00980070016005403cc55500f9009e73291fd1a51005618d8dff03b60112009c02701820e0401c800100f2427428c90e5087611040638013002a01ec0b78d1d016501ee176800b000e4b24073933f22420cac6d18075028101e612f8027001600046ba8039258e0bb403a81cf048e000c167816f2452239c1e090852116411c7d882011c7d00ce326866300f5009e03c80270066144a03dc8370ffe4b3c402403380f20bb4019808509d20a4c29f825f0aa64f543d98101003e01d43ef8da30e160224040807a8113368c0bc408580f2009c959407b807e01d448e8ab529762a9203cc07b05da01d4385807880f70bb403a8079000e01ec0fa919d010a0ccc763408585864aea03dc88500f60ccc95d8dbd1a3101ee95d8dbd291901e61768075000e0b8c01b8079010a092403d8f7e810b001c17180791cca00dc03dc0510ed209ba03ccd290492367203bc2491049016602c828680e301c41218a3080e3053c1434059847a3d8a026c0831d5500b60c9819b0f5a446a015c35b05da16ca00bc02b002e253c4ce401780560874008802d129e005a016c003129e26ea015c00706a203541a88059043a0994016804d043a00ac04183e71d56000c49c83ef121501660018059000a13f4586814b013224e202cc21d04ca000c53b84fd14e900b61a8821d04ca00b4026c04d01ee29b453a85e900f101360d6821d0006001402c9285009a095c574404d843a000c0308099018a2c32016c21d04ca000c49a8937127224c448b8481095624d410e8265126e17a40018939005a1c4c38887250e3a16fc2a0402d89a224d2015c02b005a098c4ce402d80060044016401780e226e44c8801701161e2c4da402d805600b413180c500e201344c8402d80ee00ae001802b000e01ec1328b0f127206b458685e901e6148ca008350805700b40158265161603dc042856306a20044511812d016100ae132802b000a29d2015c5e5005612ac1a88a6d00f3245c24080610232001a015c3510bca00b4042856309fa11240158078810b0a84003402b802213f42f2858b14da1cec38a87390e4a00aa03cc10500f21cfc39d8a1f0e2a1204531402d805a2874042801114d502163b68af3005a287403989b3125e2bb41338aee805b2bbc016876d15e6000c57a8af1125e120453580790116029c531402d800600b457a407b84ae2baa03bc263137501662f485e31619012600380a321ca021a016c3ef06a100a61348048804308ac0e7400da40a) (ReplayFast.packedGroup 5 0x1044a1f803b099a04d2010c01f0046001c013800f06ae155400583bd004210440fc825f286500a63db927f261a012c048852d085e03fc1954027807e007c0128075000e008c1de89a3154a2adc1578ab88047003c3c1801f804a09ac126800f00ea000c0da8029043a0b2413685690ec20f040138023003d00a6004800300ea144c1e08f4c804b01cc007c009012e009400781850495003e04b80250322003c02040258006001c0078097004a00a4015c0090496002c408930f0e5634c2014c009004a092c45e8029256622cc0ef805d00c2120471840298012092c40887d908ce01bc0cc812e804b1d0c021402192ce4f6200fc0091eae35447ac8ee71be23bf48fe848b0cca4492009c3750006144c065400f8012025c007800b002600a44084013812e000c13480090fa6144c4208f1c801f025c007826900bd003e04b800f00061f4c1438009012e000c3e98045006a35d40a2830b00263b6a007c02900121d0c007401da5f222e200bc2ed0016028c12b8d11010608b200ac009065a3d62009c03d015e0112008c0090b06209a004c0110012099403e40098022001c00a801d002e002401c80128013001c004801f007223aa00fc007004a00e4003801f004100960048333005a1234038401d802a001c004801d004a01140098237001635da012c007001200940058f91004a002c003802b005b0024a208333046e3f32012c007001201c446580210666007e03a8456803b0054008801d003e00b4012800100160af2012c01d004a002c3858d94805b004400a801d003e009400580011aea00b4431870b208500b69638001005a034c9b686a9015e195c7c192991bed00b638584571ef1009600580671b45007e0b785a90299007600f800700f2007200fc025000e00248fa80a9003d00962aa800901421d8200ac011002a005c98780248057000400380090fa200ac22b8f90805700247b782371ec900960038009117100860048021048619b2010c00900b1007e00080070012007c41f823d009d007e003800923ea115c9d7401d8012007469740178022000c15382ce802b01e400840138012011412182371a490046003800900220bb400a80a2802300440098039000208ac003800900ee00dc0be8e7d00c62dbc407823f059a3982009c00700020044009800b043a082c00b80091a92034c431804f16ae230a00bc00700020044009800b258e008432a86a7000208ac00380091a92511437783331a9a07d2009c00900ee1e040318b6f101e08fc3cd8dca80230d5c00380090022004c00ac00b1a59004e00880150022456c0058001000e0d24029823f0025005610e800b0096)) (q (ReplayFast.packedGroup 3 0x13412b82728027002407182b71e35003e006826504c6039c009400d800e003c00f8019001a104400480030496002c13a837c801b001c00c801f004a003c00d84110012002c2aa80a31e820ef487d80030296003478b84950fea011a00dc0090006007c007851310823c74202800c80330024010801f004a003c00388111e5e006400d80290fb2119c00e40198042007c012800f0032001a011c7d9058a34b200cc0091022000c0da85130fb20064025875d101100860108783001d008600480030a2621047a6400d80060a54006801904e9007e004800f000e007c0138023001615540108b89101e155c00581b5077a) (ReplayFast.packedGroup 2 0x4001800d04ca0014007800d05e20bb400382630436095c289800b0012008c408400b8016016c3d180a2800b000c00682650a260024003800f001a098c176802b0496095c13287d900ba005400b841100220fcc0028dbf00d5003e001800d04ca003c2028007001a003c17681510026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26508 : (runProg 6 (evenMask 217) (s26508,get4 s26508 0) p26508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h44 h84 h86 h88 h90 h92 h102 h104 h106 h112
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u100 := (R u112 (R u104 (R u102 Z2067 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26508 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4282 u86 86) u103 103),Z7703,(R u1 Z3 1)⟩,⟨Z1086,Z5056,Z1086,Z1086⟩,⟨Z2384,(R (R Z5780 u100 100) u120 120),Z2384,Z2384⟩,⟨Z3321,Z6940,Z3321,Z3321⟩⟩,⟨⟨Z247,Z4530,(R (R Z7843 u44 44) u116 116),Z247⟩,⟨Z1490,(R (R (R Z5332 u86 86) u90 90) u103 103),Z1490,Z1490⟩,⟨Z2664,Z6155,Z2664,Z2664⟩,⟨Z3579,(R Z7102 u44 44),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z551 79),(R Z4746 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5472 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2981,Z6697,Z2981,Z2981⟩,⟨Z3799,(R Z7217 u82 82),Z3799,Z3799⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4888 u72 72) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2131 u106 106),(R Z5630 u103 103),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3194,(R Z6829 u68 68),Z3194,Z3194⟩,⟨(R (R Z4040 u72 72) u120 120),(R Z7384 u83 83),(R (R Z4040 u72 72) u120 120),(R (R Z4040 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4362,Z7732,(R u65 Z26 65)⟩,⟨Z1236,(R Z5095 u106 106),Z1236,Z1236⟩,⟨(R u49 Z2510 49),(R (R Z5835 u103 103) u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3395,Z6990,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4579 u100 100) u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1507,(R Z5361 u86 86),Z1507,Z1507⟩,⟨Z2753,(R Z6285 u83 83),Z2753,Z2753⟩,⟨Z3633,(R Z7132 u44 44),Z3633,Z3633⟩⟩,⟨⟨(R u92 Z603 92),(R (R (R Z4792 u72 72) u86 86) u106 106),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1791,(R (R Z5525 u90 90) u106 106),Z1791,Z1791⟩,⟨(R u63 Z3024 63),(R Z6730 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3854,(R Z7249 u82 82),Z3854,Z3854⟩⟩,⟨⟨(R u79 Z754 79),(R Z4941 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2212 u44 44),(R Z5666 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3216,(R Z6850 u68 68),Z3216,Z3216⟩,⟨Z4080,Z7449,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4420 u90 90),(R Z7759 u44 44),(R u1 Z43 1)⟩,⟨Z1298,(R Z5140 u103 103),Z1298,Z1298⟩,⟨(R u113 Z2534 113),(R Z5991 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,(R Z7031 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z440 65),(R Z4644 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1530,(R (R Z5381 u86 86) u100 100),Z1530,Z1530⟩,⟨(R u63 Z2814 63),Z6531,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,Z7161,Z3670,Z3670⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4816 u72 72) u90 90) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z5548 u90 90) u100 100) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z3092 u44 44),(R (R Z6754 u68 68) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨Z3881,(R Z7279 u82 82),Z3881,Z3881⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4969 u90 90) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2278,(R Z5716 u100 100),Z2278,Z2278⟩,⟨(R u63 Z3238 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩,⟨(R Z4128 u86 86),(R Z7583 u44 44),(R Z4128 u86 86),(R Z4128 u86 86)⟩⟩⟩,⟨⟨⟨Z159,(R Z4476 u100 100),(R Z7791 u116 116),Z159⟩,⟨(R u92 Z1430 92),(R Z5176 u106 106),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u49 Z2551 49),Z6079,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3506,(R Z7055 u83 83),Z3506,Z3506⟩⟩,⟨⟨Z496,Z4706,Z496,Z496⟩,⟨Z1606,(R (R Z5421 u90 90) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2932 49),(R Z6611 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3739,(R (R Z7184 u82 82) u83 83),Z3739,Z3739⟩⟩,⟨⟨Z705,(R (R Z4856 u72 72) u120 120),Z705,Z705⟩,⟨(R u102 Z1975 102),(R Z5586 u90 90),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3127 63),(R Z6784 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4000 u72 72),(R Z7305 u83 83),(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩,⟨⟨Z1027,(R Z5015 u100 100),Z1027,Z1027⟩,⟨(R Z2344 u111 111),(R Z5751 u120 120),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3264,(R Z6906 u82 82),Z3264,Z3264⟩,⟨Z4166,(R Z7626 u44 44),Z4166,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4294 u86 86),(R Z7718 u44 44),(R u1 Z8 1)⟩,⟨Z1096,(R Z5076 u86 86),Z1096,Z1096⟩,⟨(R u102 Z2394 102),(R Z5788 u100 100),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3327,Z6944,Z3327,Z3327⟩⟩,⟨⟨Z259,(R Z4544 u120 120),(R (R Z7847 u44 44) u116 116),Z259⟩,⟨Z1494,(R (R Z5338 u86 86) u90 90),Z1494,Z1494⟩,⟨(R u49 Z2706 49),(R Z6195 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,Z7106,Z3596,Z3596⟩⟩,⟨⟨Z562,(R (R Z4752 u72 72) u86 86),Z562,Z562⟩,⟨(R Z1734 u38 38),(R Z5493 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2990,(R Z6707 u116 116),Z2990,Z2990⟩,⟨Z3816,(R Z7225 u82 82),Z3816,Z3816⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4901 u72 72) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2141,(R Z5640 u120 120),Z2141,Z2141⟩,⟨Z3198,(R (R Z6834 u44 44) u68 68),Z3198,Z3198⟩,⟨(R Z4048 u72 72),(R (R Z7395 u83 83) u116 116),(R Z4048 u72 72),(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4374 u90 90),Z7737,(R u65 Z30 65)⟩,⟨Z1273,(R (R Z5105 u90 90) u100 100),Z1273,Z1273⟩,⟨(R u49 Z2518 49),(R Z5845 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,(R Z6998 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z375 u40 40),(R Z4584 u100 100),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1511,(R (R Z5366 u86 86) u106 106),Z1511,Z1511⟩,⟨Z2764,Z6407,Z2764,Z2764⟩,⟨Z3641,Z7136,Z3641,Z3641⟩⟩,⟨⟨(R Z613 u68 68),(R (R Z4797 u72 72) u86 86),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5532 u90 90) u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u63 Z3037 63),(R Z6738 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3862,(R (R Z7254 u82 82) u116 116),Z3862,Z3862⟩⟩,⟨⟨(R u15 Z760 15),(R Z4946 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2219,(R (R Z5680 u103 103) u106 106),Z2219,Z2219⟩,⟨Z3222,(R Z6855 u68 68),Z3222,Z3222⟩,⟨(R Z4092 u103 103),Z7459,(R Z4092 u103 103),(R Z4092 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4440 u103 103),(R Z7763 u116 116),(R u65 Z68 65)⟩,⟨Z1308,Z5146,Z1308,Z1308⟩,⟨(R u113 Z2538 113),(R (R Z6019 u68 68) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,Z7036,Z3465,Z3465⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4662 u106 106) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5397 u86 86) u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u127 Z2850 127),(R Z6551 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3686,(R Z7165 u44 44),Z3686,Z3686⟩⟩,⟨⟨Z688,(R (R (R Z4823 u72 72) u90 90) u120 120),Z688,Z688⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5561 u90 90) u103 103),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R (R Z6759 u44 44) u68 68) u82 82),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,⟨Z3885,(R (R (R Z7284 u44 44) u82 82) u116 116),Z3885,Z3885⟩⟩,⟨⟨Z881,(R Z4977 u90 90),Z881,Z881⟩,⟨Z2300,(R Z5730 u103 103),Z2300,Z2300⟩,⟨(R u63 Z3247 63),Z6886,(R u63 Z3247 63),(R u63 Z3247 63)⟩,⟨(R Z4136 u90 90),Z7587,(R Z4136 u90 90),(R Z4136 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4502 u120 120),Z7804,(R u1 Z199 1)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5313 u86 86) u90 90),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6095,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3536,(R Z7064 u83 83),Z3536,Z3536⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4726 u120 120),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1630 u24 24),(R Z5433 u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2947 113),Z6627,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3747,(R Z7189 u82 82),Z3747,Z3747⟩⟩,⟨⟨Z711,(R (R (R Z4861 u72 72) u100 100) u106 106),Z711,Z711⟩,⟨(R Z2002 u40 40),(R Z5601 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3152 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R Z4008 u72 72),(R Z7331 u83 83),(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩,⟨⟨Z1064,(R (R Z5029 u103 103) u106 106),Z1064,Z1064⟩,⟨Z2354,(R (R Z5763 u100 100) u103 103),Z2354,Z2354⟩,⟨(R u63 Z3269 63),(R (R Z6912 u44 44) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩,⟨(R Z4180 u120 120),Z7632,(R Z4180 u120 120),(R Z4180 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4310 u86 86),(R Z7723 u44 44),(R u1 Z18 1)⟩,⟨(R u88 Z1158 88),(R (R Z5081 u86 86) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u112 (R u104 Z2491 104) 112),(R (R Z5821 u103 103) u106 106),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3357,(R Z6968 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z272 u38 38),Z4552,Z7851,(R Z272 u38 38)⟩,⟨Z1499,(R (R Z5345 u86 86) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2731 113),(R (R Z6215 u44 44) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3614,(R Z7123 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4758 u72 72) u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u102 Z1757 102),(R Z5510 u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z3013 u90 90),(R Z6716 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3827,(R Z7240 u82 82),Z3827,Z3827⟩⟩,⟨⟨(R u15 Z741 15),Z4906,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2145,(R Z5653 u100 100),Z2145,Z2145⟩,⟨Z3202,(R Z6838 u68 68),Z3202,Z3202⟩,⟨(R Z4060 u86 86),Z7434,(R Z4060 u86 86),(R Z4060 u86 86)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4382 u90 90) u100 100),Z7742,Z35⟩,⟨(R Z1285 u90 90),(R Z5113 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2526 113),Z5855,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,Z7007,Z3434,Z3434⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4588 u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1515,(R Z5371 u86 86),Z1515,Z1515⟩,⟨(R Z2777 u38 38),Z6495,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3649,(R Z7142 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4803 u72 72) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1828,(R Z5537 u90 90),Z1828,Z1828⟩,⟨(R u127 Z3051 127),(R Z6744 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3868,(R Z7261 u82 82),Z3868,Z3868⟩⟩,⟨⟨(R u15 Z766 15),(R Z4952 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2229,Z5696,Z2229,Z2229⟩,⟨Z3227,(R (R Z6871 u68 68) u116 116),Z3227,Z3227⟩,⟨Z4104,(R Z7482 u44 44),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4452,(R Z7767 u116 116),(R u1 Z91 1)⟩,⟨(R u92 Z1370 92),(R Z5151 u100 100),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u49 Z2543 49),(R Z6035 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3491,(R Z7043 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z471,Z4676,Z471,Z471⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5402 u86 86) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6567,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3701,Z7169,Z3701,Z3701⟩⟩,⟨⟨Z692,(R Z4832 u72 72),Z692,Z692⟩,⟨(R u102 Z1960 102),(R (R Z5566 u90 90) u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3109,(R (R Z6763 u68 68) u82 82),Z3109,Z3109⟩,⟨(R Z3976 u72 72),(R Z7288 u82 82),(R Z3976 u72 72),(R Z3976 u72 72)⟩⟩,⟨⟨(R Z888 u20 20),(R Z4999 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2327,(R (R Z5735 u106 106) u120 120),Z2327,Z2327⟩,⟨(R u127 Z3252 127),Z6895,(R u127 Z3252 127),(R u127 Z3252 127)⟩,⟨Z4146,Z7596,Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4510,(R Z7833 u44 44),(R u65 Z221 65)⟩,⟨Z1464,(R (R Z5320 u86 86) u106 106),Z1464,Z1464⟩,⟨(R u49 Z2610 49),Z6119,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,Z7071,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z513 15),(R Z4733 u72 72),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R Z5451 u120 120),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u113 Z2956 113),Z6667,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3765,(R Z7194 u82 82),Z3765,Z3765⟩⟩,⟨⟨Z718,(R (R Z4867 u72 72) u100 100),Z718,Z718⟩,⟨Z2105,(R (R Z5609 u100 100) u103 103),Z2105,Z2105⟩,⟨(R u127 Z3163 127),(R Z6808 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨(R (R Z4020 u72 72) u103 103),(R (R Z7350 u83 83) u116 116),(R (R Z4020 u72 72) u103 103),(R (R Z4020 u72 72) u103 103)⟩⟩,⟨⟨(R Z1072 u86 86),(R (R Z5039 u106 106) u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z5768 u100 100) u106 106),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6916 u82 82),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩,⟨(R Z4254 u86 86),Z7693,(R Z4254 u86 86),(R Z4254 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4340 u103 103),(R Z7727 u116 116),(R u65 Z22 65)⟩,⟨(R Z1181 u83 83),(R Z5087 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u112 Z2499 112),(R Z5826 u103 103),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3380,Z6986,Z3380,Z3380⟩⟩,⟨⟨Z300,(R Z4568 u100 100),Z300,Z300⟩,⟨Z1503,(R Z5352 u86 86),Z1503,Z1503⟩,⟨(R u113 Z2739 113),(R Z6231 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3618,Z7127,Z3618,Z3618⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R (R Z4785 u72 72) u86 86) u90 90),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1786,(R Z5519 u90 90),Z1786,Z1786⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6722 u68 68),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3831,(R (R Z7245 u82 82) u116 116),Z3831,Z3831⟩⟩,⟨⟨(R u79 Z747 79),(R Z4918 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2155,(R Z5660 u120 120),Z2155,Z2155⟩,⟨Z3210,(R (R Z6845 u68 68) u116 116),Z3210,Z3210⟩,⟨Z4072,Z7442,Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4402 u90 90),Z7755,(R u1 Z39 1)⟩,⟨Z1294,Z5127,Z1294,Z1294⟩,⟨(R u113 Z2530 113),(R Z5955 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R Z7027 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z424 1),(R Z4632 u103 103),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1519,(R (R Z5376 u86 86) u100 100),Z1519,Z1519⟩,⟨(R u102 Z2796 102),Z6519,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3663,Z7151,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z647 79),(R Z4812 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R (R Z5543 u90 90) u100 100) u103 103),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z3062 127),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3876,(R Z7266 u82 82),Z3876,Z3876⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4963 u120 120),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z2240 u111 111),(R Z5711 u100 100),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 Z3233 63),(R (R Z6876 u44 44) u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩,⟨Z4116,Z7488,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4466,Z7783,(R u65 Z129 65)⟩,⟨(R u92 Z1426 92),(R (R Z5165 u103 103) u106 106),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u49 Z2547 49),Z6059,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,(R Z7049 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z481,Z4692,Z481,Z481⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5410 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2912,Z6587,Z2912,Z2912⟩,⟨Z3719,(R (R Z7173 u82 82) u83 83),Z3719,Z3719⟩⟩,⟨⟨Z697,(R (R Z4849 u72 72) u100 100),Z697,Z697⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5575 u90 90),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z3118 u116 116),(R (R Z6777 u68 68) u83 83),(R Z3118 u116 116),(R Z3118 u116 116)⟩,⟨(R (R Z3988 u72 72) u86 86),(R Z7292 u82 82),(R (R Z3988 u72 72) u86 86),(R (R Z3988 u72 72) u86 86)⟩⟩,⟨⟨(R Z940 u20 20),Z5010,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2340,Z5741,Z2340,Z2340⟩,⟨(R u127 Z3257 127),Z6899,(R u127 Z3257 127),(R u127 Z3257 127)⟩,⟨(R Z4152 u100 100),Z7611,(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4516 u100 100),Z7838,(R u65 Z233 65)⟩,⟨Z1479,(R (R Z5327 u86 86) u90 90),Z1479,Z1479⟩,⟨Z2652,Z6135,Z2652,Z2652⟩,⟨Z3572,Z7096,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z539 79),(R Z4740 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5465 u100 100) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2969,(R Z6683 u44 44),Z2969,Z2969⟩,⟨Z3773,(R (R Z7199 u82 82) u116 116),Z3773,Z3773⟩⟩,⟨⟨Z722,(R (R Z4881 u72 72) u103 103),Z722,Z722⟩,⟨Z2122,(R (R Z5614 u100 100) u120 120),Z2122,Z2122⟩,⟨Z3175,(R Z6814 u68 68),Z3175,Z3175⟩,⟨(R Z4028 u72 72),(R (R Z7357 u44 44) u83 83),(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩,⟨⟨Z1082,Z5046,Z1082,Z1082⟩,⟨(R u112 (R u102 Z2376 102) 112),(R (R Z5773 u100 100) u106 106),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3317,(R Z6930 u83 83),Z3317,Z3317⟩,⟨(R Z4270 u86 86),Z7697,(R Z4270 u86 86),(R Z4270 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4288 u86 86) u106 106),Z7704,(R u1 Z4 1)⟩,⟨Z1093,(R Z5073 u86 86),Z1093,Z1093⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z5781 u100 100),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3324,(R Z6941 u44 44),Z3324,Z3324⟩⟩,⟨⟨Z249,Z4532,(R Z7844 u44 44),Z249⟩,⟨Z1491,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1491,Z1491⟩,⟨(R Z2670 u20 20),(R Z6159 u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3589,Z7103,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4748 u72 72) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1712,(R (R Z5481 u103 103) u106 106),Z1712,Z1712⟩,⟨Z2984,Z6699,Z2984,Z2984⟩,⟨Z3810,(R Z7218 u82 82),Z3810,Z3810⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4891 u72 72) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2133 u106 106),(R (R Z5635 u106 106) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3195,(R Z6830 u68 68),Z3195,Z3195⟩,⟨(R Z4042 u72 72),(R (R Z7390 u44 44) u83 83),(R Z4042 u72 72),(R Z4042 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4366,Z7733,(R u65 Z27 65)⟩,⟨Z1239,(R Z5099 u120 120),Z1239,Z1239⟩,⟨(R u49 Z2511 49),(R Z5837 u103 103),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3397,Z6991,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4580 u100 100) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1508,(R Z5362 u86 86),Z1508,Z1508⟩,⟨Z2755,Z6311,Z2755,Z2755⟩,⟨Z3635,Z7133,Z3635,Z3635⟩⟩,⟨⟨Z604,(R (R Z4793 u72 72) u86 86),Z604,Z604⟩,⟨Z1811,(R (R Z5529 u90 90) u120 120),Z1811,Z1811⟩,⟨(R u63 Z3025 63),(R (R Z6731 u68 68) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3858,(R Z7251 u82 82),Z3858,Z3858⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4942 u86 86) u100 100),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z2214 u44 44),(R (R Z5669 u100 100) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3218,(R (R Z6851 u44 44) u68 68),Z3218,Z3218⟩,⟨(R Z4082 u100 100),(R Z7450 u116 116),(R Z4082 u100 100),(R Z4082 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4422,(R (R Z7760 u44 44) u116 116),(R u1 Z44 1)⟩,⟨Z1305,(R Z5141 u106 106),Z1305,Z1305⟩,⟨(R u113 Z2535 113),(R Z5999 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3462,Z7032,Z3462,Z3462⟩⟩,⟨⟨(R u65 Z441 65),(R Z4648 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1536,(R (R (R Z5390 u86 86) u103 103) u106 106),Z1536,Z1536⟩,⟨(R u63 Z2815 63),Z6535,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3680,Z7162,Z3680,Z3680⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4818 u72 72) u90 90) u103 103),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1896 u38 38),(R (R Z5549 u90 90) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z6755 u68 68) u82 82),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,⟨Z3882,(R Z7281 u82 82),Z3882,Z3882⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4971 u90 90) u103 103),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u112 Z2287 112),(R (R Z5725 u103 103) u106 106),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u63 Z3239 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩,⟨Z4130,Z7584,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4484 u103 103),Z7793,(R Z164 u20 20)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5177 u106 106),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u113 Z2572 113),(R Z6083 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3517,(R Z7057 u83 83),Z3517,Z3517⟩⟩,⟨⟨(R Z506 u90 90),Z4708,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z5424 u90 90) u106 106),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2940 113),Z6615,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3742,(R (R (R Z7185 u82 82) u83 83) u116 116),Z3742,Z3742⟩⟩,⟨⟨Z708,(R Z4857 u72 72),Z708,Z708⟩,⟨Z1989,Z5587,Z1989,Z1989⟩,⟨(R u63 Z3128 63),(R Z6785 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R Z4002 u72 72),(R Z7321 u83 83),(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩,⟨⟨Z1046,(R (R Z5018 u100 100) u120 120),Z1046,Z1046⟩,⟨(R Z2345 u111 111),Z5752,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3265 63),(R Z6907 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩,⟨Z4168,Z7629,Z4168,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4302 u86 86) u120 120),Z7719,(R u1 Z9 1)⟩,⟨Z1129,(R Z5077 u86 86),Z1129,Z1129⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5817 u103 103) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3328,Z6945,Z3328,Z3328⟩⟩,⟨⟨Z261,Z4546,(R Z7848 u44 44),Z261⟩,⟨Z1495,(R (R Z5339 u86 86) u90 90),Z1495,Z1495⟩,⟨(R u49 Z2707 49),(R Z6199 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3598,Z7118,Z3598,Z3598⟩⟩,⟨⟨Z565,(R Z4753 u72 72),Z565,Z565⟩,⟨(R Z1735 u38 38),(R Z5506 u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2992,Z6711,Z2992,Z2992⟩,⟨Z3817,(R Z7226 u82 82),Z3817,Z3817⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4902 u72 72) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2142,Z5641,Z2142,Z2142⟩,⟨Z3199,(R Z6835 u68 68),Z3199,Z3199⟩,⟨Z4050,(R (R Z7396 u83 83) u116 116),Z4050,Z4050⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4377 u90 90),(R Z7738 u116 116),(R u65 Z31 65)⟩,⟨Z1274,(R (R Z5107 u90 90) u103 103),Z1274,Z1274⟩,⟨(R u49 Z2522 49),(R (R Z5850 u106 106) u120 120),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3420,Z6999,Z3420,Z3420⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4585 u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1512,(R Z5367 u86 86),Z1512,Z1512⟩,⟨Z2768,Z6411,Z2768,Z2768⟩,⟨Z3642,Z7139,Z3642,Z3642⟩⟩,⟨⟨Z618,(R (R Z4798 u72 72) u86 86),Z618,Z618⟩,⟨(R Z1817 u103 103),(R (R Z5534 u90 90) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u127 Z3045 127),(R Z6739 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3863,(R Z7255 u82 82),Z3863,Z3863⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4949 u86 86) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2223,(R Z5681 u103 103),Z2223,Z2223⟩,⟨Z3224,(R (R Z6860 u68 68) u116 116),Z3224,Z3224⟩,⟨(R Z4096 u106 106),(R Z7465 u116 116),(R Z4096 u106 106),(R Z4096 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4444 u106 106),Z7764,(R u65 Z70 65)⟩,⟨(R Z1311 u28 28),Z5147,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u113 Z2540 113),(R Z6023 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3467,(R Z7038 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4664 u106 106) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1550 u86 86),(R (R Z5398 u86 86) u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6555,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3688,(R Z7166 u44 44),Z3688,Z3688⟩⟩,⟨⟨Z689,(R (R Z4824 u72 72) u90 90),Z689,Z689⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R (R Z5563 u90 90) u103 103) u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3100,(R (R Z6760 u68 68) u82 82),Z3100,Z3100⟩,⟨Z3886,(R (R Z7285 u44 44) u82 82),Z3886,Z3886⟩⟩,⟨⟨Z882,(R Z4978 u90 90),Z882,Z882⟩,⟨Z2303,(R Z5731 u103 103),Z2303,Z2303⟩,⟨(R u127 Z3248 127),Z6888,(R u127 Z3248 127),(R u127 Z3248 127)⟩,⟨Z4138,Z7588,Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4504 u120 120),(R Z7811 u44 44),(R u1 Z200 1)⟩,⟨(R u92 (R Z1443 u90 90) 92),(R Z5315 u86 86),(R u92 (R Z1443 u90 90) 92),(R u92 (R Z1443 u90 90) 92)⟩,⟨Z2594,Z6099,Z2594,Z2594⟩,⟨Z3538,(R (R Z7065 u83 83) u116 116),Z3538,Z3538⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4728 u120 120),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5442,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2952 113),(R Z6655 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3749,(R Z7191 u82 82),Z3749,Z3749⟩⟩,⟨⟨Z714,(R (R Z4862 u72 72) u100 100),Z714,Z714⟩,⟨Z2084,Z5602,Z2084,Z2084⟩,⟨(R u127 Z3153 127),(R Z6791 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨(R (R Z4010 u72 72) u100 100),(R Z7343 u83 83),(R (R Z4010 u72 72) u100 100),(R (R Z4010 u72 72) u100 100)⟩⟩,⟨⟨Z1065,(R Z5031 u103 103),Z1065,Z1065⟩,⟨Z2355,(R (R (R Z5765 u100 100) u103 103) u120 120),Z2355,Z2355⟩,⟨(R u63 Z3271 63),(R Z6913 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩,⟨Z4182,Z7688,Z4182,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4314 u90 90),(R (R Z7724 u44 44) u116 116),(R u65 Z19 65)⟩,⟨(R u88 Z1159 88),(R Z5082 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u112 (R u104 Z2495 104) 112),(R (R Z5822 u103 103) u106 106),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3359,Z6970,Z3359,Z3359⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4558 u100 100) u103 103),(R Z7852 u116 116),(R u102 Z282 102)⟩,⟨Z1500,(R Z5346 u86 86),Z1500,Z1500⟩,⟨(R u113 Z2732 113),(R Z6219 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3615,Z7124,Z3615,Z3615⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4761 u72 72) u106 106),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5513 u90 90) u103 103),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6718 u68 68),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3828,(R Z7242 u82 82),Z3828,Z3828⟩⟩,⟨⟨(R u79 Z742 79),(R Z4907 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2146,(R Z5655 u103 103),Z2146,Z2146⟩,⟨Z3203,(R Z6842 u68 68),Z3203,Z3203⟩,⟨Z4062,(R Z7439 u44 44),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4383 u90 90) u100 100),(R Z7745 u116 116),(R u1 Z36 1)⟩,⟨(R Z1286 u90 90),(R Z5114 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2527 113),(R Z5860 u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3436,(R Z7022 u44 44),Z3436,Z3436⟩⟩,⟨⟨Z406,(R (R Z4624 u103 103) u106 106),Z406,Z406⟩,⟨Z1516,(R Z5372 u86 86),Z1516,Z1516⟩,⟨(R Z2778 u38 38),Z6499,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3652,Z7144,Z3652,Z3652⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4806 u72 72) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1834,(R (R Z5539 u90 90) u120 120),Z1834,Z1834⟩,⟨(R u127 Z3056 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3873,(R (R Z7262 u82 82) u116 116),Z3873,Z3873⟩⟩,⟨⟨(R u79 Z787 79),Z4954,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2236 u111 111),(R Z5705 u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3228,(R Z6873 u68 68),Z3228,Z3228⟩,⟨(R Z4110 u120 120),(R Z7483 u116 116),(R Z4110 u120 120),(R Z4110 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4458 u120 120),Z7768,(R u1 Z92 1)⟩,⟨(R u92 Z1371 92),(R (R Z5154 u100 100) u120 120),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u49 Z2544 49),(R Z6039 u83 83),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3493,(R Z7044 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z472,(R Z4682 u120 120),Z472,Z472⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5405 u86 86) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6571,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3703,(R Z7170 u116 116),Z3703,Z3703⟩⟩,⟨⟨Z694,(R Z4836 u72 72),Z694,Z694⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R (R Z5569 u90 90) u106 106) u120 120),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u92 Z3110 92),(R (R Z6766 u68 68) u83 83),(R u92 Z3110 92),(R u92 Z3110 92)⟩,⟨(R Z3978 u72 72),(R Z7289 u82 82),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩,⟨⟨Z889,(R Z5002 u100 100),Z889,Z889⟩,⟨Z2328,(R Z5736 u106 106),Z2328,Z2328⟩,⟨(R u127 Z3253 127),(R Z6896 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩,⟨Z4148,(R Z7602 u116 116),Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4512,(R Z7835 u44 44),(R u65 Z225 65)⟩,⟨Z1470,(R (R Z5324 u86 86) u120 120),Z1470,Z1470⟩,⟨(R u113 Z2632 113),Z6125,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3564,(R Z7077 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4735 u72 72) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5452,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2958 113),Z6671,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3767,(R Z7196 u82 82),Z3767,Z3767⟩⟩,⟨⟨Z719,(R (R (R Z4876 u72 72) u103 103) u106 106),Z719,Z719⟩,⟨Z2108,(R (R Z5610 u100 100) u106 106),Z2108,Z2108⟩,⟨(R u127 Z3164 127),(R Z6809 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R (R Z4022 u72 72) u106 106),(R Z7351 u83 83),(R (R Z4022 u72 72) u106 106),(R (R Z4022 u72 72) u106 106)⟩⟩,⟨⟨(R Z1074 u86 86),(R Z5040 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z5769 u100 100) u106 106),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3294 127),(R Z6917 u83 83),(R u127 Z3294 127),(R u127 Z3294 127)⟩,⟨(R (R Z4258 u86 86) u90 90),(R Z7694 u116 116),(R (R Z4258 u86 86) u90 90),(R (R Z4258 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4344 u106 106),Z7729,(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5088 u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u112 (R u104 Z2500 104) 112),(R Z5827 u103 103),(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨Z3392,(R Z6987 u44 44),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z308 15),(R Z4572 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1504,(R (R Z5353 u86 86) u100 100),Z1504,Z1504⟩,⟨(R u113 Z2743 113),(R Z6255 u83 83),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3619,Z7128,Z3619,Z3619⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4788 u72 72) u86 86),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1787,(R Z5521 u90 90),Z1787,Z1787⟩,⟨Z3018,(R (R Z6726 u44 44) u68 68),Z3018,Z3018⟩,⟨Z3832,(R Z7246 u82 82),Z3832,Z3832⟩⟩,⟨⟨(R u79 Z748 79),Z4919,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2156,Z5661,Z2156,Z2156⟩,⟨Z3212,(R Z6846 u68 68),Z3212,Z3212⟩,⟨Z4074,Z7443,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4410 u90 90) u120 120),(R Z7756 u116 116),(R u1 Z40 1)⟩,⟨Z1295,(R Z5128 u100 100),Z1295,Z1295⟩,⟨(R u113 Z2531 113),(R Z5959 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3455,(R (R Z7028 u44 44) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4638 u103 103) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1520,(R (R Z5377 u86 86) u100 100),Z1520,Z1520⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6521 u116 116),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3665,(R Z7158 u44 44),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4813 u72 72) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1871,(R (R (R Z5544 u90 90) u100 100) u106 106),Z1871,Z1871⟩,⟨(R u127 Z3063 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3877,(R (R Z7267 u44 44) u82 82),Z3877,Z3877⟩⟩,⟨⟨Z811,Z4965,Z811,Z811⟩,⟨(R Z2241 u111 111),(R Z5712 u100 100),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3234 63),(R (R Z6877 u44 44) u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩,⟨Z4118,Z7578,Z4118,Z4118⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4468,(R Z7784 u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨(R u92 Z1427 92),(R Z5166 u103 103),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u49 Z2548 49),Z6063,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,(R (R Z7050 u82 82) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z483,(R Z4698 u120 120),Z483,Z483⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5415 u86 86) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2920 49),(R Z6591 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3721,(R (R Z7177 u82 82) u83 83),Z3721,Z3721⟩⟩,⟨⟨Z702,(R (R Z4851 u72 72) u103 103),Z702,Z702⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5578 u90 90) u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3124,(R (R Z6778 u68 68) u83 83),Z3124,Z3124⟩,⟨(R (R Z3994 u72 72) u90 90),(R Z7296 u83 83),(R (R Z3994 u72 72) u90 90),(R (R Z3994 u72 72) u90 90)⟩⟩,⟨⟨(R Z941 u20 20),Z5011,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2341,(R Z5744 u120 120),Z2341,Z2341⟩,⟨(R u127 Z3259 127),Z6900,(R u127 Z3259 127),(R u127 Z3259 127)⟩,⟨(R Z4158 u103 103),(R Z7623 u44 44),(R Z4158 u103 103),(R Z4158 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4522 u103 103),Z7839,(R u65 Z237 65)⟩,⟨Z1480,(R (R Z5328 u86 86) u90 90),Z1480,Z1480⟩,⟨Z2653,Z6139,Z2653,Z2653⟩,⟨Z3574,Z7097,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4741 u72 72) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5466 u100 100) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2971,(R Z6685 u44 44),Z2971,Z2971⟩,⟨Z3774,(R Z7200 u82 82),Z3774,Z3774⟩⟩,⟨⟨Z723,(R (R Z4884 u72 72) u106 106),Z723,Z723⟩,⟨Z2125,(R Z5615 u100 100),Z2125,Z2125⟩,⟨Z3177,(R (R Z6815 u68 68) u116 116),Z3177,Z3177⟩,⟨(R Z4030 u72 72),(R Z7358 u83 83),(R Z4030 u72 72),(R Z4030 u72 72)⟩⟩,⟨⟨Z1083,(R Z5048 u120 120),Z1083,Z1083⟩,⟨(R u112 Z2377 112),(R Z5774 u100 100),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3318,Z6935,Z3318,Z3318⟩,⟨(R Z4272 u86 86),(R Z7700 u44 44),(R Z4272 u86 86),(R Z4272 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4290 u86 86),(R Z7709 u116 116),(R u1 Z5 1)⟩,⟨Z1094,(R (R Z5074 u86 86) u90 90),Z1094,Z1094⟩,⟨(R u112 (R u102 Z2389 102) 112),(R (R Z5786 u100 100) u120 120),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3325,Z6942,Z3325,Z3325⟩⟩,⟨⟨Z250,Z4534,(R Z7845 u44 44),Z250⟩,⟨Z1492,(R (R Z5334 u86 86) u90 90),Z1492,Z1492⟩,⟨(R Z2671 u20 20),Z6163,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3591,(R Z7104 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z556 79),(R Z4749 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1726,(R (R Z5491 u106 106) u120 120),Z1726,Z1726⟩,⟨Z2986,(R Z6703 u116 116),Z2986,Z2986⟩,⟨Z3813,(R (R Z7222 u44 44) u82 82),Z3813,Z3813⟩⟩,⟨⟨(R u15 Z731 15),(R Z4892 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2134 u106 106),(R Z5636 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3196,(R Z6831 u68 68),Z3196,Z3196⟩,⟨(R Z4044 u72 72),(R (R Z7391 u44 44) u83 83),(R Z4044 u72 72),(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4370 u90 90),Z7735,(R u65 Z28 65)⟩,⟨Z1241,(R Z5103 u90 90),Z1241,Z1241⟩,⟨(R u49 Z2514 49),(R (R Z5840 u106 106) u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3399,Z6992,Z3399,Z3399⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4581 u100 100),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1509,(R (R Z5363 u86 86) u100 100),Z1509,Z1509⟩,⟨Z2757,Z6335,Z2757,Z2757⟩,⟨Z3637,(R Z7134 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4794 u72 72) u86 86),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5530 u90 90),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u63 Z3030 63),(R Z6735 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3860,(R (R Z7252 u44 44) u82 82),Z3860,Z3860⟩⟩,⟨⟨Z758,(R (R Z4944 u86 86) u103 103),Z758,Z758⟩,⟨Z2217,(R Z5670 u100 100),Z2217,Z2217⟩,⟨Z3220,(R Z6852 u68 68),Z3220,Z3220⟩,⟨(R Z4084 u100 100),Z7451,(R Z4084 u100 100),(R Z4084 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4424,(R Z7761 u44 44),(R u1 Z45 1)⟩,⟨Z1306,Z5142,Z1306,Z1306⟩,⟨(R u113 Z2536 113),(R (R Z6011 u44 44) u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3463,Z7033,Z3463,Z3463⟩⟩,⟨⟨(R u65 Z446 65),(R Z4652 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1542,(R (R Z5392 u86 86) u103 103),Z1542,Z1542⟩,⟨(R u63 Z2826 63),Z6539,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3683,(R Z7163 u44 44),Z3683,Z3683⟩⟩,⟨⟨Z669,(R (R (R Z4819 u72 72) u90 90) u106 106),Z669,Z669⟩,⟨Z1897,(R (R Z5550 u90 90) u100 100),Z1897,Z1897⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z6756 u68 68) u82 82),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,⟨Z3883,(R Z7282 u82 82),Z3883,Z3883⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4972 u90 90) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z5726 u103 103),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u63 Z3241 63),(R Z6883 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩,⟨Z4132,(R Z7585 u116 116),Z4132,Z4132⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4488 u106 106),(R Z7794 u116 116),(R Z165 u20 20)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5191 u120 120),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u113 Z2573 113),Z6087,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3519,(R Z7058 u83 83),Z3519,Z3519⟩⟩,⟨⟨(R Z507 u106 106),(R Z4722 u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5429 u90 90),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2943 113),(R Z6619 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3745,(R (R Z7186 u82 82) u83 83),Z3745,Z3745⟩⟩,⟨⟨Z709,(R Z4858 u72 72),Z709,Z709⟩,⟨(R Z1999 u40 40),(R Z5598 u100 100),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z3140 63),(R Z6787 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z4004 u72 72),(R (R Z7327 u44 44) u83 83),(R Z4004 u72 72),(R Z4004 u72 72)⟩⟩,⟨⟨Z1048,(R Z5019 u100 100),Z1048,Z1048⟩,⟨(R Z2347 u111 111),(R (R (R Z5761 u100 100) u103 103) u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3266 63),(R Z6908 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩,⟨Z4172,(R Z7630 u116 116),Z4172,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4306 u86 86),(R Z7720 u116 116),(R u1 Z12 1)⟩,⟨(R Z1153 u24 24),(R (R Z5078 u86 86) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5818 u103 103) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3351,Z6960,Z3351,Z3351⟩⟩,⟨⟨(R Z269 u38 38),Z4548,(R Z7849 u116 116),(R Z269 u38 38)⟩,⟨Z1496,(R (R Z5342 u86 86) u100 100),Z1496,Z1496⟩,⟨(R u49 Z2719 49),(R Z6203 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3602,Z7120,Z3602,Z3602⟩⟩,⟨⟨Z567,(R (R Z4754 u72 72) u90 90),Z567,Z567⟩,⟨Z1736,(R Z5507 u120 120),Z1736,Z1736⟩,⟨Z3002,(R Z6713 u68 68),Z3002,Z3002⟩,⟨Z3823,(R Z7238 u82 82),Z3823,Z3823⟩⟩,⟨⟨(R u15 Z737 15),(R Z4903 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2143,Z5645,Z2143,Z2143⟩,⟨Z3200,(R (R Z6836 u68 68) u116 116),Z3200,Z3200⟩,⟨Z4052,(R Z7397 u83 83),Z4052,Z4052⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4379 u90 90),Z7739,(R u65 Z32 65)⟩,⟨(R Z1282 u90 90),(R (R Z5108 u90 90) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2524 49),(R (R Z5851 u106 106) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,Z7000,Z3432,Z3432⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4586 u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1513,(R Z5368 u86 86),Z1513,Z1513⟩,⟨(R Z2774 u38 38),(R Z6431 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3644,(R Z7140 u44 44),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4799 u72 72) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1821,(R (R Z5535 u90 90) u106 106),Z1821,Z1821⟩,⟨(R u127 Z3049 127),(R Z6742 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3864,(R Z7256 u82 82),Z3864,Z3864⟩⟩,⟨⟨(R u15 Z763 15),(R Z4950 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2224,(R Z5685 u103 103),Z2224,Z2224⟩,⟨Z3225,(R (R Z6869 u44 44) u68 68),Z3225,Z3225⟩,⟨Z4098,(R (R Z7480 u44 44) u116 116),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4446,Z7765,(R (R Z87 u68 68) u82 82)⟩,⟨Z1341,(R (R Z5149 u100 100) u103 103),Z1341,Z1341⟩,⟨Z2541,(R Z6027 u68 68),Z2541,Z2541⟩,⟨Z3488,(R Z7040 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z452 65),(R Z4668 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R (R Z5400 u86 86) u106 106) u120 120),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2870,(R Z6559 u116 116),Z2870,Z2870⟩,⟨Z3697,(R Z7167 u116 116),Z3697,Z3697⟩⟩,⟨⟨Z690,(R (R Z4825 u72 72) u90 90),Z690,Z690⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5564 u90 90) u103 103),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u92 Z3101 92),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u92 Z3101 92),(R u92 Z3101 92)⟩,⟨(R Z3935 u100 100),(R (R Z7286 u44 44) u82 82),(R Z3935 u100 100),(R Z3935 u100 100)⟩⟩,⟨⟨(R Z886 u20 20),(R Z4981 u100 100),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2304,(R Z5732 u106 106),Z2304,Z2304⟩,⟨(R u127 Z3249 127),Z6890,(R u127 Z3249 127),(R u127 Z3249 127)⟩,⟨Z4142,(R Z7592 u44 44),Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4506,Z7814,(R u1 Z201 1)⟩,⟨Z1447,(R (R Z5317 u86 86) u100 100),Z1447,Z1447⟩,⟨(R u49 Z2597 49),(R Z6103 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3539,(R Z7066 u83 83),Z3539,Z3539⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4730,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u92 (R u88 Z1643 88) 92),Z5443,(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u113 Z2953 113),Z6659,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3756,(R Z7192 u82 82),Z3756,Z3756⟩⟩,⟨⟨Z715,(R (R (R Z4865 u72 72) u100 100) u120 120),Z715,Z715⟩,⟨Z2099,(R Z5605 u120 120),Z2099,Z2099⟩,⟨(R u127 Z3154 127),(R Z6792 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨(R (R Z4012 u72 72) u100 100),(R Z7344 u83 83),(R (R Z4012 u72 72) u100 100),(R (R Z4012 u72 72) u100 100)⟩⟩,⟨⟨(R Z1070 u86 86),(R (R Z5033 u103 103) u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2358,(R (R Z5766 u100 100) u103 103),Z2358,Z2358⟩,⟨(R u63 Z3273 63),(R (R Z6914 u82 82) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩,⟨Z4184,Z7691,Z4184,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4318,(R Z7725 u44 44),(R u65 Z20 65)⟩,⟨(R u88 Z1165 88),(R (R Z5085 u86 86) u120 120),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u112 (R u104 Z2497 104) 112),(R Z5823 u103 103),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3372,Z6982,Z3372,Z3372⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4560 u100 100) u103 103),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1501,(R (R Z5349 u86 86) u120 120),Z1501,Z1501⟩,⟨(R u113 Z2733 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3616,(R Z7125 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4767 u72 72),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1765,(R (R Z5514 u90 90) u106 106),Z1765,Z1765⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6720 u68 68),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3829,(R (R Z7243 u44 44) u82 82),Z3829,Z3829⟩⟩,⟨⟨(R u79 Z743 79),Z4910,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2153,(R Z5656 u106 106),Z2153,Z2153⟩,⟨Z3208,(R (R Z6843 u44 44) u68 68),Z3208,Z3208⟩,⟨(R Z4066 u90 90),Z7440,(R Z4066 u90 90),(R Z4066 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4384 u90 90) u100 100),Z7747,(R u1 Z37 1)⟩,⟨Z1287,(R Z5117 u100 100),Z1287,Z1287⟩,⟨(R u113 Z2528 113),(R Z5866 u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3437,Z7023,Z3437,Z3437⟩⟩,⟨⟨(R u1 Z414 1),(R Z4626 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1517,(R (R (R Z5374 u86 86) u100 100) u103 103),Z1517,Z1517⟩,⟨(R Z2779 u38 38),Z6511,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3654,Z7146,Z3654,Z3654⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4810 u72 72) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5540 u90 90),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u127 Z3057 127),(R Z6746 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3874,(R Z7263 u82 82),Z3874,Z3874⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4958 u103 103),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z2237 u111 111),(R (R Z5709 u100 100) u103 103),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3229,(R (R Z6874 u44 44) u68 68),Z3229,Z3229⟩,⟨(R Z4112 u120 120),(R Z7486 u116 116),(R Z4112 u120 120),(R Z4112 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4460 u120 120),(R Z7773 u116 116),(R u1 Z104 1)⟩,⟨(R Z1393 u83 83),(R Z5155 u100 100),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u49 Z2545 49),Z6043,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3495,(R Z7047 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z475,(R Z4684 u120 120),Z475,Z475⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5406 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6579,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3716,(R Z7171 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z695,(R (R Z4839 u72 72) u100 100),Z695,Z695⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5571 u90 90) u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u92 Z3113 92),(R (R Z6768 u68 68) u83 83),(R u92 Z3113 92),(R u92 Z3113 92)⟩,⟨(R Z3980 u72 72),(R (R Z7290 u82 82) u116 116),(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩,⟨⟨(R Z938 u20 20),(R Z5005 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2338,(R Z5737 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3254 127),Z6897,(R u127 Z3254 127),(R u127 Z3254 127)⟩,⟨(R Z4149 u100 100),Z7604,(R Z4149 u100 100),(R Z4149 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4513 u100 100),(R Z7836 u44 44),(R u65 Z226 65)⟩,⟨Z1471,(R Z5325 u86 86),Z1471,Z1471⟩,⟨(R u113 Z2634 113),Z6127,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3566,Z7078,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4737 u72 72) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5453,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2961,(R Z6675 u44 44),Z2961,Z2961⟩,⟨Z3769,(R (R Z7197 u44 44) u82 82),Z3769,Z3769⟩⟩,⟨⟨Z720,(R (R Z4877 u72 72) u103 103),Z720,Z720⟩,⟨Z2109,(R Z5611 u100 100),Z2109,Z2109⟩,⟨(R u127 Z3165 127),(R Z6812 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨(R (R Z4024 u72 72) u106 106),(R Z7352 u83 83),(R (R Z4024 u72 72) u106 106),(R (R Z4024 u72 72) u106 106)⟩⟩,⟨⟨Z1075,(R Z5041 u106 106),Z1075,Z1075⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R (R Z5771 u100 100) u106 106) u120 120),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z6921 u83 83),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩,⟨(R Z4262 u86 86),Z7695,(R Z4262 u86 86),(R Z4262 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4350,(R Z7730 u116 116),(R u65 Z24 65)⟩,⟨(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),Z5090,(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z5830 u103 103),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3393,Z6988,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4577 u100 100) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1505,(R (R Z5356 u86 86) u106 106),Z1505,Z1505⟩,⟨(R u113 Z2744 113),(R Z6263 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3620,Z7129,Z3620,Z3620⟩⟩,⟨⟨Z595,(R (R (R Z4789 u72 72) u86 86) u100 100),Z595,Z595⟩,⟨Z1788,(R (R Z5522 u90 90) u100 100),Z1788,Z1788⟩,⟨(R u63 Z3019 63),(R (R Z6728 u68 68) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3847,(R Z7247 u82 82),Z3847,Z3847⟩⟩,⟨⟨(R u79 Z749 79),(R Z4937 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2189,Z5662,Z2189,Z2189⟩,⟨Z3214,(R Z6847 u68 68),Z3214,Z3214⟩,⟨Z4076,Z7444,Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4412 u90 90) u120 120),Z7757,(R u1 Z41 1)⟩,⟨Z1296,Z5137,Z1296,Z1296⟩,⟨(R u113 Z2532 113),(R (R Z5963 u68 68) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,(R Z7029 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4640 u103 103) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1525,(R (R (R Z5379 u86 86) u100 100) u120 120),Z1525,Z1525⟩,⟨Z2806,Z6525,Z2806,Z2806⟩,⟨Z3666,Z7159,Z3666,Z3666⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4814 u72 72) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1892 u38 38),(R (R Z5545 u90 90) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3068,(R (R Z6751 u68 68) u82 82),Z3068,Z3068⟩,⟨Z3879,(R Z7271 u82 82),Z3879,Z3879⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4967 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u112 Z2274 112),(R (R Z5714 u100 100) u120 120),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3235 63),(R (R Z6878 u68 68) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩,⟨Z4120,Z7580,Z4120,Z4120⟩⟩⟩,⟨⟨⟨Z146,Z4470,(R (R Z7788 u44 44) u116 116),Z146⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5167 u103 103),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u49 Z2549 49),Z6067,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3503,(R Z7051 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z484,(R Z4700 u120 120),Z484,Z484⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5416 u86 86) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2921 49),Z6595,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3722,(R (R Z7178 u82 82) u83 83),Z3722,Z3722⟩⟩,⟨⟨Z703,(R (R Z4852 u72 72) u106 106),Z703,Z703⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5584 u90 90) u120 120),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z3125 63),(R Z6782 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨(R (R Z3996 u72 72) u90 90),(R Z7297 u83 83),(R (R Z3996 u72 72) u90 90),(R (R Z3996 u72 72) u90 90)⟩⟩,⟨⟨Z943,(R (R Z5013 u100 100) u103 103),Z943,Z943⟩,⟨(R Z2342 u111 111),Z5745,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3261 127),(R (R Z6901 u82 82) u83 83),(R u127 Z3261 127),(R u127 Z3261 127)⟩,⟨(R Z4160 u103 103),(R (R Z7624 u44 44) u116 116),(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4524 u103 103),(R Z7841 u116 116),(R u65 Z238 65)⟩,⟨Z1481,(R (R Z5329 u86 86) u90 90),Z1481,Z1481⟩,⟨Z2655,Z6147,Z2655,Z2655⟩,⟨Z3575,Z7098,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4743 u72 72) u103 103),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5470 u100 100) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2977,(R Z6691 u116 116),Z2977,Z2977⟩,⟨Z3793,(R Z7201 u82 82),Z3793,Z3793⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4886 u72 72) u106 106) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2128,(R Z5616 u100 100),Z2128,Z2128⟩,⟨Z3185,(R Z6816 u68 68),Z3185,Z3185⟩,⟨(R Z4032 u72 72),(R Z7360 u83 83),(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩,⟨⟨Z1084,(R Z5054 u120 120),Z1084,Z1084⟩,⟨(R u112 Z2378 112),(R (R Z5776 u100 100) u120 120),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3319,Z6936,Z3319,Z3319⟩,⟨(R (R Z4274 u86 86) u100 100),Z7701,(R (R Z4274 u86 86) u100 100),(R (R Z4274 u86 86) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4292 u86 86),Z7711,(R u1 Z6 1)⟩,⟨Z1095,(R Z5075 u86 86),Z1095,Z1095⟩,⟨(R u112 Z2390 112),(R (R Z5787 u100 100) u120 120),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3326,(R Z6943 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z258,(R Z4542 u120 120),(R (R Z7846 u44 44) u116 116),Z258⟩,⟨Z1493,(R (R (R Z5337 u86 86) u90 90) u120 120),Z1493,Z1493⟩,⟨Z2700,(R (R Z6171 u82 82) u83 83),Z2700,Z2700⟩,⟨Z3593,Z7105,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z557 79),(R Z4750 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1727,(R Z5492 u106 106),Z1727,Z1727⟩,⟨Z2987,(R Z6705 u116 116),Z2987,Z2987⟩,⟨Z3814,(R (R Z7224 u82 82) u116 116),Z3814,Z3814⟩⟩,⟨⟨(R u15 Z732 15),(R Z4896 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2135,(R Z5637 u106 106),Z2135,Z2135⟩,⟨Z3197,(R Z6833 u68 68),Z3197,Z3197⟩,⟨(R Z4046 u72 72),(R Z7394 u83 83),(R Z4046 u72 72),(R Z4046 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4372 u90 90),(R Z7736 u44 44),(R u65 Z29 65)⟩,⟨Z1260,(R Z5104 u90 90),Z1260,Z1260⟩,⟨(R u49 Z2515 49),(R (R Z5844 u106 106) u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,(R Z6996 u44 44),Z3412,Z3412⟩⟩,⟨⟨Z354,(R Z4583 u100 100),Z354,Z354⟩,⟨Z1510,(R (R Z5365 u86 86) u103 103),Z1510,Z1510⟩,⟨Z2762,Z6347,Z2762,Z2762⟩,⟨Z3639,Z7135,Z3639,Z3639⟩⟩,⟨⟨(R u92 Z610 92),(R (R (R Z4796 u72 72) u86 86) u120 120),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5531 u90 90),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u63 Z3031 63),(R Z6737 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3861,(R Z7253 u82 82),Z3861,Z3861⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4945 u86 86) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2218,(R Z5671 u100 100),Z2218,Z2218⟩,⟨Z3221,(R Z6854 u68 68),Z3221,Z3221⟩,⟨(R Z4090 u103 103),(R Z7458 u116 116),(R Z4090 u103 103),(R Z4090 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4432 u100 100),(R Z7762 u44 44),(R u65 Z66 65)⟩,⟨Z1307,(R Z5145 u120 120),Z1307,Z1307⟩,⟨(R u113 Z2537 113),(R Z6015 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3464,(R Z7034 u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u65 Z447 65),(R Z4656 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5394 u86 86) u103 103) u120 120),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u127 Z2847 127),Z6547,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3684,(R (R Z7164 u44 44) u116 116),Z3684,Z3684⟩⟩,⟨⟨Z671,(R (R Z4821 u72 72) u90 90),Z671,Z671⟩,⟨(R Z1923 u103 103),(R (R (R Z5559 u90 90) u103 103) u106 106),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z6758 u68 68) u82 82),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,⟨Z3884,(R (R Z7283 u44 44) u82 82),Z3884,Z3884⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4976 u90 90) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2295,(R (R Z5729 u103 103) u120 120),Z2295,Z2295⟩,⟨(R u63 Z3244 63),(R Z6884 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩,⟨(R Z4134 u90 90),Z7586,(R Z4134 u90 90),(R Z4134 u90 90)⟩⟩⟩,⟨⟨⟨Z194,Z4492,(R Z7795 u116 116),Z194⟩,⟨(R u92 Z1439 92),Z5192,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u113 Z2575 113),(R Z6091 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3525,(R (R Z7063 u44 44) u83 83),Z3525,Z3525⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4724 u120 120),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1629 u28 28),(R Z5430 u90 90),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2946 113),Z6623,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3746,(R (R Z7187 u82 82) u83 83),Z3746,Z3746⟩⟩,⟨⟨Z710,(R (R (R Z4860 u72 72) u100 100) u103 103),Z710,Z710⟩,⟨(R Z2001 u40 40),(R Z5600 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3151 127),(R (R Z6788 u44 44) u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R Z4006 u72 72),(R Z7330 u83 83),(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩,⟨⟨Z1063,(R Z5020 u100 100),Z1063,Z1063⟩,⟨Z2348,(R (R Z5762 u100 100) u103 103),Z2348,Z2348⟩,⟨(R u63 Z3268 63),(R Z6911 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩,⟨(R Z4178 u120 120),(R Z7631 u116 116),(R Z4178 u120 120),(R Z4178 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4308 u86 86),Z7722,(R u1 Z15 1)⟩,⟨(R Z1154 u24 24),(R (R Z5080 u86 86) u103 103),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5820 u103 103) u106 106) u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,(R Z6966 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R Z270 u38 38),Z4550,(R Z7850 u116 116),(R Z270 u38 38)⟩,⟨Z1497,(R (R Z5344 u86 86) u103 103),Z1497,Z1497⟩,⟨(R u113 Z2727 113),(R Z6211 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3613,Z7122,Z3613,Z3613⟩⟩,⟨⟨Z576,(R Z4757 u72 72),Z576,Z576⟩,⟨(R Z1737 u38 38),Z5508,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z3012 u106 106),(R (R Z6714 u68 68) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3826,(R Z7239 u82 82),Z3826,Z3826⟩⟩,⟨⟨(R u15 Z739 15),(R Z4905 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2144,(R Z5650 u120 120),Z2144,Z2144⟩,⟨Z3201,(R Z6837 u68 68),Z3201,Z3201⟩,⟨(R Z4058 u86 86),Z7412,(R Z4058 u86 86),(R Z4058 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4381 u90 90) u100 100),Z7740,(R u65 Z34 65)⟩,⟨(R Z1283 u90 90),(R (R Z5112 u90 90) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2525 113),(R Z5852 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3433,(R Z7006 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4587 u100 100),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1514,(R (R Z5370 u86 86) u120 120),Z1514,Z1514⟩,⟨(R Z2776 u38 38),Z6435,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3645,Z7141,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z622 15),(R Z4801 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1822,(R Z5536 u90 90),Z1822,Z1822⟩,⟨(R u127 Z3050 127),(R (R Z6743 u44 44) u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3866,(R (R Z7260 u44 44) u82 82),Z3866,Z3866⟩⟩,⟨⟨(R u15 Z764 15),(R Z4951 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2225,(R (R Z5690 u106 106) u120 120),Z2225,Z2225⟩,⟨Z3226,(R Z6870 u68 68),Z3226,Z3226⟩,⟨Z4100,(R Z7481 u44 44),Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z88,Z4450,(R Z7766 u116 116),Z88⟩,⟨(R Z1364 u28 28),(R (R Z5150 u100 100) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2542 49),Z6031,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,(R Z7042 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z459,(R Z4672 u106 106),Z459,Z459⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5401 u86 86) u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R Z2880 u40 40),Z6563,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3699,Z7168,Z3699,Z3699⟩⟩,⟨⟨Z691,(R (R Z4828 u72 72) u100 100),Z691,Z691⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5565 u90 90) u103 103),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u92 Z3107 92),(R (R Z6762 u68 68) u82 82),(R u92 Z3107 92),(R u92 Z3107 92)⟩,⟨(R Z3974 u72 72),(R (R Z7287 u82 82) u116 116),(R Z3974 u72 72),(R Z3974 u72 72)⟩⟩,⟨⟨(R Z887 u20 20),(R Z4984 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2318,(R Z5733 u106 106),Z2318,Z2318⟩,⟨(R u127 Z3250 127),Z6892,(R u127 Z3250 127),(R u127 Z3250 127)⟩,⟨Z4144,(R Z7594 u116 116),Z4144,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4508,(R Z7816 u116 116),(R u1 Z213 1)⟩,⟨Z1452,(R (R Z5319 u86 86) u103 103),Z1452,Z1452⟩,⟨(R u49 Z2598 49),(R Z6107 u83 83),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3540,(R Z7067 u83 83),Z3540,Z3540⟩⟩,⟨⟨Z512,Z4732,Z512,Z512⟩,⟨(R u92 (R u88 Z1649 88) 92),(R Z5444 u100 100),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u113 Z2955 113),(R Z6663 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3763,(R Z7193 u82 82),Z3763,Z3763⟩⟩,⟨⟨Z716,(R (R Z4866 u72 72) u100 100),Z716,Z716⟩,⟨Z2104,Z5606,Z2104,Z2104⟩,⟨(R u127 Z3162 127),(R Z6807 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R (R Z4018 u72 72) u103 103),(R (R Z7348 u44 44) u83 83),(R (R Z4018 u72 72) u103 103),(R (R Z4018 u72 72) u103 103)⟩⟩,⟨⟨(R Z1071 u86 86),(R Z5034 u103 103),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2367,(R (R Z5767 u100 100) u103 103),Z2367,Z2367⟩,⟨(R u127 Z3291 127),(R Z6915 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩,⟨Z4188,(R Z7692 u44 44),Z4188,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4322,(R Z7726 u44 44),(R u65 Z21 65)⟩,⟨Z1171,(R Z5086 u86 86),Z1171,Z1171⟩,⟨(R u112 (R u104 Z2498 104) 112),(R (R Z5825 u103 103) u120 120),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3378,Z6983,Z3378,Z3378⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z4564 u100 100) u106 106),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1502,(R Z5351 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2738 113),(R Z6227 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3617,Z7126,Z3617,Z3617⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4784 u72 72) u86 86),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1770,(R (R Z5518 u90 90) u120 120),Z1770,Z1770⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6721 u68 68),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3830,(R Z7244 u82 82),Z3830,Z3830⟩⟩,⟨⟨(R u79 Z744 79),(R Z4911 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2154,Z5657,Z2154,Z2154⟩,⟨Z3209,(R Z6844 u68 68),Z3209,Z3209⟩,⟨(R Z4068 u90 90),(R Z7441 u116 116),(R Z4068 u90 90),(R Z4068 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4396 u90 90) u106 106),(R Z7754 u44 44),(R u1 Z38 1)⟩,⟨Z1293,(R Z5120 u106 106),Z1293,Z1293⟩,⟨(R u113 Z2529 113),(R Z5872 u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3439,Z7026,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z415 1),(R Z4628 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1518,(R (R (R Z5375 u86 86) u100 100) u106 106),Z1518,Z1518⟩,⟨(R u102 Z2787 102),(R Z6515 u44 44),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3661,Z7148,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z646 79),(R Z4811 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5541 u90 90),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 Z3061 127),(R Z6747 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3875,(R Z7264 u82 82),Z3875,Z3875⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z4959 u106 106),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R Z2238 u111 111),(R (R Z5710 u100 100) u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3232 63),(R (R (R Z6875 u44 44) u68 68) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩,⟨Z4114,(R Z7487 u116 116),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4464,(R Z7782 u44 44),(R u65 Z127 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5156 u100 100),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u49 Z2546 49),Z6051,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,(R (R Z7048 u44 44) u82 82),Z3496,Z3496⟩⟩,⟨⟨Z478,Z4688,Z478,Z478⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5409 u86 86) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6583 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3718,Z7172,Z3718,Z3718⟩⟩,⟨⟨Z696,(R Z4847 u72 72),Z696,Z696⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5574 u90 90) u120 120),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u92 Z3116 92),(R (R Z6775 u68 68) u83 83),(R u92 Z3116 92),(R u92 Z3116 92)⟩,⟨(R (R Z3986 u72 72) u86 86),(R (R Z7291 u82 82) u116 116),(R (R Z3986 u72 72) u86 86),(R (R Z3986 u72 72) u86 86)⟩⟩,⟨⟨(R Z939 u20 20),(R Z5009 u120 120),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2339,(R Z5740 u120 120),Z2339,Z2339⟩,⟨(R u127 Z3256 127),(R Z6898 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩,⟨(R Z4150 u100 100),(R Z7607 u44 44),(R Z4150 u100 100),(R Z4150 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4514 u100 100),(R Z7837 u116 116),(R u65 Z232 65)⟩,⟨Z1478,(R Z5326 u86 86),Z1478,Z1478⟩,⟨(R (R Z2645 u83 83) u116 116),Z6131,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3569,Z7080,Z3569,Z3569⟩⟩,⟨⟨(R u15 Z531 15),(R Z4739 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2965,(R (R Z6679 u44 44) u116 116),Z2965,Z2965⟩,⟨Z3771,(R Z7198 u82 82),Z3771,Z3771⟩⟩,⟨⟨Z721,(R (R Z4878 u72 72) u103 103),Z721,Z721⟩,⟨Z2121,(R Z5612 u100 100),Z2121,Z2121⟩,⟨(R u127 Z3166 127),(R (R Z6813 u44 44) u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R Z4026 u72 72),(R Z7356 u83 83),(R Z4026 u72 72),(R Z4026 u72 72)⟩⟩,⟨⟨Z1081,(R Z5044 u120 120),Z1081,Z1081⟩,⟨(R (R Z2374 u38 38) u48 48),(R (R Z5772 u100 100) u106 106),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z6927 u44 44) u83 83),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩,⟨(R Z4266 u86 86),Z7696,(R Z4266 u86 86),(R Z4266 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4360 u120 120),(R Z7731 u116 116),(R u65 Z25 65)⟩,⟨Z1235,(R Z5092 u100 100),Z1235,Z1235⟩,⟨(R u49 Z2509 49),(R Z5831 u103 103),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3394,(R Z6989 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4578 u100 100) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1506,(R (R Z5360 u86 86) u120 120),Z1506,Z1506⟩,⟨(R u113 Z2745 113),(R (R Z6275 u44 44) u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3632,Z7131,Z3632,Z3632⟩⟩,⟨⟨(R u92 Z601 92),(R (R (R Z4791 u72 72) u86 86) u103 103),(R u92 Z601 92),(R u92 Z601 92)⟩,⟨Z1789,(R (R Z5524 u90 90) u103 103),Z1789,Z1789⟩,⟨(R u63 Z3023 63),(R Z6729 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3849,(R Z7248 u82 82),Z3849,Z3849⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4938 u86 86) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2211 u44 44),(R (R Z5665 u100 100) u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3215,(R Z6848 u68 68),Z3215,Z3215⟩,⟨Z4078,(R Z7448 u44 44),Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4418 u90 90),Z7758,(R u1 Z42 1)⟩,⟨Z1297,(R Z5138 u100 100),Z1297,Z1297⟩,⟨(R u113 Z2533 113),(R (R Z5967 u68 68) u83 83),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,(R Z7030 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z437 65),(R Z4642 u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1529,(R (R Z5380 u86 86) u100 100),Z1529,Z1529⟩,⟨(R u63 Z2808 63),Z6527,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3668,(R Z7160 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4815 u72 72) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1893 u38 38),(R (R Z5546 u90 90) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3071,(R (R Z6753 u68 68) u82 82),Z3071,Z3071⟩,⟨Z3880,(R (R Z7278 u44 44) u82 82),Z3880,Z3880⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4968 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u112 Z2275 112),(R Z5715 u100 100),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u63 Z3237 63),(R Z6880 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩,⟨(R Z4126 u86 86),Z7582,(R Z4126 u86 86),(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨Z152,(R Z4474 u100 100),(R Z7790 u44 44),Z152⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5175 u106 106) u120 120),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u49 Z2550 49),Z6071,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,(R Z7052 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z486,Z4704,Z486,Z486⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5417 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2927 49),Z6607,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3735,(R (R (R Z7183 u44 44) u82 82) u83 83),Z3735,Z3735⟩⟩,⟨⟨Z704,(R Z4853 u72 72),Z704,Z704⟩,⟨(R u102 Z1970 102),(R (R Z5585 u90 90) u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z3126 63),(R Z6783 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨(R Z3998 u72 72),(R Z7299 u83 83),(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩,⟨⟨Z1025,(R (R Z5014 u100 100) u106 106),Z1025,Z1025⟩,⟨(R Z2343 u111 111),(R Z5750 u120 120),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6902 u82 82),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩,⟨(R Z4164 u106 106),(R Z7625 u44 44),(R Z4164 u106 106),(R Z4164 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4526 u106 106),Z7842,(R u65 Z239 65)⟩,⟨Z1482,(R (R (R Z5330 u86 86) u90 90) u100 100),Z1482,Z1482⟩,⟨Z2658,(R Z6151 u44 44),Z2658,Z2658⟩,⟨Z3578,Z7099,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4744 u72 72) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5471 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2978,Z6695,Z2978,Z2978⟩,⟨Z3794,(R Z7216 u82 82),Z3794,Z3794⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4887 u72 72) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2130 u106 106),(R (R Z5625 u103 103) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3191,(R Z6817 u68 68),Z3191,Z3191⟩,⟨(R (R Z4038 u72 72) u120 120),(R Z7361 u83 83),(R (R Z4038 u72 72) u120 120),(R (R Z4038 u72 72) u120 120)⟩⟩,⟨⟨Z1085,(R Z5055 u120 120),Z1085,Z1085⟩,⟨(R u102 Z2382 102),(R Z5777 u100 100),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3320,Z6937,Z3320,Z3320⟩,⟨(R (R Z4276 u86 86) u100 100),(R Z7702 u116 116),(R (R Z4276 u86 86) u100 100),(R (R Z4276 u86 86) u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26508 ok26508)
