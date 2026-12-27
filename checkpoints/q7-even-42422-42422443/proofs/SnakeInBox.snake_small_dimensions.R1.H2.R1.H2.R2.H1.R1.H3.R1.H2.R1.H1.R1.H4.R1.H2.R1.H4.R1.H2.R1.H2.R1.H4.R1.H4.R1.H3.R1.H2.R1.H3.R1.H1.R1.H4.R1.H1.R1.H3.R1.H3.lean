import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s33478 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 10994736881380117200906) (lf 8855247889082935050268) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605092909203) (lf 122607492759602) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 107758045659172) (lf 7852679251) (lf 7852679251))) (node (node (lf 900799099506311300) (lf 3187075) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 65424767508519) (lf 119859653066816) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357895706) (lf 6567707497755597504520) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528305946681) (lf 16375513130) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12147925139) (lf 15033172035) (lf 12147925139) (lf 12147925139)) (node (lf 516151) (lf 9298122882434240004148) (lf 516151) (lf 516151)) (node (lf 12987084341976450662432) (lf 101158828146700) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105591) (lf 1044936275868319800) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 1117012567442522202) (lf 270351) (lf 270351)) (node (lf 128106595147973) (lf 9150593979034708475980) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196226605860044900) (lf 7231925398996240449556) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473693) (lf 15570141288) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 16174817425) (lf 9298077833243826683932) (lf 16174817425) (lf 16174817425)) (node (lf 7852417045) (lf 122608700555332) (lf 7852417045) (lf 7852417045)) (node (lf 68727597867123) (lf 115454627168292) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887797112474236461060) (lf 112161125400643) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 9076653869361651826838) (lf 123158993305676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 9127149576) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284664) (lf 9002893911361545863218) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429905047) (lf 927840490224205876) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 9150485882748046737466) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 1098979471933243404) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 127556503011396) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826967) (lf 100065222246416) (lf 1826967) (lf 1826967)) (node (lf 99740291233316286277107722) (lf 105013292728332) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621465800) (lf 882786898073387028) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (node (lf 8929061901273685835922) (lf 102266661453876) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587207) (lf 778328) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641205941) (lf 7748461264554416341030) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13892968591) (lf 10469269532) (lf 13892968591) (lf 13892968591)) (node (lf 16711622837) (lf 131956428636256) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 7305793433487435923464) (lf 8389369885) (lf 8389369885)) (node (lf 16846315739) (lf 1098976173398786098) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 927847087293972544) (lf 3959660571) (lf 3959660571)) (node (lf 1026932878448541828) (lf 8265123235300205346880) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852630117) (lf 14093533196) (lf 7852630117) (lf 7852630117)) (node (lf 17248952545) (lf 909835983628353606) (lf 17248952545) (lf 17248952545))) (node (node (lf 15100813457) (lf 7379517363785671557136) (lf 15100813457) (lf 15100813457)) (node (lf 59928551710789) (lf 12819005460) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314408012) (lf 1044916484390453268) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (node (lf 11363716797751741415444) (lf 123157516910646) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 53332287348809) (lf 122609640243282) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130791) (lf 9003056034351061729318) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 12080930868) (lf 10134659219) (lf 10134659219)) (node (lf 1532085) (lf 7527172400960118521908) (lf 1532085) (lf 1532085)) (node (lf 9298167940976811278492) (lf 9127690248) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139105067245789) (lf 909828287046959160) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51129237020685) (lf 1080976073842098252) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486430125394151096454) (lf 9298122893429356281928) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798631) (lf 828743699055018004) (lf 7986798631) (lf 7986798631)) (node (lf 3293449) (lf 134153975529546) (lf 3293449) (lf 3293449))) (node (node (lf 56628540203047) (lf 102265050841116) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 122609640030244) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 11945787428) (lf 16040911055) (lf 16040911055)) (lf 3408193)))) (node (node (node (node (lf 90119) (lf 3195211) (lf 90119) (lf 90119)) (node (lf 11142328850567594819598) (lf 8043645193033766928412) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 14966784056) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7718199347) (lf 1098986069003108388) (lf 7718199347) (lf 7718199347))) (node (node (lf 2885902347) (lf 3416479) (lf 2885902347) (lf 2885902347)) (node (lf 93696104730989123407855638) (lf 138551351017536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 9002677715489687502856) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445950812216) (lf 101167015591986) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 810733704834072708) (lf 16107044931) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564855) (lf 8855446060660679245876) (lf 1564855) (lf 1564855)) (node (lf 1153045214564941984) (lf 134148203511820) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056439) (lf 108864805060676) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 1117015865977405536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127556839325892) (lf 9298276018015710412876) (lf 127556839325892) (lf 127556839325892)) (node (lf 13282196226605860028488) (lf 801722103438393364) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3473695) (lf 1044950569250914386) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 32439150206995) (lf 8265123215508996046876) (lf 32439150206995) (lf 32439150206995)) (node (lf 7852466245) (lf 13288333382) (lf 7852466245) (lf 7852466245)) (node (lf 8389599349) (lf 134148203937828) (lf 8389599349) (lf 8389599349))) (node (node (lf 3154255887) (lf 10939924496) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136309) (lf 119860592590926) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241869853) (lf 7305712368694143107080) (lf 6241869853) (lf 6241869853)) (node (lf 2056315) (lf 9002902918560800620594) (lf 2056315) (lf 2056315))) (node (node (lf 10805747849) (lf 1135006073083625524) (lf 10805747849) (lf 10805747849)) (node (lf 1663171) (lf 8043681241621995257920) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 945863679390810124) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 8117513256112264724548) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830097) (lf 112159850332176) (lf 2214830097) (lf 2214830097)) (node (lf 129207314784459) (lf 1564684) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255283307) (lf 111060607123476) (lf 8255283307) (lf 8255283307)) (lf 3326251))) (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (node (lf 64325255864371) (lf 113261777895476) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151126) (lf 14967079004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1117027414004498612) (lf 882796792335859750) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 18143082815497) (lf 864780749122306076) (lf 18143082815497) (lf 18143082815497)) (node (lf 32439015923739) (lf 138554572243056) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218715) (lf 8117450172732132589576) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 7748515317645549535288) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 1135012670153392192) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 9298239982621621616704) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 884748) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 13288439878) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 7527172381168909221904) (lf 319523) (lf 319523)) (node (lf 59928551710733) (lf 122605479329812) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211051) (lf 9003056024455457079316) (lf 7584211051) (lf 7584211051)) (lf 3211577))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148170901) (lf 105565599039546) (lf 12148170901) (lf 12148170901)) (node (lf 8120967257) (lf 134155384815704) (lf 8120967257) (lf 8120967257)) (node (lf 16577880247) (lf 882806686598234154) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 12885426211) (lf 12013723795) (lf 12013723795)) (node (lf 1581237) (lf 7600977391653600460852) (lf 1581237) (lf 1581237)) (node (lf 778331) (lf 9002956938666584981512) (lf 778331) (lf 778331)) (node (lf 17249050869) (lf 120958627840056) (lf 17249050869) (lf 17249050869))) (node (node (lf 10478164980977407000588) (lf 981897979403911246) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48933166964805) (lf 9298167929425630068808) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 945837291111481364) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 1098989367538319434) (lf 3244301) (lf 3244301))) (node (node (lf 10847144912192639614982) (lf 113260167282716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405532717255) (lf 1004410480183771174) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 97863783039012) (lf 1974385) (lf 1974385)) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 1106053) (lf 1106053)) (node (lf 131403384938639) (lf 7896107269240841109532) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973368901) (lf 1099000916973879352) (lf 5973368901) (lf 5973368901)) (node (lf 16443662515) (lf 1098987168514752548) (lf 16443662515) (lf 16443662515))) (node (node (lf 111061010333835) (lf 3359103) (lf 111061010333835) (lf 111061010333835)) (node (lf 135802102669491) (lf 119860189937736) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 891787497707962376) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554745) (lf 828760195219259442) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237139) (lf 16912449603) (lf 1237139) (lf 1237139)) (node (lf 1441222253865320504) (lf 8265006136212335362102) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 876647) (lf 11945787404) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 111063828348996) (lf 2023663) (lf 2023663))) (node (node (lf 1564833) (lf 1135039058432458864) (lf 1564833) (lf 1564833)) (node (lf 127556839309448) (lf 9150666047623862812768) (lf 127556839309448) (lf 127556839309448)) (node (lf 136905372803301) (lf 828743701202665492) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195173) (lf 9003056058540317540434) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1409359877) (lf 1409359877)) (node (lf 102816619602099) (lf 9298275991627431346204) (lf 102816619602099) (lf 102816619602099)) (node (lf 6241689621) (lf 13556768842) (lf 6241689621) (lf 6241689621)) (node (lf 8121131061) (lf 1099005860212703268) (lf 8121131061) (lf 8121131061))) (node (node (lf 9731956875) (lf 864780748316999696) (lf 9731956875) (lf 9731956875)) (node (lf 11511308769138242404404) (lf 138552290541646) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6510321741) (lf 801715507710803976) (lf 6510321741) (lf 6510321741)) (node (lf 8389615675) (lf 120958225186866) (lf 8389615675) (lf 8389615675))) (node (node (lf 828750302433935496) (lf 1080963977066709046) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 97926681079912863791333380) (lf 9298059838636526469184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 909835981346619404) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 1044942872669519940) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830161) (lf 131951059927056) (lf 6509830161) (lf 6509830161)) (node (lf 120410416439435) (lf 12818513932) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 127553281785876) (lf 16040943819) (lf 16040943819)) (lf 3506479))) (node (node (node (lf 4764803079) (lf 3178857) (lf 4764803079) (lf 4764803079)) (node (lf 31339638464533) (lf 131953475846196) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951430) (lf 884799) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147507) (lf 891803991590617126) (lf 8121147507) (lf 8121147507))) (node (node (lf 1224996691971768328) (lf 963877533110681628) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12550824091) (lf 8265060175009817395246) (lf 12550824091) (lf 12550824091)) (node (lf 139103053766813) (lf 7748524298456525225992) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727732019293) (lf 9002893914660080746552) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698111123) (lf 1117002671837872200) (lf 14698111123) (lf 14698111123)) (node (lf 127007486189767) (lf 8265060189303468556360) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547845) (lf 1098993765584617484) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 8560235114981610897478) (lf 3227907) (lf 3227907))) (node (node (lf 1466531) (lf 9298059812248247402512) (lf 1466531) (lf 1466531)) (node (lf 59929625468941) (lf 122607492284452) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449927727) (lf 97859890659364) (lf 7449927727) (lf 7449927727)) (lf 3359035))) (node (node (node (lf 1188989884648439812) (lf 3539313) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16443187381) (lf 123157785346106) (lf 16443187381) (lf 16443187381)) (node (lf 1794139) (lf 801715503818178568) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 13153894442) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 13423108168) (lf 14161436819) (lf 14161436819)) (node (lf 2072769) (lf 8855355988668131672116) (lf 2072769) (lf 2072769)) (node (lf 1827035) (lf 990866692060708872) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 945857082723811384) (lf 1056891) (lf 1056891))) (node (node (lf 14832345243) (lf 1135020366734786638) (lf 14832345243) (lf 14832345243)) (node (lf 48933166964745) (lf 8265069198701746569292) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 81371108507668) (lf 16577781959) (lf 16577781959)) (node (lf 3408145) (lf 134154512400466) (lf 3408145) (lf 3408145))) (node (node (lf 1035927981531652258) (lf 131951865233436) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 999912930287337614) (lf 1826858) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200723052) (lf 101160975794212) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 1597573) (lf 1597573)) (node (lf 1974447) (lf 9298059818845317169180) (lf 1974447) (lf 1974447)) (node (lf 7852499027) (lf 13154902084) (lf 7852499027) (lf 7852499027)) (node (lf 16846315699) (lf 14764703780) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887580933094851559428) (lf 3506559) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135801968418983) (lf 138551887888456) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 1044909887320260616) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 7748515314347014651954) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159251) (lf 918833285130780707) (lf 12282159251) (lf 12282159251)) (node (lf 1581217) (lf 7379562422871689527354) (lf 1581217) (lf 1581217)) (node (lf 106994141370981130044981282) (lf 945857082320945164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 9002920942854914785348) (lf 1958079) (lf 1958079))) (node (node (lf 1564827) (lf 8264843985735028801552) (lf 1564827) (lf 1564827)) (node (lf 50033081278475) (lf 1004410478170505224) (lf 50033081278475) (lf 50033081278475)) (node (lf 9150666052579048063176) (lf 7748515297854340235284) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326245) (lf 1099005860212703320) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 6863008549520194945170) (lf 105564793733166) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544200349672228290580) (lf 14093639762) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 139104933028083) (lf 7231925408891845099558) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222795) (lf 981874338628845584) (lf 11745222795) (lf 11745222795)) (node (lf 12953526455) (lf 138552827412566) (lf 12953526455) (lf 12953526455)) (node (lf 53332555702301) (lf 101164197019656) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980599027) (lf 9002956961756329164850) (lf 16980599027) (lf 16980599027))) (node (node (lf 101165808402568) (lf 927843788759089210) (lf 101165808402568) (lf 101165808402568)) (node (lf 1026932878649893058) (lf 9150503900445091135552) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315726437) (lf 945866977925742604) (lf 7315726437) (lf 7315726437)) (node (lf 17249050817) (lf 9003002007648207601732) (lf 17249050817) (lf 17249050817))) (node (node (lf 15100813469) (lf 7379508356586416799760) (lf 15100813469) (lf 15100813469)) (node (lf 8634058123378647646346) (lf 1004400583371014164) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930661) (lf 8117513229723985657876) (lf 68727060930661) (lf 68727060930661)) (lf 3375413))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (node (lf 11363446580124630417428) (lf 105565330604086) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9076798001593970114710) (lf 16376127604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896951) (lf 127554489745446) (lf 7986896951) (lf 7986896951))) (node (node (lf 1543675923) (lf 1080953531236483100) (lf 1543675923) (lf 1543675923)) (node (lf 12953542837) (lf 7379562419573154644020) (lf 12953542837) (lf 12953542837)) (node (lf 139103053652125) (lf 115457848393736) (lf 139103053652125) (lf 139103053652125)) (node (lf 14020102025499227619420) (lf 9002902921859335503928) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8043618171440365453450) (lf 981896879892283468) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 7896134315027861192776) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986815079) (lf 1098999263142838284) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 13556711498) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927598900822020) (lf 9298167898639304491024) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758972100) (lf 516132) (lf 13758972100) (lf 13758972100)) (node (lf 16175194319) (lf 134148203560996) (lf 16175194319) (lf 16175194319)) (lf 3506491))) (node (node (node (lf 13490004103) (lf 3408249) (lf 13490004103) (lf 13490004103)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 74772696367112) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528440295481) (lf 720938) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 29139004465157) (lf 14362632278) (lf 29139004465157) (lf 29139004465157)) (node (lf 2072733) (lf 8855364995867386429492) (lf 2072733) (lf 2072733)) (node (lf 12987084341976450695256) (lf 882786895388639244) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 974959) (lf 101162318233656) (lf 974959) (lf 974959))) (node (node (lf 14832345237) (lf 1117010368419266646) (lf 14832345237) (lf 14832345237)) (node (lf 57729259970569) (lf 9150548943038434689100) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 801722100888190996) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 16375513176) (lf 3522833) (lf 3522833))) (node (node (lf 32438747488267) (lf 7379508363183486566428) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728595) (lf 11946156082) (lf 1728595) (lf 1728595)) (node (lf 17248952553) (lf 1098979471933243428) (lf 17248952553) (lf 17248952553)) (lf 3211591))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 9297969746852769595420) (lf 1433647) (lf 1433647)) (node (lf 133605361344659) (lf 1099000916571226162) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679219) (lf 990899676335603748) (lf 7852679219) (lf 7852679219))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 65424767508503) (lf 123158187999296) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510733439179) (lf 7231790284410349322248) (lf 121510733439179) (lf 121510733439179)) (node (lf 66527500640313) (lf 134148203937834) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537312389) (lf 15033983072) (lf 10537312389) (lf 10537312389)) (node (lf 516143) (lf 8265123228703135580212) (lf 516143) (lf 516143)) (node (lf 140752589668572) (lf 107756703219724) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105583) (lf 9003056044246666379320) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 1135026963804553306) (lf 221207) (lf 221207)) (node (lf 110514274869385) (lf 9298167931624653324364) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 7305712375291212873748) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490077) (lf 134155988795496) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 131954281660560) (lf 8043708243428550230044) (lf 131954281660560) (lf 131954281660560)) (node (lf 6241853509) (lf 1044942878508122180) (lf 6241853509) (lf 6241853509)) (node (lf 8121131123) (lf 1098993765584617508) (lf 8121131123) (lf 8121131123))) (node (node (lf 1171471) (lf 113260637044803) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 131955086458956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 74772696612872) (lf 53332555816989) (lf 53332555816989)) (node (lf 1121531563521933496) (lf 108863597101106) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10134659209) (lf 981883685752750132) (lf 10134659209) (lf 10134659209)) (node (lf 680003) (lf 9298167921729048674362) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 891820483057057804) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 13154222148) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564815) (lf 102264245534736) (lf 1564815) (lf 1564815)) (node (lf 120410416455883) (lf 122607492284428) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621449416) (lf 9002893894868871446548) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 1826904) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135043461982863588) (lf 828753596807315494) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7600842263877932630150) (lf 10940022812) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711688377) (lf 136354475212896) (lf 16711688377) (lf 16711688377)) (node (lf 68725718491165) (lf 107761266884616) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846315707) (lf 7305793459875714990136) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 981890282822516800) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 9298140903429819285568) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 720908) (lf 7315693637) (lf 7315693637)) (node (lf 17248952513) (lf 13288276038) (lf 17248952513) (lf 17248952513))) (node (node (lf 15101075617) (lf 7379562399781945344016) (lf 15101075617) (lf 15101075617)) (node (lf 42336231399437) (lf 9932890132) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944845590604) (lf 81371108933652) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3506487))) (node (node (node (lf 11208417415) (lf 3342701) (lf 11208417415) (lf 11208417415)) (node (lf 12416622771) (lf 131953610063926) (lf 12416622771) (lf 12416622771)) (node (lf 66526963769431) (lf 1099000918718709842) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 828760191729549354) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 12080144436) (lf 10403094675) (lf 10403094675)) (node (lf 16980074677) (lf 7896107282434980642868) (lf 16980074677) (lf 16980074677)) (node (lf 1135028616763637916) (lf 134149546344456) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 16980599029) (lf 9002920936257845018680) (lf 16980599029) (lf 16980599029))) (node (node (lf 10477894764999764770828) (lf 1117004870861127756) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8486466154191170060422) (lf 8265123239698251857992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 882786895388770324) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 945866979670638666) (lf 3326217) (lf 3326217))) (node (node (lf 10846928735012479320070) (lf 105563585773596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12322848423038629232654) (lf 14965997604) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040911023) (lf 97862440861732) (lf 16040911023) (lf 16040911023)) (lf 3440961)))) (node (node (node (node (lf 155655) (lf 3244363) (lf 155655) (lf 155655)) (node (lf 11745419407) (lf 8265006121918684200988) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970752647314) (lf 105015709204536) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577896691) (lf 13288128548) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033517067) (lf 3441021) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407757334) (lf 112163608428616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 801715503818375176) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445145505848) (lf 828760193877082162) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 16644333688) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 9298167918430513791028) (lf 1564847) (lf 1564847)) (node (lf 140752589668512) (lf 11140382732) (lf 140752589668512) (lf 140752589668512)) (node (lf 2056431) (lf 891820484265033796) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 1135030262339436640) (lf 1319067) (lf 1319067)) (node (lf 110514207752328) (lf 9298140915524447191126) (lf 110514207752328) (lf 110514207752328)) (node (lf 136905372803303) (lf 8560090972305744085012) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490079) (lf 115455969394770) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3293529) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 63225878437907) (lf 9298140883638609985564) (lf 63225878437907) (lf 63225878437907)) (node (lf 5973254165) (lf 122608834773062) (lf 5973254165) (lf 5973254165)) (node (lf 68727597867061) (lf 1044956066809085988) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301739535) (lf 810737552788455440) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023607) (lf 123159127523406) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605901) (lf 97865662087176) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615731) (lf 111062620389426) (lf 8389615731) (lf 8389615731))) (node (node (lf 12416458901) (lf 1135014320561684532) (lf 12416458901) (lf 12416458901)) (node (lf 1728707) (lf 8265042170506912530496) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 990899676335603724) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 945863681135755332) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346525) (lf 113259361976336) (lf 4362346525) (lf 4362346525)) (node (lf 120410282221707) (lf 778252) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742795) (lf 115458653700116) (lf 7315742795) (lf 7315742795)) (lf 3359023))) (node (node (node (lf 1006706695) (lf 3195235) (lf 1006706695) (lf 1006706695)) (node (lf 29140480991253) (lf 117659824472116) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215052822) (lf 15570821224) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513980596) (lf 8560172046994641551398) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1224988445433233416) (lf 918823944650850332) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 67623924949035) (lf 138555109113976) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890977949) (lf 882780301003620360) (lf 123709890977949) (lf 123709890977949)) (node (lf 9298289549712696230074) (lf 882806687940509752) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 918844286085726280) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 7600977402648716738632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 16375513100) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 134153707094086) (lf 3187075) (lf 3187075))) (node (node (lf 352291) (lf 7896107262643771342864) (lf 352291) (lf 352291)) (node (lf 59929625468997) (lf 1004423673115541524) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211047) (lf 1098959680724369428) (lf 7584211047) (lf 7584211047)) (lf 3277113))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 16443154611) (lf 109963645616186) (lf 16443154611) (lf 16443154611)) (node (lf 8120901705) (lf 1099005865245966440) (lf 8120901705) (lf 8120901705)) (node (lf 16577781975) (lf 12348489770) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 12886237248) (lf 14161207443) (lf 14161207443)) (node (lf 12953493661) (lf 7896125296833490157620) (lf 12953493661) (lf 12953493661)) (node (lf 778327) (lf 1044909887320686600) (lf 778327) (lf 778327)) (node (lf 17249050845) (lf 127555697705016) (lf 17249050845) (lf 17249050845))) (node (node (lf 10478164982626875768844) (lf 1008919577168183374) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 57729259987013) (lf 9150666034429723279432) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 81369766330388) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 14093582418) (lf 3293453) (lf 3293453))) (node (node (lf 100617059360903) (lf 117658213859356) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 12819152934) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 882806686598234148) (lf 62129856946281) (lf 62129856946281)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 1138821) (lf 1138821)) (node (lf 1071961176664227982) (lf 8043681221830785957916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852466259) (lf 1004411581708681284) (lf 7852466259) (lf 7852466259)) (node (lf 16577880275) (lf 13556596772) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559947) (lf 3383707) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107859607) (lf 123158724870216) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 9127100424) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775456441) (lf 9002839868166017318962) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237127) (lf 918841538044854318) (lf 1237127) (lf 1237127)) (node (lf 11806492703664705568800) (lf 9298023804341949300790) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942183) (lf 882806686598234124) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 7748542345840383574084) (lf 2023647) (lf 2023647))) (node (node (lf 1826977) (lf 1135043458626453624) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 9298240000213807661152) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 8560117993903508357140) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227941) (lf 1098993765584830546) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 2483101701) (lf 2483101701)) (node (lf 133602945179827) (lf 98967723868206) (lf 133602945179827) (lf 133602945179827)) (node (lf 7852498965) (lf 14966931530) (lf 7852498965) (lf 7852498965)) (node (lf 68727329300533) (lf 134148204101668) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9731956871) (lf 918823943845543952) (lf 9731956871) (lf 9731956871)) (node (lf 1405189058262908980) (lf 123159664394326) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 8389402717) (lf 9002812823478508863496) (lf 8389402717) (lf 8389402717)) (node (lf 8255332443) (lf 127555295051826) (lf 8255332443) (lf 8255332443))) (node (node (lf 87970997764232) (lf 864793393975787578) (lf 87970997764232) (lf 87970997764232)) (node (lf 125907840344261) (lf 8043699256020504772672) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 13288128524) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 107759388000324) (lf 17249050873) (lf 17249050873))) (node (node (lf 6510092321) (lf 136349106503696) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478226456770) (lf 14965997580) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250187) (lf 9932996628) (lf 16846250187) (lf 16846250187)) (lf 3522863))) (node (node (node (lf 2617434119) (lf 3211625) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864357) (lf 136351522422836) (lf 64325255864357) (lf 64325255864357)) (node (lf 999917328870719638) (lf 1564780) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147479) (lf 115459861659686) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956873) (lf 981874339434151964) (lf 9731956873) (lf 9731956873)) (node (lf 16845856947) (lf 7379517383576880857140) (lf 16845856947) (lf 16845856947)) (node (lf 139103322218701) (lf 891787498916200456) (lf 139103322218701) (lf 139103322218701)) (node (lf 68727329366109) (lf 108863999754296) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 927853684363739212) (lf 12550627467) (lf 12550627467)) (node (lf 113812943986823) (lf 8855355999663247949896) (lf 113812943986823) (lf 113812943986823)) (node (lf 134155989721284) (lf 127550328864780) (lf 134155989721284) (lf 134155989721284)) (node (lf 3285391) (lf 1044943972181147718) (lf 3285391) (lf 3285391))) (node (node (lf 1315079680977813508) (lf 7600977371862391160848) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 121509793849541) (lf 105015708942372) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 101158828195876) (lf 7449731119) (lf 7449731119)) (lf 3391803))) (node (node (node (lf 1188989885118226438) (lf 3277173) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 134702591025301) (lf 131953878499386) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278219) (lf 828737101985054728) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 1098986069003108394) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 13423370312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482909) (lf 9298077846437966217268) (lf 1482909) (lf 1482909)) (node (lf 1827031) (lf 9003056017858387312648) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 945857084065988664) (lf 1056879) (lf 1056879))) (node (node (lf 10805813397) (lf 981902379597906006) (lf 10805813397) (lf 10805813397)) (node (lf 57729259986953) (lf 9150512914241415659596) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1098959680723779604) (lf 16577781927) (lf 16577781927)) (node (lf 3440913) (lf 14764703832) (lf 3440913) (lf 3440913))) (node (node (lf 1035923583015338118) (lf 136349911810076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998050958) (lf 860288695843356722) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723048) (lf 990893079265738788) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 1138823) (lf 1138823)) (node (lf 1581201) (lf 7896125283639350624284) (lf 1581201) (lf 1581201)) (node (lf 6241804309) (lf 13154115652) (lf 6241804309) (lf 6241804309)) (node (lf 16309182643) (lf 15570108452) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887797105876965343236) (lf 3539327) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7010591510958326464662) (lf 113263388508236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 1098953083654012936) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 882803389405626418) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642899) (lf 918833290969448500) (lf 14429642899) (lf 14429642899)) (node (lf 2105537) (lf 8265006138411358617658) (lf 2105537) (lf 2105537)) (node (lf 1892581) (lf 101160975794188) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 115461874925636) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 8855139796094808195088) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385855918146) (lf 12818907144) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1117024664621465828) (lf 882786896731209748) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162407) (lf 134148204101720) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 8929061901273753084066) (lf 109962840309806) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12544308438262711205908) (lf 14966997074) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 136905641320629) (lf 97867675353126) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13892706443) (lf 1008895936393117712) (lf 13892706443) (lf 13892706443)) (node (lf 136902151184567) (lf 123159932829786) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057693) (lf 828737104132898824) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 1044932977064869938) (lf 16980599019) (lf 16980599019))) (node (node (lf 101165808386184) (lf 1080966176089964602) (lf 101165808386184) (lf 101165808386184)) (node (lf 918844288368394372) (lf 9298077853035035983936) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852597349) (lf 990902974870536204) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 1044942872938086468) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319057) (lf 7527082309176361648144) (lf 1319057) (lf 1319057)) (node (lf 8634058124478159274122) (lf 1004403881905946644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930637) (lf 8560235087493820203028) (lf 68727060930637) (lf 68727060930637)) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 11363716797751741530148) (lf 109963377180726) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510288983) (lf 16375513183) (lf 6510288983) (lf 6510288983)) (node (lf 7986798647) (lf 11140956198) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422724115) (lf 1134996726765027356) (lf 3422724115) (lf 3422724115)) (node (lf 1581243) (lf 7527136372163099492404) (lf 1581243) (lf 1581243)) (node (lf 1135030266232520908) (lf 9127526408) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 14020102025499227553884) (lf 111063023042616) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1286173) (lf 981896882039767116) (lf 1286173) (lf 1286173)) (node (lf 127007486173319) (lf 8043708267617806041160) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047274567) (lf 1099005860212703244) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 120959835799626) (lf 3178761) (lf 3178761))) (node (node (lf 10773348927598900822020) (lf 95667980976156) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14765629642) (lf 1564708) (lf 14765629642) (lf 14765629642)) (node (lf 16175194287) (lf 828760191729549348) (lf 16175194287) (lf 16175194287)) (lf 3522875))) (node (node (node (lf 9731907717) (lf 3424633) (lf 9731907717) (lf 9731907717)) (node (lf 31339772796967) (lf 112163071557696) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961290) (lf 990866690986311688) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528440164409) (lf 14764703786) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 3557007381) (lf 14362894422) (lf 3557007381) (lf 3557007381)) (node (lf 1135012671697354908) (lf 8043744285419708792884) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 12986944728738600517664) (lf 9932275724) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 974943) (lf 1098979471933505592) (lf 974943) (lf 974943))) (node (node (lf 990879889489084564) (lf 1135024766928781398) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57730333745161) (lf 8265123241897275113548) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 9932455956) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293461) (lf 127558113624156) (lf 3293461) (lf 3293461))) (node (node (lf 58827831894059) (lf 7600869292068403839004) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107619411) (lf 14966734898) (lf 6107619411) (lf 6107619411)) (node (lf 140753663541480) (lf 891820483057057828) (lf 140753663541480) (lf 140753663541480)) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 61026049810471) (lf 7379517370382741323804) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970954113218) (lf 891817741928415288) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896979) (lf 1044942872669356068) (lf 7986896979) (lf 7986896979))) (node (node (lf 2885787659) (lf 3375485) (lf 2885787659) (lf 2885787659)) (node (lf 65424633258023) (lf 131954281152576) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139091) (lf 81372987424776) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950943320) (lf 1098999263142838314) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12147990677) (lf 16107044899) (lf 12147990677) (lf 12147990677)) (node (lf 1581247) (lf 8855419039062914973748) (lf 1581247) (lf 1581247)) (node (lf 123709958095008) (lf 294924) (lf 123709958095008) (lf 123709958095008)) (node (lf 2105567) (lf 1098979471933669432) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 1080987066810892384) (lf 221199) (lf 221199)) (node (lf 128106595147913) (lf 9150666036628746534988) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196222757368004680) (lf 97866467393556) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522845) (lf 16375513196) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3408215) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 8265069172313467502620) (lf 1466419) (lf 1466419)) (node (lf 7852499033) (lf 122608700719172) (lf 7852499033) (lf 7852499033)) (node (lf 8389566579) (lf 120952453791780) (lf 8389566579) (lf 8389566579))) (node (node (lf 1140973579) (lf 131952334995523) (lf 1140973579) (lf 1140973579)) (node (lf 1515577) (lf 136353133035596) (lf 1515577) (lf 1515577)) (node (lf 6241869901) (lf 6789203534629336137736) (lf 6241869901) (lf 6241869901)) (node (lf 1153058410315186360) (lf 891810588660383794) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12416376981) (lf 1008913530995081268) (lf 12416376981) (lf 12416376981)) (node (lf 1614019) (lf 7527172407557188288576) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 909834881834975244) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 134153572876356) (lf 8658067521) (lf 8658067521))) (node (node (lf 8191210140627507527822) (lf 105562780467216) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206509478091) (lf 107764957872140) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 108861583835156) (lf 1925227) (lf 1925227)) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 31339638579237) (lf 109963242962996) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 14765514844) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298276040563618513076) (lf 9002839861568947552294) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1187857) (lf 10469531676) (lf 1187857) (lf 1187857)) (node (lf 1116998273120780468) (lf 138553498501216) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 105181121531399715726917660) (lf 7748515291257270468616) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16846250203) (lf 7453367412465659838520) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959644179) (lf 1008911880586788928) (lf 3959644179) (lf 3959644179)) (node (lf 47834058006599) (lf 8855446067257749012544) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 14764703756) (lf 7315693605) (lf 7315693605)) (node (lf 17248821441) (lf 120959567364166) (lf 17248821441) (lf 17248821441))) (node (node (lf 1335331) (lf 7527136352371890192400) (lf 1335331) (lf 1335331)) (node (lf 59929625469003) (lf 14966489108) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788193594314358860) (lf 1098959680724205588) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3522871))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740181) (lf 136351656640566) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882121) (lf 127556167467096) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130743) (lf 11945787434) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 12215148598) (lf 12013707411) (lf 12013707411)) (node (lf 1532061) (lf 8265042163909842763828) (lf 1532061) (lf 1532061)) (node (lf 1135030266232406172) (lf 945830694444744712) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 16980599005) (lf 115461069619256) (lf 16980599005) (lf 16980599005))) (node (node (lf 10478164982626875818004) (lf 1135019267223158860) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8486466157489704943750) (lf 9150566955237920948296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 891794094777729044) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 1098989367538155594) (lf 3178765) (lf 3178765))) (node (node (lf 10847144912193109418018) (lf 109961632350236) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12322920488879339945998) (lf 127556167467044) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040714415) (lf 990889780730806308) (lf 16040714415) (lf 16040714415)) (lf 3473729)))) (node (node (node (node (lf 548871) (lf 3293515) (lf 548871) (lf 548871)) (node (lf 16040452263) (lf 7527172387765978988572) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 1044940129259290680) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 108857557303332) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957927) (lf 113263120072776) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 828737101985251336) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955257345633878072) (lf 8117396152626348228658) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3691175955) (lf 16912449571) (lf 3691175955) (lf 3691175955)) (node (lf 1581121) (lf 9298239976024551850036) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 828760191729549324) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 891820485607211076) (lf 2056415) (lf 2056415))) (node (node (lf 1319063) (lf 1135030264486920288) (lf 1319063) (lf 1319063)) (node (lf 1044945627757707400) (lf 9298167937122211463254) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 801722104780570644) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522847) (lf 1098993765584666706) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 92487031301390908245950482) (lf 9150593952646429409308) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852466197) (lf 1099000917913403462) (lf 7852466197) (lf 7852466197)) (node (lf 8121131109) (lf 1098999263142838308) (lf 8121131109) (lf 8121131109))) (node (node (lf 3154239495) (lf 819744752043212816) (lf 3154239495) (lf 3154239495)) (node (lf 66524816023605) (lf 131955220676686) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398229021) (lf 801715506368626696) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615723) (lf 115460666966066) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416360585) (lf 918841538581725238) (lf 12416360585) (lf 12416360585)) (node (lf 1613893) (lf 8855337980866691924032) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 107759387836428) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 9002956971651933814852) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830173) (lf 117657408552976) (lf 6509830173) (lf 6509830173)) (node (lf 129206375243915) (lf 1826828) (lf 129206375243915) (lf 129206375243915)) (node (lf 7315742763) (lf 9932832788) (lf 7315742763) (lf 7315742763)) (lf 3440943))) (node (node (node (lf 1543577607) (lf 3309923) (lf 1543577607) (lf 1543577607)) (node (lf 64324987412517) (lf 119858847760436) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 15570108511) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982748852) (lf 9002893904764476096550) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1224996691971784716) (lf 918841536836894748) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11585104751532957909018) (lf 8264952088618760306734) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053766861) (lf 9002893888271801679880) (lf 139103053766861) (lf 139103053766861)) (node (lf 2072701) (lf 8560172056890246201400) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 1008916280780783688) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821732469624815622) (lf 7896125307828606435400) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 115454627168268) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 945864779305205830) (lf 3195139) (lf 3195139))) (node (node (lf 417827) (lf 8043681215233716191248) (lf 417827) (lf 417827)) (node (lf 51132458639373) (lf 122605479493652) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 801731996492808228) (lf 7584211023) (lf 7584211023)) (lf 3309881))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134702322573461) (lf 112162668904506) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526963769417) (lf 666607512983797768) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781943) (lf 101160975794218) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 12885450816) (lf 12013756563) (lf 12013756563)) (node (lf 16980123829) (lf 8043699249423435006004) (lf 16980123829) (lf 16980123829)) (node (lf 778319) (lf 74774039166984) (lf 778319) (lf 778319)) (node (lf 16980549853) (lf 12348915768) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537361557) (lf 1008919579315667022) (lf 10537361557) (lf 10537361557)) (node (lf 40136939708425) (lf 9298276015816687157320) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 990873288056274964) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 120960372670546) (lf 3326221) (lf 3326221))) (node (node (lf 127005875364007) (lf 119857237147676) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532684431) (lf 1099000915765919782) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084186217) (lf 12348489764) (lf 70926084186217) (lf 70926084186217)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 1204357) (lf 1204357)) (node (lf 1581231) (lf 8265042150715703230492) (lf 1581231) (lf 1581231)) (node (lf 5973368853) (lf 1004413780731969604) (lf 5973368853) (lf 5973368853)) (node (lf 16577880243) (lf 14093533220) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559941) (lf 3408255) (lf 15944059559941) (lf 15944059559941)) (node (lf 135802102669479) (lf 131954818023496) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 74772696563720) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283625) (lf 7305793456577180106802) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1499287) (lf 1008913530592428078) (lf 1499287) (lf 1499287)) (node (lf 1441222253865320480) (lf 9150485880549023481910) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 942187) (lf 909828284765110284) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 8117477227315245695044) (lf 2023615) (lf 2023615))) (node (node (lf 1269911) (lf 85771570872336) (lf 1269911) (lf 1269911)) (node (lf 50033081294923) (lf 9298276029010826690656) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835899593) (lf 9002839851673342902292) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260709) (lf 1098999263142838360) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630585349) (lf 3277149) (lf 4630585349) (lf 4630585349)) (node (lf 102816619585683) (lf 100067235512366) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852302357) (lf 1004418179181199434) (lf 7852302357) (lf 7852302357)) (node (lf 8389566517) (lf 91265371029542) (lf 8389566517) (lf 8389566517))) (node (node (lf 11745239183) (lf 918841536031588368) (lf 11745239183) (lf 11745239183)) (node (lf 1405189058732695604) (lf 131955757547606) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 6510321693) (lf 7231952413996934955016) (lf 6510321693) (lf 6510321693)) (node (lf 8255332411) (lf 11946262578) (lf 8255332411) (lf 8255332411))) (node (node (lf 101165808402580) (lf 918836589504331834) (lf 101165808402580) (lf 101165808402580)) (node (lf 112713432342661) (lf 8265060184905422045248) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 108858899480588) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 1098986069003272260) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319069) (lf 138548129792016) (lf 1319069) (lf 1319069)) (node (lf 8043708269824413548682) (lf 134155384815628) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 137454927306954) (lf 134150351650836) (lf 137454927306954) (lf 137454927306954)) (lf 3162419))) (node (node (node (lf 4765048839) (lf 3228009) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864341) (lf 138550545711156) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 884831) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147447) (lf 11140792358) (lf 8121147447) (lf 8121147447))) (node (node (lf 87970662170760) (lf 1008895937198424092) (lf 87970662170760) (lf 87970662170760)) (node (lf 16845856923) (lf 7527091336166825705524) (lf 16845856923) (lf 16845856923)) (node (lf 123709890863261) (lf 9002902895471056437256) (lf 123709890863261) (lf 123709890863261)) (node (lf 114852675792889672658419804) (lf 891813887195267128) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111115) (lf 927853686511222860) (lf 14698111115) (lf 14698111115)) (node (lf 127008023060679) (lf 9150503904843137646664) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 134148203937804) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 1098987168514900038) (lf 3293443) (lf 3293443))) (node (node (lf 1315106070263537698) (lf 8265060158517142978576) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 120960038027460) (lf 122607894986788) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194347) (lf 111055640805412) (lf 16175194347) (lf 16175194347)) (lf 3440955))) (node (node (node (lf 1188989885118226436) (lf 3252619) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 16443154581) (lf 136351925076026) (lf 16443154581) (lf 16443154581)) (node (lf 51133398278171) (lf 882780298318807048) (lf 51133398278171) (lf 51133398278171)) (node (lf 66528440393817) (lf 13556596778) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1220629) (lf 13691543628) (lf 1220629) (lf 1220629)) (node (lf 2072757) (lf 7896134304032744914996) (lf 2072757) (lf 2072757)) (node (lf 1827023) (lf 81366276538380) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 9002956965054864048184) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682645) (lf 1008923977362178134) (lf 121506840682645) (lf 121506840682645)) (node (lf 57730333745221) (lf 8265105227498765598796) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 7231871355800711905300) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 15570108504) (lf 3457297) (lf 3457297))) (node (node (lf 1035927981061849222) (lf 138548935098396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998018190) (lf 1004403883919212594) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200706664) (lf 1044936275599491108) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 1204359) (lf 1204359)) (node (lf 1974465) (lf 8043699236229295472668) (lf 1974465) (lf 1974465)) (node (lf 7852417093) (lf 14966882372) (lf 7852417093) (lf 7852417093)) (node (lf 9224480056519836713138) (lf 884772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887797112474236461066) (lf 1335363) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 9076653869361651925158) (lf 117661435084876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 91268592222216) (lf 6510321755) (lf 6510321755)) (node (lf 1153058410315284712) (lf 8560172053591711318066) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159239) (lf 918833285130903604) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 7527172404258653405242) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1044936275599491084) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 13154058308) (lf 2105473) (lf 2105473))) (node (node (lf 1237135) (lf 95667175669776) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 9127583752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080992019110461640) (lf 8117450179329202356244) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211559) (lf 1098999263142969436) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 8929043885775664726162) (lf 123156980039726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262308438036) (lf 720959) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 139104933028069) (lf 7231952430489609371686) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222791) (lf 1080953530431176720) (lf 11745222791) (lf 11745222791)) (node (lf 16711622839) (lf 131956025983066) (lf 16711622839) (lf 16711622839)) (node (lf 8389369933) (lf 8560117987306438590472) (lf 8389369933) (lf 8389369933)) (node (lf 16980599003) (lf 1098976173398622258) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 918839888039215168) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 8265105220901695832128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 111057922768908) (lf 7047258181) (lf 7047258181)) (node (lf 17249018081) (lf 9003056050843736145988) (lf 17249018081) (lf 17249018081))) (node (node (lf 1581217) (lf 7896017190651223769104) (lf 1581217) (lf 1581217)) (node (lf 1679437) (lf 1004410478975811604) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314408036) (lf 9002956945263654748180) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424565))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 11363716797751741530132) (lf 112162400469046) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 5973401673) (lf 16376389748) (lf 5973401673) (lf 5973401673)) (node (lf 7986667575) (lf 134151559610406) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 11678277678) (lf 5570207763) (lf 5570207763)) (node (lf 12953542813) (lf 8265006135112823734324) (lf 12953542813) (lf 12953542813)) (node (lf 1008927827197264028) (lf 120955406614536) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 14020088513050675347548) (lf 909828285704781880) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15944730714125) (lf 1008918479804039244) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489772093634) (lf 9150512912042392404040) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 134148204101644) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 127556905664586) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 98966515908636) (lf 1368103) (lf 1368103)) (node (lf 120960038027460) (lf 778276) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040943823) (lf 882803388063301668) (lf 16040943823) (lf 16040943823)) (lf 3350935))) (node (node (node (lf 13490004101) (lf 3449251) (lf 13490004101) (lf 13490004101)) (node (lf 31339772796951) (lf 113262583201856) (lf 31339772796951) (lf 31339772796951)) (node (lf 104575551798932480008470554) (lf 74774038544392) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528306077785) (lf 15570108458) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182836931262867980292) (lf 14631067738) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 532543) (lf 8265105214304626065460) (lf 532543) (lf 532543)) (node (lf 106390194929471084095537184) (lf 81369766199308) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 115457138689183988937637950) (lf 8560280143281303289912) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270363) (lf 1008926176385433690) (lf 270363) (lf 270363)) (node (lf 12101460469257547055112) (lf 9298140910026889052236) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 66528037642341) (lf 1098959680723828756) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375389) (lf 14764834908) (lf 3375389) (lf 3375389))) (node (node (lf 10994736881380318601250) (lf 7896017197248293535772) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 63227757748243) (lf 1004418177570586674) (lf 63227757748243) (lf 63227757748243)) (node (lf 1990771) (lf 13153894436) (lf 1990771) (lf 1990771)) (lf 3260743))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (node (lf 11142328850567594852366) (lf 7379562406379015110684) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 12348809272) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896947) (lf 107759387836452) (lf 7986896947) (lf 7986896947))) (node (node (lf 5033271307) (lf 3391869) (lf 5033271307) (lf 5033271307)) (node (lf 65424633159703) (lf 136352327729216) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439131) (lf 8559955857719852957704) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950943288) (lf 7231952437086679138354) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12147925125) (lf 16107462768) (lf 12147925125) (lf 12147925125)) (node (lf 1564859) (lf 9298140896832749518900) (lf 1564859) (lf 1564859)) (node (lf 1153045214564941984) (lf 120952453365772) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105535) (lf 7453376426261984362564) (lf 2105535) (lf 2105535))) (node (node (lf 778263) (lf 1080987068958376032) (lf 778263) (lf 778263)) (node (lf 128106595131529) (lf 9298239989218691383372) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196226605860044872) (lf 7748434233061047418900) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359007) (lf 990907372917162066) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 32439284441139) (lf 8265105201110486532124) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241853461) (lf 1099000917779185732) (lf 6241853461) (lf 6241853461)) (node (lf 68727329415221) (lf 127550328864804) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1140973575) (lf 734172510832263184) (lf 1140973575) (lf 1140973575)) (node (lf 35737953558581) (lf 138552156323916) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369947) (lf 7231925392399170682888) (lf 8389369947) (lf 8389369947)) (node (lf 1153058410180968632) (lf 8560181060790966075442) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12416376969) (lf 1080962877555081268) (lf 12416376969) (lf 12416376969)) (node (lf 1630403) (lf 7896107289032050409536) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 13153894412) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 945863679793578052) (lf 8658034801) (lf 8658034801))) (node (node (lf 1318945) (lf 109960827043856) (lf 1318945) (lf 1318945)) (node (lf 113813212455051) (lf 122608700391436) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449976939) (lf 9002902902068126203924) (lf 7449976939) (lf 7449976939)) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 31339638579221) (lf 112162266251316) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151174) (lf 14764728412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135043461982863540) (lf 107763280150566) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9346855575561) (lf 810737553593761820) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 136355548954736) (lf 1531963) (lf 1531963)) (node (lf 123709890977997) (lf 882780299661443080) (lf 123709890977997) (lf 123709890977997)) (node (lf 16846250171) (lf 107764488110136) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 1080969474624847936) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 9298167925027583557696) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 15570108428) (lf 7852564549) (lf 7852564549)) (node (lf 9482761497348356702400) (lf 127556637229126) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 303139) (lf 8265006115321614434320) (lf 303139) (lf 303139)) (node (lf 51132458688525) (lf 1004418175557320724) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 9003001981259928535060) (lf 1957999) (lf 1957999)) (lf 3178809))) (node (node (node (lf 13356032135) (lf 3375473) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025331) (lf 138550679928886) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510288969) (lf 134153237332056) (lf 6510288969) (lf 6510288969)) (node (lf 16577880279) (lf 1098976173398310954) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 12483584058) (lf 14161191059) (lf 14161191059)) (node (lf 2072763) (lf 9298059832039456702516) (lf 2072763) (lf 2072763)) (node (lf 794719) (lf 8560235080896750436360) (lf 794719) (lf 794719)) (node (lf 141304224719069) (lf 12348751928) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478164982626875817996) (lf 1135019269370642508) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1646665) (lf 9150593976835685220424) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 9932406804) (lf 16577798375) (lf 16577798375)) (node (lf 3195149) (lf 990902975944425546) (lf 3195149) (lf 3195149))) (node (node (lf 10847144907794593103878) (lf 112160655638556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339913230) (lf 134155384815652) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8855513644349823500462) (lf 1044932977064558628) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506497)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452239) (lf 7600959364060951412764) (lf 16040452239) (lf 16040452239)) (node (lf 6241853523) (lf 1098983324787834936) (lf 6241853523) (lf 6241853523)) (node (lf 16443662547) (lf 1044943972181000228) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 3539325) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957911) (lf 117661166649416) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 882780298319003656) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554793) (lf 8560118010396182773810) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838921751) (lf 16912769148) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047669792) (lf 7379562420672666271798) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 876645) (lf 882803388063301644) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 9002902928456405270596) (lf 2056383) (lf 2056383))) (node (node (lf 1319055) (lf 1117024659922944112) (lf 1319055) (lf 1319055)) (node (lf 127556839325832) (lf 9298167939321234718810) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835915977) (lf 101165002326036) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178789) (lf 9003002015344788996178) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 92487031319405306755432466) (lf 9298167905236374257692) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852499013) (lf 13557555274) (lf 7852499013) (lf 7852499013)) (node (lf 66528306044981) (lf 127550597431332) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5301985295) (lf 837759150552727568) (lf 5301985295) (lf 5301985295)) (node (lf 1405158271937331252) (lf 136353267253326) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 68725718605853) (lf 8560090965708674318344) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 11946098738) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416458889) (lf 963870386754863158) (lf 12416458889) (lf 12416458889)) (node (lf 5167980613) (lf 9150485886046581620800) (lf 5167980613) (lf 5167980613)) (node (lf 1925283) (lf 1098986069003108364) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 990899676335767620) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346513) (lf 123154966773776) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 122609640030220) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 120956211920916) (lf 7181262891) (lf 7181262891)) (lf 3457327))) (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412501) (lf 123157382692916) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164759) (lf 15571083368) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 108862791794726) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971784712) (lf 927831143905607708) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11585104751532957843482) (lf 7896107279136445759534) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733389981) (lf 108860778528776) (lf 121510733389981) (lf 121510733389981)) (node (lf 68727732084845) (lf 882806689282687032) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627475) (lf 1080973872671359048) (lf 12550627475) (lf 12550627475)) (node (lf 118211393167559) (lf 8043699260418551283784) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241477) (lf 115455969345548) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 8117513257211776352326) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 9150485859658302554128) (lf 1368227) (lf 1368227)) (node (lf 59928551661581) (lf 1099000914557960212) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584210991) (lf 11140382756) (lf 7584210991) (lf 7584210991)) (lf 3326265))) (node (node (node (lf 9740205138888510980100) (lf 3506545) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416622741) (lf 113262180548666) (lf 12416622741) (lf 12416622741)) (node (lf 12691900407449987498056) (lf 74769206706184) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577650871) (lf 1098979471933243434) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 13087801408) (lf 14161240211) (lf 14161240211)) (node (lf 1581213) (lf 8265060178308352278580) (lf 1581213) (lf 1581213)) (node (lf 1843423) (lf 1098953083654438920) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975708) (lf 134152767569976) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506572230805) (lf 1080977171206242382) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333745223) (lf 7896134317226884448332) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 1044916484390027284) (lf 16040911015) (lf 16040911015)) (node (lf 3375377) (lf 127557442535506) (lf 3375377) (lf 3375377))) (node (node (lf 819750800901554310) (lf 123155772080156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071978770998051014) (lf 1564714) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657386792662171752) (lf 945857082320945188) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 1335429) (lf 1335429)) (node (lf 1433745) (lf 9150485866255372320796) (lf 1433745) (lf 1433745)) (node (lf 6241804357) (lf 13153894463) (lf 6241804357) (lf 6241804357)) (node (lf 16846315731) (lf 720932) (lf 16846315731) (lf 16846315731))) (node (node (lf 42333143965709) (lf 3473791) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617327796375) (lf 136352864600136) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 990866690986508296) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283577) (lf 107764085456946) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1761431) (lf 864790095440904244) (lf 1761431) (lf 1761431)) (node (lf 1581241) (lf 9298167919530025418806) (lf 1581241) (lf 1581241)) (node (lf 942147) (lf 12348489740) (lf 942147) (lf 942147)) (node (lf 1958111) (lf 909834884116725828) (lf 1958111) (lf 1958111))) (node (node (lf 1269903) (lf 7379400270195359711248) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 9298276037806919712880) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803273) (lf 107762072190996) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309861) (lf 127550597431384) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3342685) (lf 1409392645) (lf 1409392645)) (node (lf 133603213598867) (lf 102266258800686) (lf 133603213598867) (lf 133603213598867)) (node (lf 12544308438262711205956) (lf 1004423676739420234) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 112434676557187077582389300) (lf 1098969576328478758) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892722831) (lf 927831143100301328) (lf 13892722831) (lf 13892722831)) (node (lf 12416639157) (lf 136353804124246) (lf 12416639157) (lf 12416639157)) (node (lf 68725987057741) (lf 7305739390291907379208) (lf 68725987057741) (lf 68725987057741)) (node (lf 8255135803) (lf 134152364916786) (lf 8255135803) (lf 8255135803))) (node (node (lf 101165137297544) (lf 918841538850160698) (lf 101165137297544) (lf 101165137297544)) (node (lf 125907571875973) (lf 8855355995265201438784) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 13556596748) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 990899677409542212) (lf 17249050849) (lf 17249050849))) (node (node (lf 10805813393) (lf 6715425569931664982032) (lf 10805813393) (lf 10805813393)) (node (lf 8634004080183119200394) (lf 122605478903828) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930667) (lf 945837291514511380) (lf 68727060930667) (lf 68727060930667)) (lf 3195187))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 102266795671606) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553853078) (lf 1826924) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986896983) (lf 120957419880486) (lf 7986896983) (lf 7986896983))) (node (node (lf 1204243) (lf 1008913529384468508) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 7527109350565335220276) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218653) (lf 111059801817096) (lf 139103322218653) (lf 139103322218653)) (node (lf 14020102025499227619436) (lf 8560181064089500958776) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14698373275) (lf 963882483530252364) (lf 14698373275) (lf 14698373275)) (node (lf 118210990497927) (lf 9298077857433082495048) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 120953527566348) (lf 7449944167) (lf 7449944167)) (node (lf 3318163) (lf 9003056051943247773766) (lf 3318163) (lf 3318163))) (node (node (lf 1315106069256880132) (lf 8855355968876922372112) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120960038027460) (lf 107764957872164) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194343) (lf 344100) (lf 16175194343) (lf 16175194343)) (lf 3473723))) (node (node (node (lf 9731907719) (lf 3375481) (lf 9731907719) (lf 9731907719)) (node (lf 1098979476296319124) (lf 138550948364346) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 67626206978123) (lf 9126903816) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528440295513) (lf 14093533226) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 29139004465171) (lf 13825761358) (lf 29139004465171) (lf 29139004465171)) (node (lf 16980025501) (lf 8043708256622689763380) (lf 16980025501) (lf 16980025501)) (node (lf 1843297) (lf 801722100888010764) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 1044936275599753272) (lf 1007727) (lf 1007727))) (node (node (lf 14832378013) (lf 1080981571400237142) (lf 14832378013) (lf 14832378013)) (node (lf 48933166948361) (lf 8855401037858544992332) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 91269397528596) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490065) (lf 884824) (lf 3490065) (lf 3490065))) (node (node (lf 8486322024707295297670) (lf 7084360458003596869660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 1004411580500721714) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 101162317971492) (lf 16175194345) (lf 16175194345)) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 1974417) (lf 8265060165114212745244) (lf 1974417) (lf 1974417)) (node (lf 5570600981) (lf 1004418178778546244) (lf 5570600981) (lf 5570600981)) (node (lf 2007157) (lf 16375513124) (lf 2007157) (lf 2007157))) (node (node (lf 9887797112474035109892) (lf 105564055560256) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076653869361651925142) (lf 119860458373196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817037) (lf 882780298319052808) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445854497302812360888) (lf 882803390747803698) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642887) (lf 918841538447507508) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 8043681238323460374586) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 101162317971468) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 120959433146436) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564823) (lf 98965710602256) (lf 1564823) (lf 1564823)) (node (lf 99740291179273090748661770) (lf 122604674023432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425608) (lf 8560172037099036901396) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309863) (lf 1099005860212736104) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 8929061900174174208146) (lf 100067638165556) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761367) (lf 1564760) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 101166210285606) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892706439) (lf 1134996725959720976) (lf 13892706439) (lf 13892706439)) (node (lf 12953526453) (lf 136354072559706) (lf 12953526453) (lf 12953526453)) (node (lf 6241755165) (lf 9002839845076273135624) (lf 6241755165) (lf 6241755165)) (node (lf 16980598971) (lf 9003056040948131495986) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378259) (lf 918841539252813888) (lf 1946378259) (lf 1946378259)) (node (lf 1026930679425286276) (lf 9150548936441364922432) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258149) (lf 1098989367538040844) (lf 7047258149) (lf 7047258149)) (node (lf 17249018049) (lf 1098986069003436100) (lf 17249018049) (lf 17249018049))) (node (node (lf 1843361) (lf 9297969740255699828752) (lf 1843361) (lf 1843361)) (node (lf 51132458688581) (lf 1004413777510744084) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429734148749317144652) (lf 990873288056700948) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 11363716796102272647188) (lf 113261912113206) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8120901719) (lf 122609640079442) (lf 8120901719) (lf 8120901719)) (node (lf 16712130803) (lf 1098969576328855590) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 12080021539) (lf 5570453523) (lf 5570453523)) (node (lf 16980123835) (lf 8855301945472603127860) (lf 16980123835) (lf 16980123835)) (node (lf 1135030266232520860) (lf 127552476479496) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14020102025498824900700) (lf 8560199078488010473528) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 18143888187405) (lf 1080976071694614604) (lf 18143888187405) (lf 18143888187405)) (node (lf 7896134315035445444742) (lf 8043744296414825070664) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986798663) (lf 81366679322644) (lf 7986798663) (lf 7986798663)) (node (lf 3227913) (lf 13556875338) (lf 3227913) (lf 3227913))) (node (node (lf 30239724199943) (lf 100066027552796) (lf 30239724199943) (lf 30239724199943)) (node (lf 14765629636) (lf 1826852) (lf 14765629636) (lf 14765629636)) (node (lf 16040943791) (lf 891810587452260388) (lf 16040943791) (lf 16040943791)) (lf 3375425))) (node (node (node (lf 13490069641) (lf 3539321) (lf 13490069641) (lf 13490069641)) (node (lf 65424767508531) (lf 117660629778496) (lf 65424767508531) (lf 65424767508531)) (node (lf 104576584825608357357961242) (lf 666607514057605128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077753) (lf 884778) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312403) (lf 15033720928) (lf 10537312403) (lf 10537312403)) (node (lf 516155) (lf 8855401024664405458996) (lf 516155) (lf 516155)) (node (lf 12987084341976450695200) (lf 97859890610188) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 9003002001051137835064) (lf 2105595) (lf 2105595))) (node (node (lf 270359) (lf 1080983768276009050) (lf 270359) (lf 270359)) (node (lf 12101532535098123534344) (lf 8855446073854818779212) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642313) (lf 6789203541226405904404) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391773) (lf 134155183489116) (lf 3391773) (lf 3391773))) (node (node (lf 10994736874783047434250) (lf 8264952078723155656732) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020456222074355730) (lf 122607492595762) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986913395) (lf 945863679390810148) (lf 7986913395) (lf 7986913395)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p33478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f02873c54d0c8943967d581f50ad60e32871c57503e5438607380e12102414a86fc54d0b3643762938644a14f045c85381328f8321f43e050db825a0e4286cc05f21a207ca86bc1bf027143560aa8fe684231c6c10881a4a1a7019c2ba8364a1a302f405c802aa19f0c243328115053d4336273873109f9432e85b85faa1934324209842d08523662864d0c9084210746cd50c99b6e10d4793440986561022863c4b5214542a608b90a8a18b06ac861c14102c943060aa80b1034905fe0a084eb217a0fec416882f112622243be882502ca05fc22450b18e5211a425a90b1217f06b442381650f0b1fac3c250a38366428a85ec1470d6e0fec23f450189ce140285dc46908be2aca19fc045067d42e62b5859ea16f175c2ea8534a16b0c2408a829aa16720fc43dc87d10f542c627381ad096a13f2857c56b0b3534fe1e083cf1a7d42b66d18f35082a3cb2855c7010e121bba204c61b081142a6279866b06aa115a853c4f31f5642643358456a14b06fc09a440981e21022851c4e70e6213f4811831488fb050c1fd847c8a0f13bc0df87370a0d428620584050236115a84fc5ad010a14640ff884f0f531f743d4434187a60d0284ec0e70815426e84a909980b607d284bc4f109e6101284ac5730ade1c6a116c1cd0459424e0da8130a1230cac0738408a11f0cac204508d8ab601442c2908b80e2422642b876190721d827efc1bb02713d4e08a82a09e17073c2b581f08f573f7c3d5475981520822142c5610c0e0a1428c81e90eb2213a6abc71f0c561b6269ec53d0b0934ee2f185df0a6934b60e580850401142e3a0850a9a4b349479883731e1534961bc836d1ea50efe69283bf1a560f046ab43bf9a4a34ec1df8d2c9a770f14692cd3d1a760f2c69250879fae1d92842c7090dfe1a92841c7210db1420608b84549e6f0f1c1e18f36a0ff062c0ca8132a0fb072c04582008fe720e43f9507b8316065409c477b90721dea83cc5f90bee1c6a83bc1d1022603a40fa8527047941d6376864698fb0f2c1e68c7ca0e7149429386ca9f5715d47d5507181f60592837c46909f941b63a28508a0d7173c18180a9040d41a63928312a0cf139c39684fea0cb15142d681cb010a076c0ff90639fae1e3a830d03d0e661c6a82dc74520b5417e349869b0e35417604581fe8f6b22043da505b89de070c28550598376151e05b80d4827704ec79185471f0904ee2a085431e4904de09b818d0275415e078840c85130c041444fa185fa3e8282ac0350661414e193806101820d92828cf1d079e350a827c14d02960ed2826c7df2097224c3d550498322411e0d180d4a08b20f4821c8890efd41060de903f822e04e281ec6bb0d7214d281dc5b10bcd07ce0e781f29f57073c7d5502da0723c8c8168f10a07340e41e183c11a9140e67af83cf1a6d40de2d983b7076600943608534a06b330c67083c119ad40ce2a686990b3540c60c280cca05f050c240502d87920f0469343f389ea03041f9502b998633841e78c76a05340a479183cd1a9140a61e583d11a4d409e6a28f7d079e3c7a812c4e703663e8427f90238fce210e4228842a04304540de82b90271407e35b81470599407618386c70baa1c6a80dc4f1060e1b2438d5019808e0cf280bc61b01e208f280ac60b0a6a198432450098a3240242e141d98a7e0762809c56300aa0d32037c1d700de40463c8875d91061d72807c05100e11a9e35f871a8d471a9c38086a2a01b217c3c9500b8da60f442e1500990b6220442441d5838e07520edc1c70072076a803c5ab0b7d40162d685bea00706d409a50018662170c7fdc7f110bf21d442f47a39ff61e8a7ffc66f02420a7a7fec1c703b53fee44087ec9ff3058404f4ff78036004c0404ff58252048c0d24ff38c321b2411f4ff18a92095c0ed4fef8cde048422a4fed835a062427e8787112620ea7f5c09f100f201c44087649fd31a3c34a871a9fcf1af424a4fe589de142a2e2c56b0526018c0fa45c18b8a143c2e04fe382563f6e09281a4800f16ac1e285c2800b001c0028fe281c3038c07081a48f3716147ed879a87e717941f9433b864a0cea7d4c1d104da3ea27f1c60304591e8627a83f28eb31d643d047ff90721ffa7e3cfc70f453f8637e85f311223f7e44988669fbb220440347f7864a0d023a5c74b0fed3f6e44088509fb3387c7e0c3251f813f5e44087a29fab008c08447f98ff220227e7c5ad1f9d3f4e00380030b5a07fa40ec11703491f3e3ac87ce8ea71d4c40e48538b0a1d3e3a788528ff31d3c3fc4fd1864a0cfa3cec79d11061eda7e7c85b0b853f363ab87a69f97170c7e4c8071f8f220442d4fc58e4217ca7e1c8830f393f062a883409f7f00cc0178d04901b039408447578eae20323d2c79d11061e927dec7270d113eee440879a9f7315742c24fb781ce04227dac8410eeb21b43ba4fb38236047c0154119823a04640154fb1822604440154faf8d7a053424a4fad8152033a7d5c06703e90c5617e83148c9b0994072823c8c8f193428f864694cb3eac15682a714c93eae54382a914b13ea6072861104793e9e0da811502713b860a5814d07713b167d38ee1079e3b127d3c3c907863b3a669c36b06f20dd466941d7838e075a7d2c411084636e2636cfa318da00bc0198cf498db3e8c63f803918d93e8e0188037007a31ba7d0c1b30625) (ReplayFast.packedGroup 6 0x464150517d815e0f9a8bdc76310c545e60d584bb21b145de3648498a2eb04fc0b2517388c20d1432dc65d021e112a2e8c6b102820bfc25d8723035a139c41d883d0fa2410c43982cf059a05940b386db0db2415404285ad0c06036c04b85bf10b63f5c3da884903fe08b432d85d1109545c608a829ea2431734890516f81560f9c1b985f2a2db02a48b5c315224e033211bc6c3029e08dc16b51418b761c8426181430d5e0e5436d9141090145a6416877ca2cf1b6c3c2c785111d45960a386b7059d458e0a38480a2c303fc015515f831e0674099515d8ad6456e02d81f2a1f743ec27f5031a062059a8acc56b03e5455e3928314a2ab1d048725153829a125a89fc1ad227d45462e683e4a29f15d41b1514d89aa452e0dc8504a293065c06a5147837e14128a2c143095e450e3578480a2831f74446513f896a436289ec07f20b144ee2698502a27315148759137a01a170a89ac1b309664362899c3a307e544c643785f28beb1c4422b45ef8bea1bcc2f7512f835644b63978314a25702ac18a9129819e449e3bb87e689af135c88a51258e620c5286cc73121b1448e09b81150589448605583e4a23f21ac2f9511d82ce411427f511b8b9a0d141f351198fd221c288bd10b0a0144560dc8508a22742b4040511182861abc887c3fb08fd443627f910b908621ba884c8110edd441e2e98208a20b15ac84c5103819e426c2f951018d5e11fa87fc873109d43f60ce8138a1f71b6c87cc873107943de87790f59f6a033a872c1bf1fc943860dc8fe4a1b30c54860c7e7108613fa3d4c7a90f1942f61ef83d90746137a856c05700b20692853c00f0f1542860c4884ca13f03342f8909b8ef221c2846c5d90bf541de1a78456a0df02ac067506d8e4612ec27e506981e2186c11f505d8022007408450558db2150436d503786164382108c30b042105fe254817ea05f072c84f5029865642827f6c4e71fd9400618e9000a04f073c8725025839e429a7a9c3091ea50a160e48284a0170dcc8464ff1839e426a7d6c1cf21b13cde86490ac88fb13a423e489b8e5241ba44cc5412015225e17e9024912b40a4813489389e24302444c4e92179221e1e48f3686830ca41a0475986061d62441c4ef20d9220608a907690fb0bf48344875863a4152436c5af20b92116274902e907300f47f841d9838e0762418c329206d074e0e381d2840f0c0c10341fd839607f2100c1cb040107fe0e581fe8fd706bc7d644ff89ce13fa1a3c31f068d0d3618f834c85170c0414541e9839207a20f2c1c903c9079e0e481e683c707240f14209860608221cfc321073d08be0e6822e86270bf4189431185fa0c42187c2fd061d0cc618e833086930c7c1a4434b863e0d2a1ffc32307fd1206274848087cb13b41f2447b89d211ea3c3c7eb0f0d1fa63f587e88fb71fac3ed47c58fd61f123d9c7eb0f651de63f58778831321140c44783908a1e0a40cc84510311f7642288308eef21143bb47998fba1e623b6c7dd0ed91d8e3ee8762801f20e4007482b907220aa3b5c8390ed521ae436886a902f21b440b480590da20123d7c86d0f5d208643e88208f7b21f43de482790fa209a401c87d100521ce4448886905f2224417481f9112207a3e9c8890fa51eee44487ba9097224c425475591261d52416c8931059208e44988229023224c40847d191261f423dfc8930f7d21964328872906b219441a47cb90ca1f2a405c87510151da643a87688f93220c3e44849910221223a4c8810e911bf644b86fc9123226c37e484f912a1bf2426c8990df9212e44886fc8a33212c28c4849909214623c6c84f0a311e2e426851883131e2c0c447898f1206223c3c78d03111d563c38188801f1d5400747518ea2003a3a6c74d001d1d263a4800e8eff06b427384ff107a22243bf814102ca221c35886d91076224c3e8824f059943ce1ef83b8a1e3011c3fb42cd85fe0b32167c2ff059d11fe274847e888f13ac223444989d61122225c4eb08950f8e27683e287cf13b41f3439d86420e721d0c32107410e6e190839a89fb139c27e44f989ce13e227dc4e709f53e962158fa4a1ab13c486a50cd8366433219fc325067d3f9e2788fe68a1713bc2855099839e4262840c4f321014276195909ca1df06c483350ed8e623e8283ec5af20f9413e194904ea0af186c82b50eb8a8a076a7f9c1d11fe5407e17f901ea0270c7c8095019864a40627d7c4d11f5d084e185821287ef13d41fb433d864a0cf2248c4f109210ce6192833887770ca41dd43b586520ed21d9c329076519360e8864c87e313d41f843ef89ea0fba1fac4f507e90a76184829c85430c2415042a386120a8a202c32b08090b5e18382d683eb073c0fa41f1839e07c20fbc1cf03ed08e60e88238847b074411e440d86561032203c32b080d07be0e781ee86c70c9c1b1445989e6116222bc4f308ad1156279845485370c2414d429f86120a7a120c1d1048108ee0e8823a847f074411f4365864e0d921b0c32706c10d76193835c86bf0c9c1af43b786520eda1dcc3290771102e195840a88a313cc228445389e6114a24cc4f1093112562788494892713c4249449789e2125a770c3291dc1141627785048a0713bc281450989de1422869c32721a5433e15e90cea12f0cac84b4fef89e63fba80bc1d1202d3ffe1848ffe8b8b073c2e250e9808e)) (q (ReplayFast.packedGroup 6 0x104c6d6530b849a3612982c0870b564c121cfc5ab073d4c2614681f4a42f157490b53078ab60dcc2c2530587920e7a981c28d04794c0608b8452a5ff0f3c19852fd86ba0d9402e83909f97021c2d583c91f960e7a97dc039006631d2910c26d24414be62a5804103ad4bde7e18790a5eb183c979c48321392e962a580411ff92e865d08ba497631ed43c74ba197622e82978c2710c8d2ec62158bb0a5df06ac8ea52ed98ce2132975c0db01f94ba613d82b2a5cf1e5c3bd80fc90ff1fa443f52e58e561a2443f87e906254b8e3958312a5c314742968642a38306bc8e052df9f76079a96ec5270a3e167a96dc30706121844133823aa5b30c1c184826924114b5e10f859ca13f16ec84f52d586160c1411148998b5a2262969c47307414b46952927ca59f0754966d00d0b7d4b2e1b9900ea593021c1cf52ab8ab6160a611c09f2386001a5f5cbeb255649ac38c870706160c1482485fb04452f963d3876b24f91ea6307908e8b5f16bc3d4907c8feb00d419887f50ec601c25ebcbe50a7e14f45eb4be59846152c5f245818e9e1602963c8590f320752962c0df0e911eae93387ab0eb14b0e2418404a58300f492e52b5a56a075a95fc23b0472149c00e81f6a57b021404d52bb8e9e160a95cd26106614ad601a92b4a56f00cc0eb92b586e60144959c79725631d8403852af806609340ec45198a321612956c5ad10914aae94f8beaa553004419e52a7802a1fda952cc4502c22f02951c53f23660762950c549049a3ff2635d01103ad319e27680af031131960078796981b15d403381f69817302c6068c670cfe3192606c6830d0231aa605cc0b181a19f4607529f86120c2c785529d8b2e1a728e8d1d102c94a6e2a790f0a533021c3cb876b013d0d1e2ad8346a52f01741b15295811616bc1d05293810e027a948c79510ca18da947c60f0c854a362a78338a5170e1c944c04506794a1e42f85bca50b49e404d52838906138a940c611047549fe8e1809ea4fb021404f527b8b5a34b293cc7690f2549de1b9855b00a20d3293ac551067d49ce2b48362a4e3027c366815b05f549be1c3854f067d49b6307909ca4d70c24185926980b607ba933c5cf0be1499617f86b11095498e397916b835e45aa930d18903ad46de30c91b6a4bf1ac436d52119b1e3bbc12b8deca37300f40e941c18382142a8d0c0af237120a608b8132904712843578723035a47fc8d04817836202ac90885008de702ac4148823102e20ec1f386f32481497603890111ff9496e0ab86c9092948063919200a4b31cf43505257816202cc01551158e7a445292ac14b0292494e03d8077005549468938312a49f0504926c6b10599220e0e18882a49719b415152498e46128427f524783823f92922c7312481490e0d891cea48306c4280523f8f821f520b3c4c302cd1f4e3e9884ea47b43e436f523b90d61e0291cc655051548de91b8f010d023e7a91bc67d0d063c1291ac57f158148ce2bf8acaa4631abc87d4f678ca61a2278ac3bf110e3c541e78f66a45f03bc07581a4a45b12dc25c849f145548ae8b8811504d204d2914caa714da46744f352278d5e129c8414fa18d5e1cc40a38481106620b43f487db110a3e8480f82490db148962f280c107e9472e08791caa4471f4c3f0512583664492910c6110c91471e0a184a920e1168e42591c68b43168428d85a2a06306a43bb87832061487604b921ca43f02ac90ec1a92342486e7da80cca433043c32e81890f860a223c4c7890199484e90981510471485e02781e8a427405c909823aa42b06b48d04ff3847e3fcc30d8494a427186424a520589664812908c3e5241f205c420520d853619a411f520b844e407a3e2c10f0f8948260728238a40f048422b5205a10643e48775203822e115a900c4fd23ff43e436c47c589d60bfc32e822705121f1444850fb8e4643ea8fec32b0652124a8e5c65d0511459e2e6876f0eee204443791ca902b0e8c8b3444b889620528fdc10f0cba42828fcc1510349442688480cea2cf1bfc3818497032e1e820b3c1410d62459c0b3477f89761dfa8fbc11720ed47d6112829ea3e7050c23f51f1832e125a28cc74f0a3146b61f383e50ab646b41d051ef828a0b328f6c76d0fe947ae100804f001e1e9a8bac0f722e91fbe3a787eea33706e48cd51e9808642b401551e7a1f213f28f2c0450675478e7d5838ea3c3045409a51df8e6e43928eec51d0a5a19228edc54d0c914766417883ca3af06e426a919aa3ab0c548e9c16723a31e0c3f3513b8e6e44ea8e7c0ab0199135e39b84d6a39b05240a5802aa3970f9c1b785f2a393183c84847898eea1e22409c82f1025471e43385f0a38b154432451c38eda218a8e0c72522d546fe1ca881107c946f6333871aa3770e548dcc5d307c946de30a871aa36b174c10351b38b0a46c63a78790a35f1f9c4218500a35b1d5c3c551ab8e921e3c7fe51a98152173c84f51a78282059a8d2c83f10060dfa8d1c7110425468625d919f8e4613fa8cec1410d620b3a8cdc7410a1146662a88fd0903b13cc40e51978e4a465618a86db232721cc3f04805900a21028b0c10322c1112e413844a8ecf027c2c2874f0ecd46460d990d8a22f445c2f8518f8e9e21728c6c39307c9462e0c2916aa3131e643fa51879f6a14028c2d04b0edd460e0ce8130a3031adc1ca8480a2ff) (ReplayFast.packedGroup 6 0x1dfa9f2d3d300ce17949c753e38932137a9f0ca850556298a050c0a11f014f7e03181f49c230b0c2d04ddf849e357a6b2ce111aca093c6ef53dda0d20a8a9edc05908b10276394809ca7b3133437753d79c2e37f41bb8c92a7ab055c16b53d380ce07ca149c0630525326e6408c9a99d70c4c43f868a99a733ac6698cc6a7a30b4411f53cf8e3e18ac34453cd844a096a9e5ce1f049237826e6c24f1b994f269d98d0483cf1e940f3479f8f3e1ffc8094293852607d29e3c3691c154f169e293c7191e0da464853c786e20ddc6fd535983664d629e2cc951c020db47064805900a14029e1c74b06994f060188c8ea77f039411e53598e6246be8d790ec81433bb433f8f84813b11b49ac850080070284001809ca1670e1402e93229ed342cc2804d5d9e7e3da41e18d5ca77b03a411e53bb80ba0d82996d32d06614cc60a480f2a59f15149675329a66e4ca22d7c3210b5d48662759218a12f16c48795029a12e40a2800c54320014b0638f9330a463128491847ab8b9e1eaa935c251258148ae15b922aa2db06bc8b64ff1a4d63fc29c0c1b127011a9e18386a698cf0c0c63351bb815e46ea8c0c147230143660d890d8a22312a4888447d895211f244dc4e711354ede2a593b6a5f7010497d51578356455a9dcc1bf207d21b60e5886c9f5f13c47d753b780820cc29dac55b0aba393a9b3c53d26cd4ece04285ad03fd4ec624183b8a75f038408453ad874e02ec1f853ab808615441c18fd0a40f19bc90353a98aca159c38d53a78c22099c32452e9848a4ba2945c54f25154cc62349330a74b195414453a389fe483c1f353a18e5a16ec91ed23d24294e7e0a68494a73b15fc483539b80ca0d7a9ccc195031a05ea9cbc5b107754e3e2b68360a71b01840d243e381560f8a660ccc1271a4e3c1b98f20a71b4e346614cc1a72e4e346605397a71e3c229cacca118ee33848328c92a72715740f34ea99d524c2e12582571d6d3aa69858db49b4f3aa4126824b1b4d3aa66c182571d513afe9c98ebf04ae362a9c9c24d049637229c8cf0f049a3a529c7c37906da3d1a9c6ccdf06d6333a9c5ca4f08ce29129c4d1b7047d4e1e27a80b703494dce2319372a70b089c12e516f8b9a02ac3f387e50eee2064435916f019d4e0e6d78e1904ae3dfa2eec5dd0a69205626383a3102a14240c5818f092e1c2c3d053818152486c87748978e62225a9bfc0ab0b9a0f9a9bec6110c854dee047848b07714de6381870b0ddd47e6399869c912706ec449925309e247e29bbc5cd26894dd61608134a6d71054216842b26d6309a9b9c7291ecd4a9e28f92a6a6e3180c116534d84ae093c5e84bad975a4d345e24bad81ea2eb261dd33718754dbe133823ca6db0ae409a536ba66e307a5d6c47317594da618b82c4a6cb0b9c11d531b803a4c6a9a6cc43085a105461d933718b94ace01183baa55b00cc9af525d851a0b128c3c193034204ca69ec033256531ae635807098af3eec3ad48018ec62002627c04f24b930ce0e58539255911ce2398bde8fdf1fbc69e4bf1805e402a239cc5717e211cc8c38c4f18660f441e78c49269a3072619c5ad007214fc27784f126ca1e5c3c9876b10be49f42e1815b0d9a1384619536580724d7a8c3c3bd17e200e4627853f230e49f49b0c76b0f2e075a8c3c47317e2313c8c383bd189e30ce01c853f18924d846198862a6c316b426085c2a4c30c5c1115187877a00e429f83d3183a49848c34c338f32075a239c47318ae30cc1e485ab010e4d84627853926ca075c5ef536589de13c43cb87930ed64d929b3c37910e94d9642f809f0b864d3e0ad934ea6c7157402781e6a6c300e45ef535f8a7e075a8f6c17909de13c49a8518786620dd46214c8b83661cc418990232199317e8f6833088e72f142398c492672317c2078c3a98bf31a420c8c5e986f4ce461d4c3590320f9260ac0ab03622f368c380ce97974ce460f4bbf81ca08fa239cc4f177e2f2c6248bcd266e0f5c2398417187511ce1e3933709de13c460f847316f612cc25a8b7d05f228725e6d337186a30dc20b8c1497970f6c8744bbfa66e2f2c5df8bc7179a14e42d58c8b101e1e645db935d8072075a0edc53f03b54d6e30880e504da08fa1a5c0550ac60d2a9acd0b30d153fae7f583a0a6af0b1c17d535582f213729a9c611047d4d361e9934ca6a31bb426f534f8d9a137a9a6c4f109ea0ed41d980130a3a1fda8dac0af23694d2e0d68769a68613fa3afc7690ebd4d2639785cd035e4d1e88f8312a68b1cb48779343a21617ca3e9c6b70fa6482a9a0c72f0621447e88f87e4a67f464c36c533d98d601d299dc763201d4ce627984f126694cde3079096a66b039c20350578656415a999c05d06bd475639186dea317130c04b81a90e42462c8ea51958e4a1abc8ca514f80ce453a998c4e7096618a444d90b30d114cbe39d86a48d4f1cd4353532d8fde160a995c6830b094ca6917908ea293062c8a4532780aa079a969c56b2611322e04383c725a53206640824d049e31fa640cc8104ae322a992c2c724f54c8e2b48360a6330114023931919094c8639d869d263f1c442fd531988424c6298ec6bd09214c6e29381f49073071c41c5319808a338a98bd1b103ad4c4e02385512626108420a8f78a62b021c1e4809aa6274c346da531189b60534272530f89b613940a68498a61b))) (q (q (ReplayFast.packedGroup 6 0xf927aacf9906e63d52a6cc32729b12d2639687231691282625a849d1411539655d8ac5095e27baa5ac4b52969538ea6294a51dcd538622e8ab6a9bf3b1c1ba8eeaa967152ca5948058e5220125a2c727168945f62e9917ca9bb15149ae54db8e7a491a119c66904654ffe35e93fea7d719bc9f553d38aea4f4a9edc05d27b552567a994c4a7cb52546d3456f8ade4f92a26d44d294953662b68534a9af3bb468b83cf1d8d15962b2854f0b3953562438158a9a7534c784836f1e414e3e02e938ea9a70da41ba8f46a9a3350c7ac83c31e39533e70b8d431cf205f47ba4dbd9e6e432421584111b79533621284231e49532e02d94b0891f023c2478158a95b532ca568d72a997107421a8d68a99300fc0208d66a98f15bc0f8510d8e5a44342f854c594f22a5c1558a5aa2334464a4454c394f2225c54954c1954a29ec1558a5c9947419465154bf94f6225c55054bda23244b2a5dca8314c20aac56154b9836606b44f15119a232521aa5bc415084e3e3a6dcc42d084a104c6dc54b5893a27b2853c055214d404680881d29c4710447115189974a46249db4f9f8a7e3e7aa59c5430a7a38ba79dc53f0a8a152c79d54b18ade07caa57c56f041a07ca951c55d254552b620f8e22a95737fc6b184211c1152a61398132a94f29e454990c7a18e27929f0d3e1158d1da63968768a89b5134232846d1565529685d8a96a9473b1c65c83791dd5528654984b513c9527e54b84691525527629c85431e61526e2a285391c4d52661f4903a9f273ec409c4ce9885233a27c5cf8b1e663cfc2098f2a9f173e2c20884291f253e2e7cd841d1f1551c630d9470990700f4641549780a2013c72754958e5a4d0a88fc72f223e44baa49c14125dd2c7e0a18141163d52460088de8a91f48bc203548d9b4e15fc9a1548b8afe17ca0bec53f02f952263978312a573152c95c54878e5e17c2885d10b0bdd445e3969116a04706cc398850120464492a42c63f0d3d520e88c912ca90306340ce80d4888f194c223547f864e0c941c553a58d5e050c257847ea6e7147c11f511d837e1c0c7f24f698e52118c7b493729e2f03ec1304f15832a06740488fb083074e940c182cc910f06c488e43cd8c5211a42599200877f0efc78a888707a20f3478b51819902460287cd0f91aad30d661a87e6a23b025c25c911ca8fb01540f4547b8b76497aa3cc4cb22a5201639588049ecf21fc7b354779dd619f477754759dce51ce7bc867f1ee9430639890c0a8e303c4205546f81ea09da9fcc2e127f151b639193a2a8d70db47aa54699eee385c66d80330a8a394463550018b5a4002a33c36b2555201638f8b4686ff20141bf54658a5614bc2f34de98ada0d926b8cd71049e37a2a31c61104792d16394872b168936361268d8c99d71cac675406f806601ba728c051009e3942a30ccdb1e860dcc7ba545f99b63c741b68f42a8bb336c78e83791ee9516e2b6835ca8b3146ca2c544b8a8a4cf258ac2ad16292dae395872f16d52cfe59f845f2895516628e85e6a893130c2578b7a8e2f1c6438587170e065122a2bc5b1076d51560088108a8a703b41688238a8a313349bc544f844e472aa26cac308c22adaa25c45d165d2cfe59f846b164d512684a81f6991712d464554478a66102a80fc225203d51160e8894327aa24ca7f6c4a302863fb2a21d2fd071151068dd943f90321f9aa1ec5650b3950ee00f8360a87306ac1894233856e08caa1bc2ad19151a260d5887d10fe1a22a1ac5270a5a179aa19c18d08a9047614f829d023a07caa18c7d905991e162608784a85f0504838542d839e074414e542ba4ca1ac4a14c8850db1509e27591110d5e213e417884ea84b15942cd54238fce1e0c86245dd8bc21772344c71f0c521a22a10d20327764ee2a0fc32b064e1142a0ec7030e22045c34e860f08a93f7e08a82bd1fbd08ce11991709bc7093c6f1541b8d6e051c23f54199c1e0db470254178c1e1922a0ac27120e9504e35894118c521b62860c1b32181503e31a80fb08754fce22b93f308a15036847849895cf2db43188ae697132e243188af2a8173dd478e836b1e8550268c0881323750f9e057810f07cd501e35781430f0b1b643c28164a80b18d45295403897a18d436f43e7868a19741f354019dd63b4c1b58ec6a7ff13448a947d389d21f4a9fec7290a014fee011801d018548f60bc8c9aa3cf048415151d5a3ce475285fc7290c5642fa224c10f089142fe25d923c8fa70c043e94ebfa17e13fa6f3c729158d359675f8d651bce38c264dcea91c3e359c1278de082d705ac64d53f9848209da6f3c24f04ae379a9fbc79f264d4fd664c824d195d112e39184b309f90f9e22583e6a7e7046c205474d8eba1d329f8c4970922054484750c1897243048764da78e5a14026b2cebf1add34966d38d6499a7349466953ef86f20dcc6fd53ed992637f41bc8e1aa67b00cc99e4d1f9fae34b268acec51a3e344c1e08d148d9f1b3c42553eb82420a8296fd2df0f1d1a3623586290d194fa643d8686a7a316b47e985c2a573010495c5287a50e1e4a7e9c85b10c63f5c3cc8fd303ad4c9e2b19326a6c30dc47a34f9781da4f42659c1ab10f932267cb8d53079e3cc2640c82f0fc11896312884882fb00e49b092bc82d73204644824b196505a60b4817d02d54f9e01e81d6a16303ec858477f8e46) (ReplayFast.packedGroup 6 0x498a884c0ab22124dfa240c4ff23b21202af3c3a927e151ee390947aabcb146c293864aa217442c87755e38cca1a92af0c5cf26871cb49a1953cabbf121420255dd8c522952ac8d5911a952e26a028b88927b24fc49e802aaae70c9481640df81be55ca5d8c0df176255caac8cf25079e3e12a0fcf21079e3e02644c71129960a820e0d5c703723f94380807b03821c1c2778117283e115422b805d1912511e0779447239954c6a0c8ea10496368aa8dcaa50afe2a8a93cc3cf1c39070603f81c09aa310442148d5098bf00e47fe92790131000e62f8002a09f3ddc7ac83c91a853cc6292851d0b353b8629585230b35322606981a4838306e47f2870722961354ae394e909ae13bc0e08c891e620ca40699531291e47946de4c89a3ca40b4aee41c1a29613540dc8fe50e0e1c0c0e095c729d2135c27791e501a616846448f31291e3b82798c2f30c8d3b865528ee11ef25644314857f15913b867cc8f31083a3e22644c0d323ca40b46448329209e146c292852707663b842028643270e54c4093951aa09f479481683291912034c94b958f076a413c1d98023034a14742969531080e049c321951b85e65444a6b867f2a355776aed8b4d08be2d52aedc45d08d62de2aeccfef1f55575e90393d327d55756156862b04b9574e332829e9627153c2b483810b3d16f60c487e7109a574c589912d0b79574e392871f05614f3e2a292cd29b94c1e2ae8582a5bf0c1c18482650471475602193af02de3fd21f3c5d307cd46c62d685c2a14f470c93e4885839602143a448778392429a3dcc4f309ea0e04ae4450f8e4647520f3c0850f72143c28681e703fd1ee60eb87b90f1e14447eb81fe8f7f14fc95691b1260d1ee696f81d683070aa411386550d621c7c31581830f7221dc4429385279e109c36c450b8372142a0c1c7bf0fa2060aae8c4bb035a48028f9c4a7111145a625491f2905f12a48e39169111120964178824ab9f0c2c2f1871aab9b09d41388134ab9709ac7ff55c98ad20d72acfd5b90aa21414281818b0e7a4a3cacf55c78996452aadcc7372b71567e24a86ff0a0505560aa959eab8b045cae1c1b5026557060a695c08daf56cc36b55c1836a05eaadfc6d923264b8aadec701210156ee1f795970f4156e62648502ab6f0aac34455b58fee40b2ad9c88f0fd20c52ad8c569252d41de3319076ab5f0e24ac2838eab5b15342fd55ab90b64012ad4c5510671569e2a68642ab4b183c840553f8e061c04a9f55a38586088aad0c34f23ee1c441f7559f82a200aaacec2c1026d566e39d871b2a2a1b12accc5d92879565e0cb83eb093156562298451033a1c441fa5433a9d2198ca195533aa6614d2ac9c5d929e21c6a17bc2f709b947c61f783f10e1647c28bbc15722ed56465aa862916ad1b1636086c50a69563e05b83f4ab1b011c7e8558b8ace199c29a558989064ec42968404ab0f1b4c2e05585808a1fdaac1c737248d56060bc8269021155fe39d85faaafb1cecabdc6630d3955e6022838329f955de2d69136873b13b4274839c873713b427485ab07350d1e27684eb068d0e76043839caaeb039c01543ff8e8242321a4c0510691051630483fe81133f5c0448201028a1d22ab9c609045955c6341837b0b1155be243840b080e199c901556d8b560e82ab5c799255955a62e684b52695559e31c863d0bb9559618486650e35558e0339564aabf16442c58534a833557c12b824d1b014fbeab193ef283155962ba8360aac73264647836b192155863358456aabf358c1278ddcaabb0424099555b8a4a14742cf5559a36e08ea573d40515cd555e6568ca906d2329aaaad405132618c449554058c525012aa9c6170c261c6a22cc6670e36185c22c5551885e10d46b6554f8ad607d2aa6c60d0c161c6aaa5c2710d3241d27b3c1af0e563d9c18951ff8b2e17ea27cc723096618d435891ff09f1441e0579106aa93410c3f0830ea35f1cbc0d991aeaa8f198432f8534aa8b17342f85251835e4942778cef11df610747655103835e02ac39785cd2205550e16085a0aa830af47a9553f869e41dc0ce83f4aa77165c9975251a4a2033a9f9c58f2a751ae635e86b90e1247e431e93f306aa40f2a9ec72d248154ee2ca903caa731ccc3775537869e4892a9ac727248220fc420887b10d61a146efc6f90be533d667a824f19fd37466ef8dd0aa6700941dc55319fea49542978ee0aa5f18e48fc552d9d163bec1268df0aa57198c22b407588061262039c075000201caa94c73d0a05549e2a78fd0aa4b15c438d55238c62546aa90d07f02f551ae79a946b19dd547e39e8508aa3b040c07f830b21a206940a59160aa37294c31a8acaaa3315fc5285517839e084aa8ac017003e0202a89c1af2979468e8d182a2aa2337147c6841f1e69543e030835eaa1b06bc18a550b85de088a8b7c1af0e5e45bc18a548b8e4e522aa84c4a707f63e3aa83d2510199541608a8130a5cf00f49738ffcaa07183c20245998a4e1662a1dc52b28755406040805700ba0fd2a7fc35d06c601843d054fd80ba0202a7dc047067553e62d983b2a9ef1c2c37f85faa9eb16342c9903ca91b1c9ca4653dd8242481c7f793d327b953ce1868222a9e316442c5903ca9df045415154eda36a468440c87b0a9d706fca74c73d1fc9539e2b483850b39319663281d2a6971cb49a543e5830a)) (q (ReplayFast.packedGroup 6 0x245245ad66b116a3b7422d895c916b3b74b3583c31226477c76e89512cd645541e18967125608944bb88b512c259bc39088cd12b61abc275849b08be138c7c5891f219e24b432e90ff210523364aa84eb06520cac8bb948d126e233417f81410d62117c0d48963219e47ec4964955815602a44aa43c3864a0c9c19583c31a623c1c1e48d231a510f0e193832b1a723d041e18d4f088234d24a8cedd08ba117ca7589509a4711046914f07864a0c9c194832b1e0d34c61e783c11a6134e6192832706563cac2208f0c92270bf418188ef122534c61938329065634c42208d389f1755cc4b14edd8de623ea4bbc325064e3b724abc97712ae16ec7c54f63864a0c9cb3a491f864a0cac8648635020a247a7a0c32706520cac7b184411e81488e2208f0e9e27050cb214f079e26110478351d1a3a254327b2c09727013b7603f838a9d7319943504ea18356050c0b24e998d5e1c9436c4e83a446493a495c5310a420cac495841108563a0c376864b04ea09ac6c34e83925610a42088029064a00641958dbd2b023ae2495c029064a0064195892b1b7a5604192832b1d32104c750492b8a621484192832b0dda192c13a826b1b02105474c419b83361c6a492c665053923ce13d80df0f6e3f0c2b145299fae56aa010c925064a0c9ca05892506ce23cc01085210a5200644954ba586020bf4157492ba5ae0202492c925064a0ca4a6849259c2e2e944928e831256233448f85310052148419280190656042432580fb0dda36fc6cd84171b6d3a0e495802900320424a04492b923e23cc17c8e830a62148432549259c2e2e9476e82f90a621484325914d1eca24ac4929409096651fcb304f6591e63a0e741812d28113b765d285310052148400c81091dba192ca044edd974a006401481092cca1bb4a044e838a6200a419283291dba094c1228ebd1eca3cd411f93b7058e1fb4b388e829dbb14c401483250652585c765823f276e0b1c3f68fd71db9585e745824d1df53b7676e907d1cd92e96b3b82430652385c5d287970fe6585c9db5677864a3c72b3ac5970711079e01c81e6ace700cc2a292cd03ad23ce192832728be23cab38cfd720f951fe01480192c4523cea3f88f2acdf173c2e6895592260fdc4aa55118a8616fc7fd8874a8fb1c2437f86a08ac7158ca3e5409864a0cac86495109b8b371420f8f8c893f127ca04566d815206c4066521b8362486c27f51d98362443249fc32506520f6449f5111897606b4391845b2222476427e493faae624fab35c32506520f62b34c5ab10ed55ce194957291df08544774de59c5a37941248df2a63b0ca4195931ca2a3130425988d6908b45444098844accf025c8d35665864a0ca41ea566381f618d43c2548d8996597a8b9c46d29191bce193832b26010fde2f283f6868b0d148b984610de50fde193832901820fdab30c32506563e1c797841d1f29597e0a691fca30b490c8c291b4acbb4d4c83480ed1fcd50a635791110e3e18a44169428acb70af48f056598b764432b2bc4c1143d59560a3848086ff06c41bf549fa93e119c2358ac2a6eb045c9ba54e5ac2241a486754b5a96a5392246c71b091a580ab29c6410d455946150964f8ae219bc94b564d9fea05eab25c153012159264f2877f14d5591e53581831531591678e8f79086a36b2b21c1ad09463afa87dc4bb035a43eab20c5710cc64a5aa98c5d9271d5066a0c9530ac7f183c325563d9b8a35ac1268d88ac771ccc35256398906137aaecc3f32bb158de8f380f11fdd58d639e90e0ac673804710841f1ad558c608d960eac5f183c205562d811a16d279dc7110e061a92703cf3b2966381c29c8e04ac5718e431e8534a5771e4428892baac53389c33f8e28ac4f06d4a8e81349d930c2c05c808f03492ade234845b156d370e76484131da1368e6d184251b3935466a88dc30852372a6a8c42b086a3e6a6a6cd511a9a10746aa56258e9e4c1ab11c179021158862b8866306c938dea0f8d469c6b38dc33e8e34ac3f19f4726409b810e026a996c53d0aba4cb2b0ecdf50cfa37e2b0bd6171eb1586e4d282ab1341586654182ab14c1585e1e18d42ac2b41a47ff56138bb237a2989c33b26260ce2b08c1172c1f198c22a511b8156118488d920f2a7958360d684a309fd46968d28da6ab271cccac953fd83624ff2b05d14f24494d9e08a93dea3cf19bc8f347ef86f21fbc9b35531aa62382291fc48328e12f965f2927aa397089c905923f23954cae2ae932aac13013c03843fd80a20c8c3a5874907fa49daaecd5d921a557f61e795fd1d2d581e2d98489077158162c89546ac07554c20555ff891253e2afec3bd07a20f24afe8eb11b0a3aac87890e90a3e3adc757841325e63ab2afec3c907a20ef4aff801500461fdc28e95fcac03154432555ff9d5e57fc1e483d1082a3ab475895f91d5557fe1de83c907a214b428f87f7002657f675784151d623aac9d88eacabf7183cafcc4830815548e1219522aa831994aa055f7a24e032aafac62b0dbd57ce28e852d0c9557c60628222a31b1f9c40c85cd015646341ed51bd89e646f2abad1b70481427e390909e8303082c0f940d1808655d2065c0cb030203426efc7270fc61f9443d886b1bbe1a2aaf7d5ef0866109c71455ef9c5a10b471255ed8322067c099481f903e20f2af5c725028612bc97755e98156) (q (ReplayFast.packedGroup 6 0x20643bb849b0b9a57a48b78957231a41bc9bf85f307a201ac1a18579071e252a1fbc3f711fd357e39d91fe9abb0be44c54d4f815649426a6cde11bda091c6b34d3fa31a543269cd135132114a60d7948887ef0fdc8a681d121ca1bfc0e788dd0e06084c0cb82d70e7a1d1439b871d1186243c260852911d6130489787e110e6242ca0988e6911312a4444452991ba0fdc10c83bd128e23644c88529127534d626383ba87ef23741fb88f49a630674109493985460b121fbcd2f0a5e00941db85231a6106e60dc947909960fda1cac6b109560e548b148db9272233c46d88c90b7630d60d789569273025c0d489390b9a02acaf4909f129124e64b8918b1281234e49c82e71a6a234c04b81a9186a25c44b495eb128134d645b88bf117245044534939927222dc45c88a7116222bc256895d230244b249cc8d3012e06a461a8969128224e4256872f292530d62e680ab2bd203344a191bf0edd234e46788d3119217340558395035e30d48964d31802e56d2697c0c10bca545a010c65d004114a635881410e4a06ac8ab9493232e1f7c3f087d110e60b3c82a8529276534a629985230c95348e2578e98997b1ac439081410352598a4b0c15712c132de2ef8212979b0b0c15f8646971b1cac9284b3d803206ec081925701a91b7e23391ae8443198c9018117037a08841619041026a010ca7e46dd8dbe1bc436e4b23803253c483c474d8e9a491258dc5e528ad2c5e0d985cd127d2c4600c873b0b2e432a4eccb69142a12bc5b149c7a29e593c7a949898bb632224b6c55d0a7e16124adc7110e061a722bbc6610aed25568648f371b7a37120a3c01905820b0c4aa896d0a4e14cc27a81a30e761764aa69553236e197c30e851f207a02fc05d91610d86261c24d86a92c221b14a7582bd054a02dc05184db12b617ec1e985971936262486481469313225c56c84672c89261e0c7819702f525b64b68987131126360228080828f263417e8993171e2c8c58589d9162e051c0d7822724322e324c9c725267e0c424c6cb3d15ba2c4458d91cb168126262ec873b0bf600642ec80b7017e068c27a869320be165c2c5859106c60fbc2d995332abe566c00b833d11e225e6a2f897792f225dc1b48cce930f00644b689550bb21cec05b819d031e17ec2cb858b0b22256c1d2955f002e54540998fd102f20f7a4b6c5d90e7602dc0d1819d031e13d4331961120ee54ac38d83eb12da005c2919515105242747e8848507aa005c2918fd1205a23d24b6c019033a54ac1ac96110e7613d40d185d90cc61c6c83b8955016e02fc05d818f0bf645842c888290d8a540400a840a92ab176439d81a309ea25b433196112aa625544c380270815261e00c873b09ea068c2ec871b05860b042fd897d2b260bea4c0c4bb112d25f600c86c30d8e557a4b6c0190bb21cec16080b7034606740c784f512da17ec349859712fa564a4b6c5d90e7617ec00c896d0bb20b0c16080b7034606740c784f520be165c2c5895b074a0bec361955f12fb005c01395152ab925ee66e83711e8925e6661897786e20ddc7844975884a108c2078f2c92e712a426084b5171d25b64aa85d9017e02ec0d184f512da417c2cb858b06c60fbc2d983b892db1764abf496785860bea4b1c1ad035606a44e3496183a21b2416b495d835606a4458495b8bb21cec05f83ef23fe0d8a4aac5d90e76068c27a895520be17ea4aac2c305821af436482fa92a3126424986bd09c9253600c819d017602fc09c80d1026924fe3979346922b0dcc76149038e764a72477ccb706d632f246bc36d06f23b5a468c4b5285d22d63999484909f02ac5e647c98f921e423a6cfb50fd51bce33282a089fb1c8c27e45318b9a521a290c6291efd12466ae8d3f1e320f246974021804220948f943f78dfe1422014c4ed00510f963a680708787194c427888886573534693402187f6112200cc01900410ca66af8d79049a35f2193c1b121e90c9640c87dd072a0f948a140298ba64bb200cc6f307862344a948531116a00644c691510052261c1fb83290e42062c19391fd12f900a629883c311a254a4290845d1ec6253200cc53107862344a9488b511ae1484014832500320cac98e897d07f612a479489030852042431f8f8e86530f0c46895290a620fdc45a802900320ca419591510e42240c08482c1064e25f48fe8491032a5734a3e43278a620f0c468952911de22d446b8521064e0cac1fd942708863d3a468c3c3228e14c448a85208a63116c290c8b511a20f0c298852106520cac4a88975110606fc284893f2a3e1c7437f8737035625e4248897b0c8625cc2608629296e501a4a8c8b511a20f0c014832500320cac25a890302122544794842904ea3e3a4a8c019116a00a446884b5120604241e183250822104c13a8f3892070f0c192832b11f73e946ce84151e5122d645a88fb0786445422d8902916b22d44a8895492af1734a5e495588b60f0c2988521064a0cac22f8dbd1312141c321495188b60f0cb2f85310a420cac082864908be26244c0850713265554a8448b5878614c42908325065622d44ba8507229a45544bd864312ad24de2078d98925b370c21484111de924ae0ca8134916b11a44bc43c39dba0f0c45a491f8e4a494248ac45f1311244e087875491df0bf418188ef1229233639785f287ef17342e7896d07ee) (ReplayFast.packedGroup 6 0x3c057c2f10445003e014800f015e0ba40d488e711c2427c48740af80520fdc2f48dc2801f056c014800f04520b6c17380af03f22524397950d0fce1e0c783422985ce22fa007c00f04520b844554229801e1b340ad80af85b60b841ca8920801f00a43908961058e056c1fb85cf06060b6c4ae88d3001e22dc45c88b109da02bc0a186af095e465418a88450b721f9c3ef87dd1032412c425910122fa46d42af8228801f1c844b0800f093612bc4a189691a7e2562007c72112c20b1c00789431b32050cb3142298c0a16ba007c3f701521c842e781c52a26498ca8685b7012602543f387df0f061ddc40c904b22ea1fac8358209009e34b43d3800f063e4dfc45140f98362139c1fb80a90606227c4a089330ba6258417382e1128625241ca8143094648543918d9901f248c20fcc96105ce260a07cd46d104620ec24096430b56212c31986271b9a0e6407c80f70abe21da0dcc9611172128c0a182db05ce0b8445888bf11561cc444b882304aa590a014c1f9037200a411488a71176087489f88b0845306e410e822903f223ac0d883f701521cc48119125232245b43f387df0eee206482580cf005e230c47b84b90946070a114c02911fd07e6177802903f222ec458919105f212cc45f41f983f208a46ae828505f225c2142c3f70e6245b489287e70eee1fac01787df209620648c890230ba646848be91b5220e0f1c142847703850a161b891250fd21cc427383f70606224422190130ff6202c24e929484530be44a441f991fe44d447541c3a34245f48da8371252a4cec40741b9805206e446c81c305de251a0e1c98505f234e20dcc029130a06e44c882f1227e251a0dcc4bb2322251c17482db124e1dfc49d4029804a0fdc101801f018606e48aa946512de371401483f704064502014c991117a23640d484ed07ee02a445284ef060614cc01380250a5e249c167830503861d1416d893b0d6205040fc809712be0a144bf81590d96069438d810b0c9e062401487d90e3e482c4c79565126107e60a081a909da0fdc0548303038a03343c4876f0ee2412c3e88811208646d4883924f2342469c0b181f900a608a425784c301f21d444059294859f249c4c888bd11b206a41fb85d309da229418182fb128e258439282cf12fe45b43f387df0fc21abc2578093012a1e0c3ee8819209621cc42586d90db645d482a914522fa441c2b085ff2cd137168aa81b905ea3714493873703a2326c491c6ed0a05231e0df8132872b0fdc2e984ed118e06a4494830305f6245c16389610e4a455c49187e70fbe1f8435784af232a1f7440c904b109621cc36c8541228a45f48da855f0bfe16ba0dcc2f905e634a48a681b9072a3e84455439585de0e544754fa183a248f48cd439585f2243c1fb872522da54343f387e1103221cc47b82e507ee468447388f507920f1c7d041b98a5e009417c82ef229a0edc17288bd12de257c49d8991128e3ed43f387dd03720e544bf53f39f6204ca9dbc54d0c954e86571845b15c94e36032938ca68f16542c78534a67f025c8185329a2c605ea98ed1cd02f54bb637f870b12fa17ea0dbc1b702f54b7e05f802aa3c30adc8f052d783620f32240c143035a120287bc1b121ed4a7622892070cce08f292fc18f00ae40fa632c52b0a46167a59ec59112fa1b140ac42d585aa0bea412c1c718c91e7e07f8b3c8ebf116c8114589819e0334028802f010e01c43af809e8b0f12dcb2c456d8f3e158a286c5890a1a161a018c03100e111ee2b69524888f111c412847a80330064b135257803258aa92ac0192c09494e00c944681a3006406846c580321b12928c0192b15055600c8154a39b00648e6524580324fca35cc0190d71486600c94f0a3ff0064aa351fd803254728bfc01922fd47ce00c9566a3d30064a7a51cb8032557a7c9c0191f253c5600c8f148bbb00642ee48938032224a8e3c01924a546fe00c9254a303006492b51618032458269dc0191a75458e00c91e89f5b00647d650b7803242da830c01920c1405600c9014a07b006481e4119803204627d8c0191f613ece00c8fb2805700640154535803214d2192c4ab06491b56a9f90e4864b17342dd87210d5e0c9444686d499eb33d468451518e56508c1884dcd83a2073c12b8dcca2871cd42fd514185d2088a88ac8ab05d222c287fc701248d43d607a813d02c943462ec8d5ea1973f9c17d50c98c6a12cc36c509f8e4241360a086b12cc5341e01d8d06a083165c331932e833706640cd4fd3835e0c4a7dac7252a1923460d688d09f431c9492f48cd8b9e233230bc46107cd054630b95de80eb054403a4f8f8cbe54ba5a4c73116913e2e07292de9ec7006410183f721a13afe0d68ebe9e9f12bca034f418e4a504a346c71f0d193cde2a28fd29e5712dc9d04f298c1e4ca22d7c1cb0b5d3c662508fa09e1b10b4a5b4f078356471a76ec0b70f413b0e17682229b8b009c00b81089b87080c1114dbd840657c26ced125209a08226ccc6a90d5e1ac4a224d7d850e0622167c7252a1a455c45341fb859a07ec1674d798fce20648d0488383a2073c15d8924850b131c44141fb83f60a124abd0b511c9252e15b81d1039e42d246ec1172a550fde46e83f7042e22a21fbc3f711ba085447543f787ee06c446e8d2f0e62255c8c89125129623da4abc219120d252e3f2886b0fce))))) (q (q (q (ReplayFast.packedGroup 6 0x258417388fd121e57ac6919145095e465404b8633260a3f24803408b8f0606bc1fb80a91186090c18181d1039e0b1c0a082fb0e6a022c47291e711f213ac0c4810b054607e4855408b835e07ea014c3f7040622a40e1808b11ca088c014890705b60bbc48785cf11ce230c39086b1044e05040d481868453095c6bf418787ee02a418182cd0faa1f643eb87db0f821ebc3ac8229030e1bec14442299afa22420fdc141044e0b3435486ef03f3126c83841c58d7a4f62045c08b07ee080c48588830445070e04581d1039e0a940e189251215070e0e183f70406088c45482f105de241c4878cbd1185070e47282a711d60b6c47341b38cc61a82045c08b054a0aa407cc1d1039e255a045c3f70406498404540cd9a7a4ab2045c0cd0c5e18ac012808b03a237b41268e911a1a57f4abb94dc819b00941fb820303a23a4c11181d1039e42d416d88e5044e239a045c1d11cc6374c1268e6e804b009410e82430a66148c3248007004a22a4475873b01161c94398890f124623fa045c73b048623ac2ec861f09ea54343f187bd0116243c37182f905ce559446188e711ca03ec153938481171b3469440898e5a17ca02ac0a921ed0096012802987ee080c0574025848634a2007c1a90986599a003c3f70052173c0078025011602a404480072a26498c8c89023224a36741e887e70fbe1f943bb904b10d61fac83588cd005e013c02a4089836202a439685cf103620443d987791076219c8358209019e0334a9e84ff24ce17cc027802f07a201562d6853906f6170c9588860800f00a4012808b0366003c0d883f70e5a139c2e7912126fe01548dd8007221a445c23b847903f1001e1fb8229072e0e6419080a9038a001c87790f727024ddc41d802f00a214e42ad882d0b86402442d86b301120ff423f400787ee08a40d884a308ee11e4003924301f21dd44208da6800f0c840d883f701521cb427385cf0606001caf08da7109e14e441d802f00a2412c3e8884b17ca07ec104400786861cb427383f70b9e0c0c0e881cf000e17cc7f0886f10ce193c2218c672096042c0e18208800f14e42ad836f000e216c430885d0e961dac3a7927d0b0a0004231834c84530e640d880a90e5a173c83591850f62412c421877710ce13fcb0680cf24ce17cc0178539184507e61a183f70b9e0c0c0e881cf0f5617c42d1886f0c9e110c633810b03870a1c1518457125d03e60d883f701521cb427385cf0606490c3c4876f22ce1114825884b04120a1c2b64055811600a401281b32242003c1fb872d0b9e03e43d8886f20d6499c2f9853900aa0f141e49380837312e47b240f987ee03e40d9c97105e2250207cc1b101521ddc06680cf0e5a210c27f953d22424dfc04383c706e2116c05485cf01f2219c825906b04124a543fc901281f3173c93385f32ada1fe493b408b804a22fc04582f11161022e01288bf116e003c1fb80290b9e464489281b3297a1f9c3ef87e51032412c43591a1236a23341e2853905f2229c2518055a52a3f747e74025801e009489a88b105de229c0dc91150efe22ba012c00f005200940d8872d07ee01548d480a90b9e17c44378777019e00bc433904b1032443425d9231222e161c0e181f880ab015407c808b128103e61fb80a900aa12ec87b85cf242a20ec8258209009e1f440d8872d1086056c2dc84e706064e8c18f808b1b32213407c814103f5022e16d82e911c21dfc473405587ee173c0d8858701521cb40fc822922620fdc05485cf0362161c11487b1041241ac2db85b90e5a139c02a881b0ef2033c066804f113a0a1202ac3f70152173c0d8858704521ec4104906b0b6e16e439684e706060714890937f0642022c02a82cf06e60a1492193810ede1284368884b235a196432b856c859f0fdc3d8906b2242022c190937f0152173c104855d0b6e16e40d885870e5a139c18181c5109e43dc1b784a10da24a548d6884d1012194442942858fb20fdc18181c5005e2f9493e86b10eca213404481fa845316dc0d888430eee206492480cf019a00bc89080871fd507e646782ef128100961fb80290b9e003c0d8858701521cb4273830322f2544c9319191204644946ce85b90da21f9c3ef87e510961ddc825886b0ac21fac83588cd005e0dec04286770ecd003e1fb80290b9e003c0fc80a904520a14012896b128a262c3979513035e54348b785bb059d0096142822907ee07e40548029001e009446788c911b61cbc0d7950d22de0b3e3f38777103244842c4937e804b0a14114802903f2003c013801f004a005c17282f3229a0e542698721059e250449e85bb2a8a21a4439940289a70fdc05485cf12e225244b2872f2a26498ca8683c91af10b3e39083f70152173c18181c52a26498ca8685bb0b7216dc3f387df126a254c45087771032412c3e886b109da1fac890906b0412212c017804f010e0b3a1cac3f70b9e24a448b891b0b76544a167c09f03f602243b24285801e0bbc461422985e2003c142822905f2233a142c2f911a908a61fb81f9015200a400785cf05f22324397951324c654343f3881922420e4c1e488cb09a60f6a0fcc00f0052229c45b88bb03f20be445f41f985de22c439083f70b9e0bcc45581f90fce1f9440c886b2342521c1c985bb116613541ed41f983a2073c18882a5054e42d4456400f91520fdc01485e90406) (ReplayFast.packedGroup 6 0x34c0d248f9ac7a095c1258ebc91eb23d412882451b0923d66c7824b1d11239e12582511d1523866d68e1704963aba46dc4bb0942284a46cc153029e00aa469c6a1119f197c11e48cb811e0ee2464d4d3281505360a69252917f460406a48bd831e460a45dc309022a0692166c2bd0cca1cccb1d86a10b1e165492b86fb0bbe0b3245cc101020e3d8a05ac1bb016a069245bd58f2a01132639b84c90a1122cea54813891634794a7d8132915f130430046dd8c52130436e48ad837e22ae08b813491533d8c10945d38492174a453c06300be069230dc0f10c364c0a452c05106e600c2451c53b1f71228685a93eb0811227e35895d0913b0edc1da85b30929220e33186a4824319bc09093dd2c6e00ac8c08153034916662cc864290fb15140ea487794ca28fc52982ab1485064e0c9938c88f7064c23d486f83264ca2434c193164521760c9955890a7064c764484f83265932246c193091921160c996028033064c00c4823832655d240dc1932b9d20260c991d49003064ca474459832611623fcc19327111fae0c991fc8fb3064caa947d7832655323eac19322251ee60c995648f57064c9d7478983263fd23bcc19327511dc60c990788d4f064c3534767832646da3b2c193245d1d7e0c991628ea3064c856471b832640da108c19304211c4e0c990948e1b064c7f847058326417a37dc19320c11b6e0c98fe88da3064c80e465983263f8a32bc1931fb503860c980e08ca3064c38d41a583260692300c71f282117fe0d595491e0d16260da9399026913d60c9938d06c10f1e91683c689a71cf4abd41939886064c19684d3082230ea0edd28503b513ce87580392509110e293851f0b390e56572846315c5064e60e8443072a0a940c94395872a310a277c79108f31d3c9554395981211e427a839514a60e5427784f30a6711a422f8afc89eb09bc8c344f18a3e166a23ccbad0d3211e2269d36b09a6309c5e784112672318a269d36b0852104c5e58bbc88f331742098c37230d06860198c4e832706840c9813888e7180461943ffa2b2086485743978a4e19221cac3ff189206840c98651026605e407a84d30bfe090c23c8395072e0394084801109e210a46168473176913c65d38c1308e713d4239439789a60e5c278439587fe31240bc80f5072a090c023810901ca2e8c5fb87b908e511e61ff8c490342064c328813302f2134c1cb8395048614cc23c8047021203945fd4533872e17fc5f3841317c111e62ff83430a66162423c84f08b131c1427784f30e261a741c694a489e317fc1ca8c0308262ff223cc3ff189206840c9813302f2162412180e50212004496985ff072a13c423c8411184913c632b84f1175e10445d3465797da10a45f444f18a6619045cc8c1f0b5e200426a44d38ca20e5412183ff189213bc2788bff17c6195c5e4817901ca137408483bd17660044023847309ea30ac29984d28ca316240968bc50bfe194232bc5ff18d2095c5f1465198ba095c5ef4641879e4ae22ffc5ff175918ceab588588bff15342c48699072a4e9c5fd45af806658221cbc3f9266e4ce41cb45898b1217fc6088bd504ae2eec1ff8c4904860e545fa817901ca16ba317c0e52c450e5631783950b12092c5ea43958c5e2eb407a822507fe0e54624462f8c5e2f121cad54b072918be5ef824d07fe31248f68c5c8c0b2adc56145898c6618bc2c480e507fe3124152824302f216be0d081930c0916262c485af180518ce15285ff8342064c2ff81348c5f18bc5f38255176d18be1288253179d189e02181088c0b042402181388bff0ffc8f68c488ba709ec06f44f589e613d42b045af84a62f422c4c249048a2f9a2b0c56906c914ce2998b9f06da30822afc2d705f514ce1b88369173114be2b5859c8a1712844f644d58882404a269d2b918410e5e27884f3072a415c1cb8bc688f313cc2788c0120ae318223bc57f13e511261098222888b013c0184443a4de2eb21ffc3ff081e310a1ffcc3b0e0a1c3424d86ef07fe13bc2788973088612742538a2e888713c42778973145612cc51443ff85f2110c25383ff09de2b12221c3ff09de13c455d43ff89e212cc24e83ff0ebe0be41778b4287ff13cc27882f917150ff61fe8b7b094e2e0a1fec4b3093a2df21e3c3991442128450e4399894612ec5be439798c6095c5f04395872a2f3c5db824d17710e569a68c0304962f9a1a6c4b5093a2872167cac50c562b0a166c2bd0cca5504352856b22b607cc09b8fa720b90a2615082a3056e08fa143c63509821b62142c1c30d41089e13895ca83f7197422441f99ae2095c6c641c38c8218ec29a4187a7a6481a08dd2212a823ea2014c26b0479009694e811b08a5003e80b9176800f0fdc45480a9004a238400382f305ea0ba417088c3121e23ac473895d22ae05043f387df0f061f7400788f50052061c1fb83031296568447288f909d6244a0c3c3930746451447e4029804a238417988c305ea243c17488eb22ae1f9c421800707ee080c90a88ff29d631941ff8222804b00a401282a5043a23ac15380f8804b00a4012821d11d60be417288a9121e239c0d7887d0fc221cc0c388f50386142c47f41c3896e46420c3c6b10e4a475c86488fe81173404690824d1a19009601485e9004a001c1f0821d11d622a446181af061e1f9c3ef87e10fba1f44439808b11ce)) (q (ReplayFast.packedGroup 6 0x2e4a836c1ad20d948b6308936e816b0c2c05a5221870a56c203ac6c100e9484624183d30a3a0ee4011851f08151c4e0ee8712a3f713ac8fd51d183524742905c5ad2a2147f62549428a3db12e49a551d78e3e57d28eac0ef2add470e33793dca37706d4a904f2fa76a160a6d1c4bd145d366e8288f76984b108c6124b239b362c8c6d14d9b9e5e3cd42198d9a9a6b34d41ec46c7843e001c36351b7856e3d4a612c429184946d600a87d4a35325c4908519b9d8e363c21a8eee9b3b36741ec4d7d9afa385a8cac29f285a0462616cc2d0b3d461e5238a7b055a2a928bfc71f2b7d2c56a16917e92fb25f41538b1487973bb476383cb1dd14616550935914f5460e07681a4980b30641b48c04a2eb4c548e19006850b162c39d9255050945b68b68e17048a3aba8b6cd7d048a3a5c1b48ea2a2cf0da476950c193ca2a4c8608a7883072a1c52c8a691512060c5215163820204d2898c11724061c54702511794d2295c1558a74a22b29845628a4f1586060c538511388ce11a45974fb39f661152838d07121011b1e85b86c689e70f24279461794fe29f452c86171471443617982c4944312c425984b51441441e46e8117216604e2856c6632c75427e36290b70ca119ae3358650a12b486438250798bb6531a692cd2506d25062120c27705c60902838c7090cd54186169823aa0bf023c1da5057914e07ca82ac5930a6940de16982630ff11b4636891caa03b1f5c8ed500d820a5672801c72b062130863848c209feb041c080802a82430c240904ff18eca102a7f5c14f238d3fa645d8f9721693f8e9e9965083b700e40ed4fdb8a361fda7e4d2871ff931660ee81f10e272fac3894c4b989630625e0cc59085a2f027dcc6af13253e8639d85f70d26245a0c3c18723cd3d961c78dc702653ce6362877086af2a6454984bb13c90d561aa8357156d3cce20489549e0f520409948cb82aa232a764d1492092151c600423184622f2a75ec4b5096627d2749c34d16f612a450f434d89620d32745c4b50962279a716c4ad09462d4224fca47148229245278a33093e29326f1cb4d1bc62d52625c3751895381622c95610a6937ee52f82ab14f9378e2318b509bb70c1c0d24a198d3a09c479d49d993e6277c15589e291b7276446d84b51431373638387190bf5371e032811706c93716380931e9b87146c29386429b3b0eec24583de9b33023c0aa83ba9b1b382c70b8371192536161ab802a9aff3ec401580e1026935f69e38dfc8ecf0c2429a8afd0ece04726bcce1f1ae3104c70a4d6b94f2408c5494d6194f24d645494d5d95ca428c56c4d55948a29e41538a5a9aa7292c51f8a33149e185c5244d3f951e116c5494d3d958a408c5444d399542408c53d4d29aac60d749cd924a9a1b479cab19206997b299c54482ab159531a65a88b57141a12ec633cb5123222c92632c5670ce125c64b889419282094c6da4c63849209546c24c6186ee0dc49c84c5d91f250641bb816a989f2bf48b84c49833a063c09a4c438b8a04ca61dc44d0ca11b1e2da85348d871b1c3619346986f1de48194c2da172492a615ca710d622b125c9c7290e3e2e4a613c7d70c912e9e16b86c3174d30965918dc698471c4438186a097730c1c32886d1177130862da9250983f3ddc67083771e4530463848c10983b3b1c33f8f24982747fc34e4c118b6a2bf2604c6c927a9300e39f88829803064c1b24bff8fb2423a5fec3a70f412fee5988ad90c562cba5fbd6151fdd2fd66a9867f1aa92fb60c9836297d3008c0614605a17618125f3c8a703dd2f9637286bd29f20efa5f1c70905a60a8a44ec89d077d2f8632a95b697171b945c54bdfa7e210125eac23105ad2f4602f81f4849f37e46ed824f1ac12f3e39987b897970adc8b84bc98e2607d25e3c1ad035226ba5e2c2950ca12ef67d5822721a5009680b8024977710c421a8e2c97731b0c29a466ba37a19ac29a4bb79aca50641ba88f9ac7a23e46f18e28976b2ed46fd836f1c092ed61ba83691c1d2ece21a8d54975f06c496b86f525812d062538b40975b315c0384b43893a12cc5a14237846e0b5c5d3c6c70a692e8e0de87aa973f3e1433f8f8097331d948474b8b8dd619425becd1b0cfa3472518c4e52c720f62516ca31096628b259ec43508663cba591c42b085a109c79c4afd8cda19a429a4ae38dc6194255bc6c502aa125a515c73304060fdc348881b24ad28762d986509383354479949918d221a5c328484f836a213a4c7ce271c020dac706498b849a34424c2ce011ad610c4712498390ba03ca4bfc7670c9925f658782a9165d25ce0c7819d117204c24a8c95109b91a7e38486ff0d3d25c64a08d6692df06d440e496ba3fe1bea4b4c12f024e06924b2d1cd03492586072802a92bf1544b1f495d832e06740794959875a02424abc73312a740f437749498b9a447a4a3cfb1200525164e089cf0556270a4a1c1550929250612882551c3d24f6121823c92774034ac3409b8072026a49ac7150e0e1a82499c5ab279d0e561ca8a529263023c0468788925f385c7bc824d1d5d24a63b3823c924f3d4caa085670b3d007e00e801f0036162c59e49258bee50f2491c5b30775248634c827126d10d165258a49147e29145278345133d246e3628496922f0c1c4be865089e7021c2794395872a11b42328afc922705541d5809091fb) (q (ReplayFast.packedGroup 6 0x11c1e9845908c6181468d8767143a0ea4170864f14122acc4f78abb02fe29c2504d02314123dca68dc21d13b252ec17a8cbd09763dca54ec065043a165c1e5868b2a9a04dc2c983670432087c003838b27a62a7468d8605048636161de92549a3721dc08a90b505424a740729454953b16342cb85930bee17e410f80072bae21dc08381011b0a3ce483843e395862a0c1568a4e80cb04dc2c983e321e2164c2cb83cb07c62a742fb821d0432087c003838b27a640b403294c0953b04dc10e82192bae530443b81072b690f8e10e859707961a2c1f183da8d1704dc7d3954687c7164c1ec8137043e001c10c85f70702011cabb83cb2a9a41ec2cb821d23d20f8c231c8770212045400e80e522b20a6a1f1c5f70bf204045ff82f527c50f2e09b85970b2608742bc91311a3643c41c9821f07160d0c8c283cb15422a9453d89a90e5643b43f187e710f620641f18a9b069e2a7432984630d15461624d94d7297d346e898954d026e165c2c985f70bf2087c0038d1b07023b9c22c86049a370f7c1de91310b2e0d9c1e9952f0c0a0d9c89883d3077a346ca97838b2a9a43f483d85970bee17e44b791e90ee246f422691db1259346e89883d30716553409b859706ce08642f481051a361814aeb957aa26304dc2cb8593043a44c48788d1515422a942349184a263165c2c985f7043e001c1ec83811dce55dc3024459822e44c4980845907524272abdc58d0b2e164c2fb85f9043e001c08381011b0a19ac8f4c58d0b26087c00391e90d8a137a299c53314a555de6109202aaeb3ddc6a183d11ee554fe7768ee9250f0f4468b4e6d8a8a4012608d28703ad019660882a1033a0194a9f4d1b9d9632ec77c8d1b241639b2a97cecb257237c26c2c52d075a3614a97557384ea41d2ab7c3c91db520be0d4882e8f930ad43e48ffcaa2b1c4c82b444f889e2e62a6cd5632a2917d608b866b0bea1c44ad294d8a9a7534c7445567808e1eaaab2ca6115860aa45275561808e3e4aaafcf3b2afd55762369022aab315449475555822e481cab081f4aaa72a8422d8a9caaa3119c22e8ab28da3087c003873b219e1994350935b0c221b42aa6c191033e04e284fc21f000e1cec09b8117207e198cb0781b30322183c84f926caa97025c9e755498b5a4f3aaa3c10510ed54fe3d08560aa672a5c52d82a9148943f60c790fcaa5f14d46328a1caa4b586c4d955218ad22fb2a8fc3d925e60f7a4acc101046600ac4ac85348ba31744836551d8ad225e2a8dc3f5017e4562a8cc7b91e154f8e9f183daaa2f2bf41505515a7d60d749cd85710541544e2f295129c1b32541b98e0caa2703041094f398bee17e410f8007108a113479c551195fa0a7208ec11d1e153656214842b1b29364e6c98ecd086a3c0aa84d3d3071d53e62a6859aa9eb4f4c1c55249808e549a5becb7d1a414406250924921ee20ec0c2882d220153c61128ffea9a73bbc1268deca3db173c8f654b7914e4562a55c6950d1e52aaa56c16d114d4f7e8a784519fde3eac22884530ae64f7aa55c6fb0fae4eda08fd5d703de4f4c0f8811f2ac152a62b4859ca91f460c11f5489847a405cb184fa595de2bc487b89ba9ccf17741f74b91a9120c4c5a28b909ba330645d083cf18a50ca61948dd10496095c73349379f76079247dcfa511f6109c49b46cb8d2e1f5c365548d8eee41baa43c2fb1812137a612cc25164512261ef83d90912248a91ad23515855216759824b1c3550b6a1683629f230dd470d456d888215b26e4d4ad295536ee6dd8f91082a37226ddc413085a36eaa3fc55d03c951e60aa905ea8cb384c1e48e1ca8bf149484c8cb6a8af385420e8e1ea88f584c2fd46cb8d962642a22c6af090150d614782d1034938067048e01082637faa16d07308f550a610994238bca37a2a09c351074a14d2a08c17702e2069211bc1550931053e0a78236a81f1c54383869ca81757649e954098e22304286ec51b21b9460e0749182a80f1c5438386a49d1f3c0c1268e8e976b296cb238a96931f2ed44c754038e7a1cdc32353f18e7a578a6e8cdd11bb1349669288f8a7bb364c6fa824b1d1d46ce29f91b303ad4f665219359149d4f56371864aa78f4ec429695f89bb7518c30880ed81da03a46ed823aa75f294ca8c8a44a753546c5455391943a0ee29c6c72f1a9d4e262d885b30e0a3cc29c2cdfd24f234129b7d1a90c2223d29b5d25709bd4d36a1a87d6943b16c450e4831a8ae20c299dc6bf0c954ce649193970f714cde1e98fc0880f120c203531782a203ca4b6c96d0a7e4c5a994d333252e178476e531f8dc6498a702c7b91791048609081d123cd17d62fa8e0494331c443818a18a50b01049424fcd9f9a2a128cbc6f7232d20c64188650a62b423c4aa466d8cda456a969ca9914d62a4c44f89e4a563149428e859ca53b19b43378afd074a0d92942c039007a33e2931c7090dfe1a726b9c7110e1618742ee4d359a6a0f7a278c52709e1105e20b8f8c97772c8c8c49551177635ca23bc47713e1495678e91891c2d494e2ee83f49f9b15fc543486d90da3f3494a49178e76245a166c309059948f61b8900e8903128c24052318982503a144c1150511432639190c8929b063c4a6520b879e482a3f5c1b50fd52cf62168b3ca45f15148d8439989720e62014c61100511ae692286b8a0c318648304b938e4e) (ReplayFast.packedGroup 6 0x17242e58848ab63199c84e55ab8bca2ff41a994acab4f3c7c8c48e18a10f021493e908703fd3006af68c009c4710a47114c01a0fe0e344148c00ab4b51c4202840b23ce082c3b255a18cfe228a3f5c7eb044551de03e8079005551d6a3a94772b371a043418f82983b307479054499ec6088a8c1d183047112b6a2484acab27434c1c7558f83461c643d0558b86a217841f7414b829602425bac46908be2dd2ac0c7a107e217841b1557b80b62632abbc19711960fc205fc3f327a602faaa8c5dd0f41551eaa3954d806e00f468255479ace00e467d552f9ace38542108e1e9f0f36fc7ca84211f0d54762a481a09eab3d5467755058cce4202a77cf731ef210647b551b5a8a646d411c4afd95fa0b12984c2d105f54c0e9818527261153860b9816d0ea152fe14882d30ca152b695a83f4a94f0c1c11c525182aa431a5fec02b256a2ff2809ce1f0cfa386a16ac2fb060e0b5274dd5571d360db47524f0f86d632a216ac1a505aa1942726cccd049a329a5c7cf0f202639325c1d251240512b65c184ad171d527671492b91e69003e007823a972b2a64b248a92945b28b425a84c1172952567cc8e5f242e33ba252c4a5141a12a45a744a5894a12fc5094be9a0ba1eac5f48108960f1f64583545d831e53a263fc035007e31fa95fc67d0c6d430614692be968f4304545434d869a2d1a57ecafd142d02fe1f883ef017e52c20f7c1dd03de2faca56905c8e2b420438a864ca8ab277404b899ea7c70ddc1b88e94a5bf025c4fa52cfa8ba4b3c1ba837b19854b3e790837719bd4b3644b8a42a56b02ec96f52339e2a04ca50bd4ef0589284650b845f14213c9e0ba81329c43388420e8e2880eb01d411c486d88e221b261dd51d0b3905d60ba816f03492c1e84e848518762c1a725d61f1c952d0618e83231e35046608c82a2960f1f648484aa7a4662b224bac975098212fc553497593ea12f44f34417968225d420b842f1e4d105e4ba84171e69127624e84b3160d3a4eb088fef0589193608b84550e0219325a3ce93094a12fc5144b419eda3dfc20e8f1e8cd72d045a3464d8e121c44335448f8c9a08f4088813281df03bc247529d812e032a8f4c0972bed46f6a7582c49f233e446fe4dd5a4fa027c0438dd4a30b00ec68240ed81da08f28bed2251f56544a8a8d225229e544a334c649274e19a41514f2788323c9a898d1051f560e22811d1612125142e28585be989f146c2928527177e313a63ecc7d19960f4463a4ae5a262290a56ccae520462b62898d023149d431e3628498a13f548caee8a52a1172c945aa82ad15c141c676a94c49a7f013c2ae8d3ea0a3278c04b89a49ff713044f74a05940a0aac50b4d5b8d021a0c6ad4fa79442595c5c14f39970211945ba4ef9837e5412778c193034a13d405d802a9dab2bf47a9465b8cb629fa766ca79152e296c54c8be113c93b2e506915116392b4e573959092fb25f45698a5292e725cc1094ad395a60aac56c4d319eee44e470b491581ca1fe2477cd310de5235e48a88d711dd39ae671841d19b12b5656a8ad715d62bb40108af29c8716b47354cfd84f63442664ca8926b22b1236bc7250dad32ee39d821f000e245c3fc4cb58b5a24ea62cc3cf19912ece5d98cfc962b26949ac89ae922b3b3448a8cb48c6702341dc450b9ff60cc208fc4bb0a15019658a863300ca086410e93d318b2047c65d8cd3298a04547d38139037e529a65dc0650c66086462c8b1503ba2fac83d90fd1c86527a08fc63304324f4c032811f1dee32ec77c8ecb1daa00d4a4e92b51be1047e032863304324f4ca008c59023e2c540ee8beb20f643f4a528e43837e22ec5f34c598e763cec84287b918b1377610c93d2946b0aac51a4d3fa116160a319c0652abe18ca68dd43f22f918ce8aa8632953f11aca704633843a01943198a9f162a01946e2945d29292c5603283908c6701942f48633153f0e44a4f46339dee32ec77c8e431d961574a4e83790b0618cc6f84a9d954229ec4f38a9f0946225a032d15500c928264968ef0927715149668ffc8da31f64202468b8fae569a27ecddd04923822270d5511a7d118e7438deb049a3b4222eca4714da279c553877f154111660338b14850330242704065843e001c2fb806520f604dc87e954d08b20a042c8858b213e11749248c1f12f20d8cae49521002200743d081b520a20424142817f075e13747498f7288bb0a0409b86d108ba1164032821d1aaa2a4c53c8105218d0a0622e8459026e019410e82190d16492449d8c1f12f215a49e98e5527ae0a0443b84632bae00441b142818ad2167c29b8c410bd2090c0ea878f0f2a1e4c7dd87cb10be2e9482892cf0a220a0413c95d703d201241b14281a9762764a5c92cf0b82169c2d48723097613f441d884710961fa4140915714b124ee34594a68ecf29e452282ad152d11767738459aa9a43f409b907b00ca17dc10f8007293e16442c5909f249211644bc83632b925484008801d0f4206d4084828502fe0ebc26e889508ce11745ba445980ca527c2c58591213e34fa1e5c5451276075a0bfc3632b9201841d287a080cb087410c85930b2e04dc1e5868b00ca43c41c593d302fe21dc8c395d70c0a366a0bfc597043a0bd42728895298209a485a406580ca08742cb83cb0d1604dc07a954d0b1a164c2fb85f90432087c0038a9d0702)))) (q (q (ReplayFast.packedGroup 6 0x2a5c76648db89be236ca4f8f8691972b740dd807f01de0cfc10d85510a46147c0968dcb29b60af447e819702a603b4b138cad0936232c64d93a0919723e46ae46df9bd22b72326c4e3228d066e03f93bb0a361932077cadd024e06ec36f80d3034a23240cd82b7057e0b04096807b00ee0b8413882f50aa6193407788c311d6242c48788e508d62f82077c1551196491c38187a101de2552465c0c509be0f7c44a834d02f9193603f9333277650ec29285271d82193236fc19b15ba04b403f807b00ee23f4478815502a6090c13882f512aa03bc1ec902d09c62eea0cdc21b0376085c56e8127054a01fc03d80771196232406993d3034a304c16294db2c8232440cd890711d61b7c47f419b82a60bec399931f23f247cc0cd4c9180fe4ccc9dd943b0a4e589a609c12119220d8a465cadd024e04b403f807b00ee372ca6d88fd032e23c40a982fb0e663e3c76096271d92560446583df074a1bb42a98c129197065c46595770a3a494a764cec907be1bb44aa4ec982aa51e425290ca91fb2b740dd812711f9372e56e807f054a01ec03b8ec911e205546e54ec995ba0b146f4c1bb23d934c675a824d1f09319e6a1892f1a612b760dd8add168f520409c4add837637a410d8217290204cc5a380472b1a3b7c82c851b0a46452427a9057117e040407280e71d26319ca308add072a3f7ca6d8d52872b285c87f839498cf06eca408133008e563429188bf0202086c0728c67054a06ec50b87011fca52825a3c1bb290204cc6f480d5168e041c0808f56968f4b3c10d8de9168e319e7ef94db2c3d2d1e10d82c5037603540598547290204cc6f48b47072e55cc1b083df112a481c6334b47843606ec8a48de9259e23c4a408133042e154c5a383bd07be0f647648e932c262b9c54b949cac274b3c10d8de9054a584c6e54ec9a47e3b225a3d2cf043e086c6f482a52c423a4c5a3958315ce56449d48b55169a117c7cc4b47a59e2d1ab10c553043645246f492cf11e206eca408133042e3b2483482e715ce56445454ec9858a061c84885270a5a415c57e4de983765204099826f071e085c9e99481037603540598547072204cc02380b112c2492c8a4821b02120b1407396211d263b246f4851b0a4e58ac4c8931f0c9558ae93191f90abd22ce09c88b30d320e5c8195627822e3b04b0756238d4658ec3254ae38b42110c347854d0d2a4edca1e8ae2952f2a3c22f8a96ac3f3554a50561b84ea0bd427284169fd723e47f54e239c46380223dc47b06c5585623b80fb275d5286a5094c2a497479c9258364998b104c6624c918a4e3e5c9254c61a78a31846484ca98a8a32a2b09c4cd07bd076e0ed8decac0b090c17d5603a2b6373aafbc0872ad938367068fcc88ef11dc4f255f5881209daa2cc52b0a4616727f8cd8f1d8e107c7724ec18376224c7f84dcb948a29e44f285ff152107e60fc8ec11c66092c6e54f019486428c5274edf8aa2563268ed459287913ce6fa8d1d1e0213cc76f43978a360e5aaf8c4b51d7d2f161068bc4abd70dd46aa4fe9857242d47a986151fd14ca6967927312f1232e94b93290a4a14ac4654e4d99c6324c1268caa9923555c9e28e4d192209341b4946a9def168443b8ef6abb716849d78eea9a9b23d46a651ed81a622ea82fc6cf232229ea566cacd2322278c51c8a8523da29ea716c48b20bd334e0dd90db1eae0352633ca8b2bb6334a568cc67141a38b45a746cf943e2dfc59a86cf15a1578e2b48ec8a7eb2a945ba8d38a19740b46334f57a3024b3c4784f55a29e084ca89945a87cf0f9c6b04ea5972a2912717c6a3026a045c08a887723523bda707d40917952c2692d90ca95bb2c2456e4cd585825772656c2c324c654e417d4ca9993238bc2a08e30993314fc29d85391c6532466548c90961333547ab83711c1d2b767aa8b0915ba389a584cc99049a32b41b98ea495bf2b7c44b8b08a6331c142d04f57a7ea33ca707ce0f1eae09347534cd586de0dec64c8ca99952093466a4add849a3aea566c9ef147a2a0c3678ac093ff2b3456e8b090d9e27fa6efd0030c2f15fc6ef43e787ce4d6430b43e7947a2acc53083e7155548d67c18f6f084236c2706d35924693266706837b06de3242643ccf3190e095c64c4cd186de0dec98c8cd09fd74ebc6e0409187a602426e0cf891f3210846e04aa791b62a9c25784769def4ebc1ca8ef682fb3dec70c8d4502fa39ea0a9c1531fd5578608a81328d9f173c88f45eb8bd61b3aaefc9a9136216ec4da44af895e12ec55d55dd948657668c88a4ea9eb4574a7a55cf80fa00aa012d2070049399e1a78e66a94f18a47b34929a94e24a2ae5c10509c957265d382faab7f46a41298249177e3782140c28105f556de768824d1d0d3fee37f810901c60b5a75ecebd1ff62b12acdc07927e535a6138869921bd206e92b91ff103528be079818b026912ae2088d68878f0e641e38a1f145e12ac5145473836a4fca963c5610715431e0c7819d117204d2585d0c709bd2576109895d11512c0e29f92c70b091c5e82e91710e2d127624e8b0b094e2c0a3dfcf4519ba38643df8f7a97cb0ef45f244adab3651ca1ccc399095940de37f9036829f009c0a748838e7a220a4b0c1d112c1253e003821f129d241e003821f120d22761de889c98431c4461051fb860247ea81bc70b206d2e8e1828ba2ab6b) (ReplayFast.packedGroup 6 0x151c06a88bf21fa0fdc15282c311fe23dc4758d1b21d9053e0a781bb168d053e01380f9020a049408180ff071e06ec2a380d5117e02cc0e781d1062e492c16240f983763c1a077c40f084a3dc2076d061262d009e0dd821f004e1c1c61f8fe501de03b403f85a101f224d42a694e70243237427040f9843e03bc076807f0b42009c61f812d0d322f02077c1bb004e1c1c7f28c3f01da01fc0779407293d03be076807f004e30fc3878199060a04b4077940f05824b6c93a8c4b1ba22a2c1ef86ed0abd03be0138c3f03761c1c7f280ed00fe527a076c1bb208e009a05bce231c423802013c217004d01b62218b9924de0482013c0ed037603bc937802724923c1a013c0ed01de49bc0dd9481027203b4077926f03765204099826f01da087c077854f24de086c0dd94810266011c406905d22b2042401380f90d260a94076858f29b603bc93781bb0a9e520409980470212009c82e91592ace02dc073880d21e20ef410f88b304360e041b38579029e0bec36692452a721bec24d85c70bce169410f80c518ce35e40368adf13fe4d2c8c889f680db39346989497006615142e1917b00d903e67988afc81df03b40dd821f01de01ec03f844328b21684a6d80f902a605f48e391812c4e2e640cd8789011e0f64b0d419b81de03e410f80ed00fe168410d81530376110c03d945902fa46048e3807722ba5504a6d92b10af24fe42a6868f0d2a070c31f943d0ca20b8483981db122622543678a2120bd05f6088916282a703b4077821f00fe1684a2c844300f606ec06987ab2c4e2e64090cae312a903e607680ef043e01fc2d09459088604b4093869901a63b044aa40ef83762d1c07780ed043e1684a6d8e11054a06ec2a380d501664c8c4bc94a081df086c0dd80ed071603bc160948102661a6c3498569043e578c74980e701f20f64a4c848c81f3087c076838b01de0b040dd94db0ad2520409995e31d26039c08480171fbe405c81991490b2a15a42bc821f174e0bec922953909362b32077c1bb290204cc13781bb01da0e2ca7a80d503765204099905d058a03d410f8f3109e215a41528579016202dc2b085e724963a4cb1b866f23860894a38901b0e3a03bcac191471a6a126cafc902d171203e45298af315b6400c4c987e30dea4fa207cc25d0f7a1eec3f1888b10f20c4459c8b3b1aae1bd434340ef843e0b9c3a340ed842e03bc56e807f00f601dc0dd80ed024203e48f2833f24ea0ef428f85232ca6034c6bf8023072a048c3c48ec1011e0f6c17a81db248e1c048408a9f018a533a07cc0ed01de03e4351827515ba048406988c901f232440778f3b1dba03b4351863f29b601fc03d80770376031409a9375032a04445f6852b1afe2ff41d881db078e22540be40f995ba048406988c901de03b410d807f043e054c09187891fc6066c07c88c311d6242c32a846b03560aac9ce8cea83372b740cd80ef00fe01ec03b81bb043e35fc449808f0f420bd488e84df07ae0efc1e384f282a72b74077807f037604d40ca811717da149c0a982f51b8513cea6093a91df9054e09a81110729048607780ed15ba01fc03d8077037604840a986a30c7623c4b138d7f173209d403f86a311e20b8430f9653067e18fca6d807b024201dc96988fb03b7137c48984e482a72b7403d807f01de03b410d8121048601dc0dd80c502a6479419f9275077a147c2918d7f0106008c1ca81230f12224c760813d011e0f6c24d82f504d2137c2529247298a1c743808ee709e642045088b3f03b64bba1cad1e127f1054e56e807b00fe03bc076821b024201dc0dd815311e235fc0118275026a478408b94c50f523fc20a9cadd01de03b41ca812302a609a4252c29b0cda45c20a9c0ed15ba01dc03f80ef072a01ec10d81210f12048c07a81bb298a23c46bf889302a6023c68a83d9164a2d542528eca872b06ec09a81171e6609da090c1bb033a04d408088f1230103b60778add00fe01ec03b81bb0242086c07686a324ea232406996410f5658ec09a95e5022e0d8a076c12101de2b7403f807b00ee06ec06987ab026a045c076839724ea0d8c46440ed95ba03bc0dd807b0f5604d408a8877022e065403f8077043e03b48f2833f0a4638bc36f8d7e81db087c4648bed0a4e03b464d95da8243086c56e807f01de0e543519275037601ec09087ab026a04546ed9085032a0b5c07781bb15ba01ec3d5813502221a8c03f88f100ee35fc08b87a929b60bec37683df112a43545684395843603bc0dd8add00f604843d5807f00ee22dc47883951afd22de0dd8135022a01fc4be8117043e191c6ed9583148a52949ee8d9101f611da1cac07f037604d408a8117032a087c1ca91e51c5e1b7e0489146872b25f47998d93275e54b46ca94188243034c56e40ef95ba049c096807f043e031407791e5067e0ef428f85230aa2232c09082c101a63b0444982f5072a491c3809081153e533a1cad49f09be37045538f868243232c56e807f01de01ec19f81bb042e146c2a885230a3e04b403b812129b60af44ad88fd032e03b4b138c9b06c622dc6a9412195ba01fc077807b067e06ec10b821b0a36456c2a885230a3e049c0968077043e0b1409086df032e054c760948f1fd6326c1ca48cb95ba01fc077833f04361544291851f024e04b446582c1056e034c760889305ea236c92387012102)) (q (ReplayFast.packedGroup 6 0x1aee2ef86ba98e31cec3504c6b8d9a48ba5c9c30b060a230e0018222900b15dc29a479b8f36485a35ac805043a2e4a115c6b5045647ba365c0032b45068e17c888b058206d4b2d95e50346426414995c28347222c161800304464b540d182c105f257ccaf282e5036a596c94095130d96230c6098f6498cf14e48054c13836a000c003807d00f2049ca08931c9187000c003819d22be02f405c88c32b9d1b2e16082e5036a000c003895f180201f403c8127263a50441078991090a1b2a255c4ab2c6503e607c8aee911706d409a813703461a8c79d965b0006001c03e819d05de312c78a913118263f020d1c1b511161a6409a96352cb6068c9cc849b05de0bcc6ed8d4d2bb9222e44595c3026e0b0c0da81a32cb60b94af6900d23064e6424d963519363352445c1a3036a596c882888b18460bbc625c0030891222e001800700fa01e48e681b5024e4b540d241a38006312416181a30182088a0d1c1b5032e068c8af87510006001c03e82e52cb6312416082c3189600ac0ce83852a561a6c2c785950186083c38286c51115312e05c822298270f4c9cc4c1180fa167256cd3a115b1303e2558251048a36042088d869817401c043927e87cf13841f34bfd9f52234a5f9c3a322ed2f8665f824d19492f5e0aa840a97a700e495e4bc1807225b25ddceed2ade345a5a3c009009207fc10181f29673000c2058405213a076c41441bb8e121c0438981ba962f1c04148892885771cfc15d8eb887870bfc25486b709d20f0a1d0d0851e76381204fd0eb0f2e1dac3c78fdd007216ac04383a12272027c238934e95c7063c0ce877292f725ec7b94adfa2aa513256ec00b25cd2b36011801311512a9e2a288bc8f3f01942d045158072094c3cf851522712a7e2a4803304a63ff2508c54f13ff0e04ac649f780060e14a7e44ef8a7e4ab41b984ee930714fc27793e6926b14fc95b491380a207a2040c00301011606a6e93cf0f2214442c0490f8a72160c8c790049217242c6798ccd06ea33ba485c90b06ee0de47cc490b9e7a0dec79a48ffa0d2479a47ec7010e86285a47bc8a72a9d23c635890fa91d7477432490150c1e3eca35dc6bb0b692396534935914e1236e6e3838e919b32642a28f8091970fbc3d0838322bd230e07f9330917f1b9c370863f0ef2166a343c72b0d0d22f602781e8916f151460848b38a9e14ba449c5250a3a47744a9488b8da2260a43cc69f0ddd1f6601c929926b91eee79b922e8f3f152412992911ff91dce02181348e9b587434186811c611b7e847841689571b7c21584aa8dbf37fc20a8d628d9f405c92d921282ff087c00385f90a9e0e042b487d90a6a2874226836302fe4aa2239c32308e519b6ad783388cb7050c88745e78c2e14a22ccc7e91f69151e2a3872d1bcd151e56087271585148e963839089f712241ec903b0ca113ce9b5868f0d2a2872100c5ad040112365628a7113de11d6741915687af520c466439586d23c7a19ec54d0b3108861c9912083f7293c4cf81b1147e01ac19e8a3301521d3406781fb14861dd4525884127fa369c529822114a10cf610c8a4f133e01ac528872d182a45f4524430781460fd20fdc10f09ce0c040d880cf0ee61dbc3ba88270eaa21040fd813d09f6112c1fc849b08ea29547f38a4c843704dc0df9560842f1944148885c81d7423c84880eb026907c6134880c83d300cc63541db802a007404041c180ae030a0ddc29503e106de54884a913c9067e54c84a71521066e32d8a5881db011c05840d5a8120a8a059c04f1b9d027637c809c8163153c19e40919b623e0c12b8e1a80ff198c8fc407b8aba07a2036cc712bfa32c2013c1c512461bba001c21f004e01b40018105012201ec03f812d187e02c42a6814d0886539c9db88dd09ae1382058cc3f280e191c26b949e812301b41838309004e000c0829209060a087c03d807f025a24d42d0887718162fcc6078a53049a2f4a001c06d033e06ec099807f187e04d41848305004e056c06282f3058a024493a8699175230645eb803b1ba2312c001409180da2f0461f407ba09201b203bc42f1b5d01b601380b30122087c0cd9459237e01dc03d80b10f1206ec40e82f300d902c601381bb033a02c405ad161026901ee013821f0122066ca2c80b3237e01ec2d081bb025a049caa182bd036e069405a938723023474859870511ba03b2059c21f0122066ca2c81bb016603520cdc0910af206ec10f807f227a520406a80b302723b8415282c329b6241c47b88ff162e23aa0a7c16d0cad02ce01380b1016645848af414d89e2476a07cd19115b5034eaa98d38812303e4013809102da034c3c44091804e0bcc07c80770376009c03d814d00fe053c19f91e50a4646fc98e80d3012235fa0a7c0f900ee06ec013814d00fe0b9410b821b05f2053c32395e503e6550409a8111022e1ea494b88c91aaa3fc20a7c14d01f201fc01381bb043e04d40e086a30222045c08a8ef70472326a0a6c02705e603e403b81bb004e01ec093807f01a60c5c0d291bf029a14ac29188f11d260cfc94b88c881f3066c0a78027037603e408180ff0a8e50ec45f419b829e009c0dd80d5290202c4059819b117a408c08185231fa23304478419b804e053c07c810301fe1e7c2918fd119a505f62358a5282a738346b0414f829e0e3c1a1802701f203fc08194db0376) (q (ReplayFast.packedGroup 6 0x8a612682289b6f15142a08df8883333cc7c38db5083236da6e5cd0b079e396a0c8c1911b9538360c88e0c92d306444b44c138322304a498c19112613cf60c894e082ff06440bf44f3832213ca27dc19109f522fe0c888be874306441d048f7832223da10bc191042d11ee0c8847a9e530644a1a414f8322053a793c1912acd3c360c88f26978b06445e24f078322460a77ec191297d3bde0c893189de306448da4b0783222c1a0bac19102e92fa60c88be8922b064448a46d183221b42345c1910d153b860c88ef0889f06442274bb583222ed276ec1912a293b360c8942c8beb06442fa4c4f8322313a5ffc19117fd3b2e0c895209d9306449c84ec18322504275cc19127112e660c88b98906306444184a1d83222872741c191269938160c88e049c9b064484a4d7f832235fa5c5c19117152fb60c88bec979306445e44991832226425f3c19117cd25be0c8896e92d706444b548a78322229a27ac19109e9064e0c8819290df06444374869832221a242ec19110b9213e0c8884e908b064442248238322208a404c191101120060c888008ff306443fc47d783221f5a3eac1910fa91eae0c887aa903b064440e478983221e223bcc1910ef11dc60c887709c5f0644794476583221d923afc1910ebd1d460c887508e0b064438246fb83221bea36dc1910db519660c886588caf064432b40e183220382328c1910ca106960c881a49c470834a654df186f64d826eacd4f153509b6136880c9b1753ac26f4d8385b629aa5cdc43117350dae12282511b1636041b58d829b9b09141288d8a9b2309446c04d3180263f5265dc0431019315e3b58dd498a746dca604c3b98764b3a25bd4c315322a2c25b8a92988b3f3453c4c3f832204a43af4c37832217dc65d4c2f832230dc3718d68813b45cc2bf809c938b06a40d58003138925960c881b512c91e163588784983346a49408d4c980b01146c84befa82655425f5cadb15e22ba49c689ba97b710a42158db497531764912951a9743064480e4b9b885e36d25c9c54f0ad20e042ce496d8a9e1fda3cdc09713c91d3610691588e33131c8a3430b8e9a58a46f843098aba1e6a182cc570ac50666019837b12d906460c88b92819b013c06641919b9a2e848248bdb06160c1462982230bd22fac5d08b9b175253743c9885f0066151438c830903224a3418483bd07a6401c6174191975253743cb876b03220664622817b254a0f444f383bd25a22fba5f5c71924920c225d0d26f061124862a281a08e331c64629836717d62a9c5ed471986122e6c1c38dcd17251c1e1e98d3083c7078c9d9430980060c2438c87070bf64b52184cb9318a60c242d68bee861330644908ba1187e17a45ed804125b20c2402189f71276142c8b6812d180924861e78ba8861330fc2f48c1917b6010418480651c4624842858dd1885256425d0cba10006374496a85e917b6314caa48bee9c470ddc5cd4e21a53e52da08ec56b023938363bc86a49c03084ca89938e9bff1cbca1c43f1a56a0fc2451c04f1bfe19f44514dff86f600c2451d089114537a61e490069bcf09e47d5415182a22552679ccf31e1a10cc20d8f8c9b97000ca7e91d50fa937060d592e29b4f2c8c59e8c2508623e526cacf611f0a0f246a54d93825e3f9203bc0771b2d364602e83830101361e2e7820884bf098412f82a523e935e6293823303e935862ad8d572366214400093c2996301146584d5da15647e26abc55b06de16126a9c28d245934e65e88d47077a34e48748db107a23dec7ba8fc1002a57ec20a8f6e9a73351c1e88bd1077a3e0c69c8db11ef643c49088f6f08263dd269cc42d1ee934c690887f7002600549e34d1d811a4ad41db4d1b84d64d4a3d2c27903ed078e3d281e29923036c8d54bd197a2351a4bfcf8b12fd196e1918c908a7b14f4a3344a98952196a66ac1bd1fd1113e0c6844e962f1c4458b418180be0602387c70f206d25660838958972343b45c84c4f8a9a52aa613c3092b49142e2a1850a976b15446134b438a764afa335cb430cd514ae2958c4e889f06742274887830a221a5c3c6af22fd1bf6180871f0caa1bf259dd089006122d60238fb68bc32ed4522436188aa114c2b8836086b7594c7e84359836a4c721a6c0cf213602220c7c49b07b60f1a016c02d0bc2457c3d0402dab1634742f083ef0ad20d6c1ac8d1b1a6a149428d85750f4206742958d312a2e01ac05d818f032e028c2b88edd2b16563c29383e1251240b4a7587d503b600b4021908f069a126c59d88b5170e13921a6c86f09260d347bd8f5b1a8a386466a8f7c9a6b1ceca23449d893a03e25c3c2f3167708f46a68fa4966f2cdc3978725170d2cde59b8721167534c668d85e11dba1e8416183f3028e088a68ec51b067e0f6268dc5e10f4206740c781971dba562cac78d1b1a39335666a93049a3b1dcc3ea4d1b8bc21e840ce818f07de0d642b48edd2b16149c28d83e12af2346c366902d1c0e0f648a193a91f023d747e58d469a37076cabc812d262a57343224d1584ae3cf2679cf0d1f0d33ae8428f3b0b693396238956c99ab203c3cc935e99a70dec99590892c1132fe1e491749963016c0404cad848a3ada03ac4e509be0f4c80b800f22ee01d2652cf4d19ca0dcc7c44bd187923d72034c06911b10a7e0ce829f17a132668a795132a1e3d52648c1cd2589) (ReplayFast.packedGroup 6 0x285440a8a12802f005c1de83d3186231541ce880f0f3253745ee40178eda15445e18fc12b52005400b80451882105461c860f0e0e58bc3d48c311cce09ccadc895f2b3a4a3a139c4ed09ce2dc41e48c5484db0bcc6208bc317561db427484e704da311c20a8c390e0e257c6188c5527fe136426b83c916f509b62138bc2828b2eac3b68145183643a476f93ab077a0e045ce8c4d188200bc1368c4717ba09cc3f5815b098a55ac41b42738eda13ac273824304e6076460387970d0620ac237426d8eda43a41de80470aa20d0462a8c310736203c3cc92ad17b90516614876d183643a41de8349189a0d1c3fe87fb0ea620d4405839d18620f4c6238275028a056c2628c40828b011c3b684e909d622d4136810918722fe406b814486931db487483bd24de31045ce83490ffa1fec41a880b073a30c41e98c4704ea13140ad87eb916a103c61c44c58eda13a427384c5081e1b344af8c38869313b427583488edb2eac62d876d188e1094620476d98b63154620876d0852306a3b6c8c718721c1c6188bdd09da4c1440787990eda0f244638c39007220e487592930fd62f0a463c41318811fae121815b1169145633f85148a8700ec2a192fe8da3372c723466780fa01e48b089468c6735a43748c2e89974974106870488a737ac1e78df688030d8c1f5881c82df08e4953823a82a32f447c04061aa26230a010d5c700c2045c0108ec1228d00860a880610006001c28f80210a5a1c52010c1b5032e018408b866708ae064c177800322aa001c3f5806108020bbc01091550006571403e944882a301840da815102f24274ade850882a3008403086d505e60bbc0da80032b8a22b403c8e930816008c06182f305de58d461382c480c30bcc8a6802122aa135c0a8914702f201840b7915f00fa114c3fb851d0a3e1014319904f1b2a10b42098daa88a740b44aa808d2b1105be26b802122aa451c179817900c205c417282ef229a06d445d8f0710022554229888b026e21dc94583831dce08a48708a530e060fd40b74453a28e0bcc0da817111760bbc8de415185de000c0109155036a0544a94845301fe040c2659449029d132e8a6802109ae0bbc0a882f32a52461c2298b890c8e4cd477f8efb081e3bd2229c2f305de000c003844d00f201f41ac444da246570a1dcc0110036566a0a8c4d7004245540bc82f300c20bbc001914d000e0ee476090a5118e088c10595130172083c1da844d1e6625540a884050da216d428f873d15f9113626b928b070619b4b1a851f171210146da8f79082a3dc21dcc4d7004245540bc82f300c2453417282ef036a067408a8f0729d60b1443b822914a62bac22f8ad486bf14a4a1f937e864b06bca8341758582222a0b7cdbb08be19f457a8aff15d62bec1928b0080c3068c323402180424554b1a85a080430bcc177802102de049c8a38ec100063fdc09682a509960184035914d22aa088c06083b52c6a40b483a93a901222faa0b7c021036a05bc0ce8057026a040c040416f8042451c0ba816f036a3e24265880105e60d7a1b0c5a111910d7e8a380612c6a41d44aa433b9fe212ac607824511ce36220bac003000e004400d811302ea251a0b7c003000e040c0918964816b06d40018007033a015c05d80b480c300848a691e48043452c26583b9004201848a6816f29f60cec1af8976867745340b794fb004206d4229813882df008403081b5099611348a695c320fe044c994833b067256a494693130a362fb46688f5106e2339a010d4eb00c2008418684cb0936135c8a681b50006001c1798ae706c204543b395c31e1a05bc07f81031ec64ad422f872b159e2d644e58b5f169a51047e94361861a2b9c4be816f08be2d844e58b5f035e2e1a0b7cb65139e2db40d787250626464c74c4061a9d605e403081b50996113426b914d05e62b9c3238f8d26262552030d14d036a01840b794fb06c23b2c9674361a29a0184a7d897880c306d4265844d229a570c83f811316324ca2010c4cb09ae45340da806120b60d84ae295c320fe113408a8021161e2c6619c928d2626146c5f68ca4961f135c265806120b60d84ae295c3022a0084229c113265100865938b3116522c3c01082e516310d86030905b229a06d4a7d83611f1204e408993291b362c921b0c4cb08a60d841af4453a29a53ec082806120b6135cb1a89790c8e2fec7bc4061a0b601821afc1b50006001c09280ff020605bc0ba92b503260d7a226d33522be20021dcc1b506c2114a030c4cb00c23e2c08b8457260256c4ae240618996135c0da83b9167e1cf41728ecd00ba044c0308f0c87730bcc7ca8e9309960d8488e800307721cf40ed88448773113426583611f4a4eec8a681b505e63e54a3880031fee2ce450b852d27a60ee41f94fa5899606d400180070a3614942938b390e290d8608b8003000e06d4ae18f0d01fe040c0b78061256a3b841b0852721393e6638090e488a7045c22984570cce2ce27cacf891f1753ac59f4f898996000c00381b5022e40fc456810501fe040c404925f256a0d8484e85270cce50827c3c06b071d3dee221865f18e11dce08b81b512ca1dcc81f4f5783264c8a0b3c72102cd3d5634c82711e9b05342fb814d17431cd45d04db98b3e1b8c3bc4cf38d32168220cc545226e075a127c41919e636e46da4229849e08a46da824b1d6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x162c003892504324574aa080d3122e2e9c17088ce81a7000c10c915d2a8253ac2c88925043a007c4958c4903b649bc2c5873b000e208c06982770c7e0bcc56a818f205a1e841ec90b309ca3d147b9839518d1034e2c88925000608648ae95410e76076c41194eb043a007c937858b000e034c3478ad50df640b41ec82fb0b12353424d80f881a7000c00f81db24de1cec7bd81b32629007e001804329fa04b400f8f7b03b6048ca95812917f23fdc08280810ea249bc14280d329d6139436f40d398e242ac17682e302b21324245902d01a5007e0218081000604a43a885910b161cec3478bfb0a5a28743638f3d003d2fee2c5873b000e0d262fb8348850b0a145fcc00303b6010c0408f3d02110a1600181db1fee04b4021808102521d445fc8007020a0a141d482e102b12fe693783d897c30634a694bdd97ba010401c8d2697bb46146fe4035806a4bec647802f1a052f465e88d2b0072380a5e8c0411a0d2e6695a802b17321e825e1d59907e92ec6003812d18461e841fa893100ba590491080d121012eae28d85270cc2588a5d0c9311fe92e7600195009737000c37e95a2967f15443088806806f4a1468180371ac50e7659f839c9733023c0d2464d804219325cbc4eb107511c62389294970f1c94ad98e9887df0fbc1f880e51ae516062a285809703156c8d945779e7615da005c7b51f7609ec9b8800b00f52dee3518b79a4de04da22bc117141a115a5bad2871dd92db6135861101d2192a451c37b11452d96340827b05661f1c3e687b50ec20014b044b61822a4ef25afc1bd144631246ed48d980f201f446c4a0ba972258c5054b59a9be3b9a59fc2a5031a37920e0c0071a76070259cd36721ad2ca639e83a0831f126c48d818e964f46247348ecf20ca344a588cbe1191905ce0b681730349204e9d2881326fd2bb60208c7e807f00fc01e93c095b72b6c5798fb915d92b5e9cc909294331cac3928b9685a7194416987f88787279c5758ae915e22bb456b85cd0e4e0f0a258c4b1097a2b12418c269277d06361298cac81df03bc7b684131efd05ee39d85fb0bae3714a7b908d26420e441c78a191f821544874895f0022004c58888311a6a1844a19960f261e06540c6817b0abd0d360d8834c964b290c528899f22062922580cdfd1c3e10d46b3449189222c04a684b2399f6365c1e78db296330f6481689e6961f429c8024b018cfa2f4491b47b38f661d4a1a3c545068d2bd634884e90c7218f469d4ad58d1e28741a44035807600d40208c6e8dcf3dac7bc84211b591b8637086e70ca12b3e0de8117058641dc8838c02945311ac2f34a278e5602ac192492b831624aa512cb7516f2116c5c04a23837a04549b646258b560c840eb84190c4a1e3a50fc3431f0d286e5658a6705522952506c003000e045c81f9081026a01747fb80d093972e644aa4459803611624bec2c119d6070a4bbc4e90c8d259693a86a291cf3ddc70b93cf1a8523566f18f3908c211b45bc48c7848a23ca449c6510d8a3b22448c4151dc92136aab93e31d35212e0198c82905f06fc45d482b82b21f52407c245176221f2305c60d0c161dc2405cba10c8d177610a8a3283a3000c4cf41c18bba0702074c82b0c2209ac173823f01d20074011823b05e2203c7cb86e90dc607444178711295e0a84405839123b621a4319480b8006202c4b4482f8c2209ac173823f004608ec83486ed2cba4d6c17886e90dc607443dc8217112643cc1ee83bf230e3fc2407c003101e18f437486e3109a1ee430881d11a7642dc057480f84d6212c308826b101e13a414882e726b608fc00181db026d203e448826b0c22000c324882b05f218441358f970dda1ba4371854d08123f9c1738611047e008c00e81db101e11ec66083dd077e2c744e48b4d141a2b844178b4e912309ac7f782e720d12136135884b85ce4a0241bc61104d61922415c26b0dda18440e8855105ce08fc11d965d002a008c3248fc110560f6a41ac3ad07b51de633288688b3b15343bc859c8e271c4c0f9482b8dd21b8c3dc91f32671203e30881d1212e4e5c2a885dc9017085c10782230bb2030a2b9c2990ae607d400e8822900f087c00390b68dfb080c1fb8d3a8423084450b4017802e1bf22f5c0170bd51ff600b90a08b47005c2d147fb802e3f822dec0170b791fae00b942a8f0f005c9324189802e06223aac0170ea91db600b87868ea7005c44844ed802e2132275c017109513a637486e30ca1139e0228fc0898b25848ca449f82062592108c2111db911be8828c428837229c0fa439d9dfe37cc1268e8c873730945918da7173636fa1aacc19093d0d262a687d70a690d1e01981d684db25bc08192b4802f2eac62a826d0eda0d1c5e18349002e4bd461c841118810d266238017084631021a3c0170856310200bc76d1836154400b8367068e0ce43b68edf07a62f0c623842718810d1e5d58c5504db30c41368bdc84e71de42cf426d89da4c14407879929b905164039292802f05145d5876d18362f0c1368017188e058413995a91756311c0b082730eda13b42748349068e567c51143479756311c0b084eb0daa0d1c50d434982c2139c50f834787a23152139c76d0aa213b427484eb09ce09cc19a8347144a23545148a2707460d548f84347988e1db42a8952922764a3c20d8c3884e713b427484e7141e) (ReplayFast.packedGroup 6 0x6d4089814f032e3d8c7109508822703e407f810302263f4428d8fad029d044e0bc83df01f230a4096817912f2225454540f983060a94001800701fe040c07c811302f64ad40ce80a3036a05b43ea817903c649247ab8c37112a0f7c54541e3820603fc0898c270bd20be40b680f905ca041401081b502b6000c00381e3293e138446e957d2bca3b820f1cd3d11ca2c549ec86b10c6a13e45418a3d155606bc4c9830f0dae470448f84b10fce526c0178819181646820c1c003020603e4089817b036a05b43ea90fc82f7000c0da810302da1f540a780651dbe549c0a5c6a328ea135a089c003036a040c07c816d0faa0b9407f81050042088c1018f630426544c0a788bb12de516c90484e11dce350c7bb8cdb1caa39e47578e5104f6078a07cc11302f2041417c814b01f2165c0bd96112afa41044af90da82f7165c39d80ff02f64e7c8e4895b17fd05ee3858d5e81f3008407c860502da0b94082817901fe052c7f981130006040c0da800723ce207485482c521fa497c1368ab722a6164ca7b40f982da0b94082817901fe052c7f981030226309c0da817b01f2479c162903e81f3041407f816d05ca05e40a58ff301f20be40018021000e423c296851f15fa54440c1417b825a129461c40f982da05e40a581130006001c249939f0b661b0407c94f6829703fc08985e9000605e417281050042001c0a5817b077a357c1ef8333042217e41c08915108a4c041ce8afd0b4a1814473439d81fe052c08982110bf221140bd817907be0e0498082e5020a245417c8d5f0c8e008485a88771dce534c299421182f205ec08983db04da0be40a58d5f0421060e43b911526b2060a136c16d01fe06d40018007126221ba108c16d00060d9c0828021036a001c1c78c3103264584046896f0c0905ee08180ff02260be40b6800306ce05e4082802102b6001c108817b256a4344136884f0c0a30c2108c5e90b2e25b444a8647171204ec1fe8e851ab23e745e88b0e82f705ec1d983b50a3a24c4878839082f7040c00180071e2a052c07f811305f205e41728105004206d42fd957f0c8e05ec0968c2f241221dc108417b82720e4447e93730fed052e08180ff0226309c17c800302f20b940828021000e17dc2eb85d50bb2052c78a83db073a044c2fb870b0e061c4408180ff05f205b41728105036a05ea1cec3db0e2204b4644953b241221dc323821197760ff45c4839d15b505ee0018007072204e40bd87f726e608420a5c003000e0eec00d8931011a236c24f41138006088c00182e501fe040c0828021000e3d8c109951302e6171c2f181230226045c7d88dc7071e148c0a5857905f225b41c983ab10e22a0c542866b268a2692438c87114a22af45398ac91e322b02438c72f0be621c43f4950d224a26ba620c6051dcd30e643b8ee6986f0d9c92489789863191c84f8e2919de3e6c5538e5e985f48347a94c29a29e045c07f81030006001c0339563256a127a353d0ab0d4d309e2ed88a884930634b0b400b8492002a2b9c7010ae502d605a90fc82eb04140ba4a198cc2383201bd4c9006d007e2cb801e90971cbc50c445980221162020c0411095184e2a89416889f184c22749598006001a4a5c94b12b1309612195be813f0f2404f47178e221c5a5d9c94b1c1d2e461868b90959706c48804ac7831a56da561c0071fe921e63998878894b04542524abf86ce4ca2552cbdb1765053e095814e94eb34bcad5429992520a641694a2d874602fa123cdb51d6e091c11449f3803e42e24d9ceef086a3b1a1cac6471af2190a045c08b031a0e54684436b86d6263a26bcaa5159628b456184d70006008410e89b313e62b1c0d4872105d2294c82682db14e92a9617884d7957e28b456184d700422aba25ec5bb097a2a1e8cb94bc89af2a1c55f8ac7145a2b0c26b89f3225e1f9c6138aa5097e4cfc6124c27945a44ec5614abf984e28b66148c2f159627cc6188a75145a1dfc1748a52945b2a1c61484f7185e28b455f4c31985213dc6178a2d05b62afc5434c2f85ce30a44f984b5185e2b1c00189b321de211c3f48c31224a2a1a618cc2913e606b425a8a75185e2b1c00189b321de20f4821942f05da294a5fbc2e717ed30be61489f3096a087454384f7157d30a617782f9159644d45434c27a2aa2b0a55fd19115852abe6138ac715962a1c4f980031366455c8c587e70fc22a943c187dd10e6451c557849b157e4e9475084211a452abe2638815231a2aba613cacb150e27cc8bc8ac2984b000c4d94c1b8072421a607c2250c3e09da2f5c61f0e4217aa34ec225181117ae2bc85eb0c9e1a72603c6a90db1300e629918697f73b5c33e8ed8974f0b140df95e08ce34c043384b338a9215147c241678b76059a4e0cee70856363a48bc3310f4649ea467d5f907b1224e6638cc51999220618a912d1431213626091d0904712fc6d1481b966a3c4c59947138dc61ba45e48bc50e2519d633a87fa8d8f05048e8449d98c22134126946a872b092467f42858e661b8c31e881a831f001c0ed8ff7187d051e82e80e519762204981813881f3163482a40d3938235446d0842d1e7d007e2c585910006001c06986930ee21b14a7582c103b630dc4348fa1124a049c1618699003e3fdc937873b05f603e4449902d1936127207cc3df0912051c76040d38006007c49581db0b22)) (q (ReplayFast.packedGroup 6 0x5a67c28d4b1c3e24cc7b0415782ae27c417c8ac904be05a4542425f82ae27c40108ac10966000c4d881b105ba0bac5398a510d6218d496b920109ae119c1618785152905a60ab89f100422b0417c91351591055e00189b1121224140d48169156a0f3426b845f02ae29cc16c8ac1096a226c41e904311a2174412f8a5085b305a455a83cd09ae416c54282d9055a294416f8abd23fa0bd456442df879a416c26b8a8502ae29cc00189b12b722b242608f410b32223a16cc3cd09ae416c542872b02ae29cc0b48ab50ca6117c00189b103520c4c34487e715921f74adc88891579055e0b48ab5079a135c329845f000626c40d4815714a218c416c905b150a0ab497242d9879a135c0ab8a510c6203ec0b48ab508be000c4d881a902b62b042a384b5113650dc41f883d150a2084439843b05be0fe41fd8ac9157a1254143415782d22ad41e684d708be055c16c8ac082af0b8c5648169156a0f3426b865308be416c542868927c247f41188abd0e12055c5ea43cd88b20f341708a50879b11640b48ab529d62b0422d815b000626c42658ac90e46444431a83cd157a57441fc849582ae1b2424a91770dee13941c983a3102e2ab2265c45902d22ad4a758ac108b612d416f87a688b305a455a94eb1582116c25a8003136206a4539845914a203eca17876520862a1441e906d05e22b2222cca7302d22ad4a758ac108b6000c4d88909120a090c2e8825f8a1e2b220b4c25f29d6097c82d8a85037e045c48384d702d20a9415693e1115a294490382330cde575c7f78459020e22e432241698d72000c4d881a904be416c54284cb159213043148507157a32cc3f3878302d2025c38c8aa28d73000c4d881a904be416c54284cb1592130431480f501f622b452882a522fe1ac41708a728a0f1c943578f4f22fe03d415288ac8997477c12fc003136206a456084b504be2b242658a510d72141c26b889b286e20f45429043285e0b7c5394507800626c40d48ac1096a097c56486b90cc61ff40de85068d732b0408b80031362241c2338469152a135c83b8acf0d721ccc33188dd155a2a14328834301561cc42e393a28997097c5648ac10ffe11a426b82c109951ffe12f8ac91582143e17687fc84bf2b0400189b104be143c48289090ba229cc52882d985b21ff625a87a7a1462a12287cac1096a119c2348a9509ae2b3c8c88a8484bf2b0439184b5022e000c4d881a904be135cb0888dd07f20d0c1e68467152a41dc55680ab2746485437b883d10e643221e6d06d103e48c212fc63501f612d400189b103522ebc44d83cd08d20aa441f883d0d5a143c53187bd208619bc12f954b02d1162607c85888f0b03e44454765a18a411486646d79f32480a360c5cd0e5a205a326d3d31751169607c95c2878f1ea4afa432ba20a0e820d1c0f90345020e021926f01f2080c1fb808311721e241958079174205541ec82f50c9a4c441e38f7e865703e402181f1010622e410c812d065616846118212865704b485a812d0d46010c0408049010622e43c4813d0486086410a80f90006080c07a82f505c22abc18585a503aa1e3c7dd832b2a4a27649f09117197a06a4393878486573c0c9c98e4481071b0410c812d0006010c04181db0b42308c4544083a4de04ec7c2821506ce564436b832b0b5a03e41018083126202e4b2581ff05f63f5c3668fce86571b041c283872b223e1403c812d0252080c001800706ce010c0688d7f04161b5c19593b30f4e1ffc3f985431e6a3cb49118b8e8daf39cc95c8dd88d8304b40a5466b82821ac43fe4645834a1d945eb460b8a360602050c0a10b8b1a8c26b45a58a8a3e7a299c0e501f20422295cbef24a5141e46e8acf05862832265c7330c7e06ca261c4c31a8a10946a144c3898639ec2128e78898709348328f7d084a3dda25fce1d1a0a375c70c8e1f27663f1c44c449f898615ac0c08de1097e39946888545093d130e146906109963c2a25fcdb31d6a0a34258d4530cb1124e25885f709261dc438282950589124e25885f90bee1c2425f84931d0112fead687d70d3213a432244938bee15ac0c085c51a962ccc7c284bf02e6124c42d8fd72766080c82e9158897f021401c81c71b6a0864785915927a60a340248f4b1d6e3aa418f8c90896318cc74082230c66352c59982031f0a127e9d98fd70f1e4d72249c173062e001c38486ff092604ac16a44938d9a40f48d8854f2b210ff670e91891e45091ea698be1279508a61148c63048d0f1651088231f4d0ee68ff86a482cf06a404b8166876b0ed417c83b5004212c21dac3bd12ea12fc1da89ef0936141a1dac3bd1d150eae83d90fd105d0e768ab8c81228909b63ac91eb040d08463918887243907be12182450c96184475741e381f206d4455419580422a0a0c1c4c323a632ca0b6cc7d02d903be07794ee8233502408c417b9cd6224a0b6cc7b18b233c20a7d55b217241c2089c3c52ad9041600180070771040e051821281ff439c30590de81f30bbc0a781b5020a040c07f82e501f2044c0b68173032a048c08a8fab11ee0e3a0a7c1b5020a040c07f82e501f2044c0a7816d832e3d8c7d6852b17cd053e0a780f9043204140da8173022a07ba0a7c0f9022603fc0818105004206d4001944902e60654091811526ce045c47b851b1756563461d94e2822704b407c80ff0206) (q (ReplayFast.packedGroup 6 0x87c0038e4d0e6a1a9c855928d0736132c1378a1685c70d9c2fb821f000e393439a854d1b71009e2fb82e3043e001c726873506ce153c1398709162649bc33395272492004c7aa8b8b07b6009c8af925285c717dc10f80071c9a1cd41b383df07b2136437684cd0ce20e9c29b81db025a2114171959515be1b9a171c21f043a04bc0ed85692442097c74982e302b114de1b383df043e17dc0038e4d0dda25e460f856927ae00d4333955b0a6a14dc26c83bd0e6a17a4366821d04320b9c2e088630f321b9417a8ffd058a085c8e18c5d20ba49ca338c3672ab60eec00d8ff7264625e20c8cff71586048c021812903e201740c8829b0ce1199e293852d0a3e25ac96e4645835247a418744b98972486a2e8c4612481060e04b81828b6703e484945998de21bdc2f9454784464564a5891428a1f0af48be86ca8a0f3bf44bf44cb84ca245224ac12b1e4d11ee07c81f088b303e445a4401838e07346f043f19a96262c68243cd97b659121dcce171926359c70f8e1b1146373a1d9c995135e12ec4da436d80ba11ea1a6c66323ed0d262fc8348860f03e4ae042eb81f246ea16fc0f92b890b760df8828856b225c4f7425f832610020f7d29720f62fb20bac73f077104860908f0f195d04861b683791d4d020e0c983ed06c90166610940918c9006602c801920b6000c0038223010602e401081bf21ca477c38087030426441445d922b11b20bea041c12100b2006482d80030446001c041805b041601f40df8d7e810700649458175205a020c01089e682eb01641c2801920b6000c111922516360edc109945d1e61020e09080590032416c001822306ce4a2c816808304be056c101905b03de090c0ba425fa0b653ac7cc8c0283df40b45938dec82eb477c17d4083a51640b4090801920b6000c11182e105ce53ac86f81751712020a0bac01920b60b9c170928b205a461c86f919a824301641c2801920b6000c1119225251601ac1528d9329d61c7479883b7205a2a6c4d48d4f14f5016600c8025a9d6168200cc02500064a2c81688950242006401180591e620edc91292612516009481688950242006401180591e620edc912800303b6001c33380af09c90166001928b004a40b444a81210032076c0119607000e01ac2bc8059244a2c6c1db87050db614b4a6b86672b22139417a82e7184a0bc45924059912a088c36580070cce0162090c003070a488495885a11fee4ec4b084019804a000c945902d112a00649588ff7076e489411182ef00b30bc4272401980324a2c0128895205a14b49bd84f1270a000c003807d02ea1e1468e878926de4a2c0128b230006366c44a842b00b251546934019a5162f740129385205a000c0038019220a1b440908673268e3ae42d985b129ae1b6c09d959103ae094c3ca87cb00fa0ad445494f2824300949458d9b00063cc444a902d26f64e141b3800700fa05d468e94d70f122c8c26b842b04a246e43408f251e121e3cafd874b09aa3c6a00cd28b004a225481681210ad6457491295ff1c46006479894f9076e0ecc498848312a900668ae805b251622540018007057a2f3c08a801909c90486aa08025251622548168003000e3cc49bd812102eb01f468e896882433cc494580251b36000c00394d709ae1a0476a854d2b21016617a84e480af3444afe8eb4804b00942a6825f13ee000c003805702421a6402c41219e622e0c512405980b2090c02b802504be27dc94580030c7e0484003817501f23fdc4a3412189ca3e9c7a28f1f1c320da48c4405980ae009412f89f7029a2374aa94057804a1534001857900ae053470b86990d1e3b9c5508aa31352291c9a181ef0b8e13a202bc25f25163c74012854d13ee015c6d68431083e3dcc7b588bf251e183c272869911ba06d4075405784ea009612f89f7000601ac2bc805901f2279c0128aa1154626a45e38e8b27ca55a487b85c7060e2a6a012c25f13ee00941b381210b41009602c928b000615e4a66802500ae01e42d08bb116962d4c5a893771391009602c80f913ce0094080825f13ee000c003857917420fc416e89d313aa55a44eb42dd80b2000c003802504be27dc0808ba107e24a2ca66806b0af20b745bf8b7122060ba459a42dd88b611a416e937716ee23745c242dd96de23745b94059804a4a2c17982f505bd009612f89f70006016416e8025244a4982012c12d15d227dc945802485bb016412f89f72516000c0358579025a0b74012cc9b004a3cca16ecaef15e226ec11ec0ab0b9a0d3202cc25f00b208f401182d92352291a16cc0f90c4d08f6523824712c246a202cc07900b6016400e825f13ee000c22185a111ba308c3799501047a091c5778af113762b84575911b15d1097e03e825f00860b644b88a4705b2010c16e928b05e60b7e27283c51efe3c7c21a8dae85b30b640218c4900fa000c2a6852f287a0b7c109914085bf0b6403e854d0a5e249c2218043002a08f46a68a4685bb0b64021807d04be168422180150e660b74371859c85bb1ccc4b886a10cca090452342d9854a01f412fc25f00864a2c16c8d8f1b2e33cc5ed8dac85b34a2c16c8ec71366153477394e722ce2a2a16cc5a10d961684aa08443008649bc8be82d919e61534624943d04250b660218015000601ac4d995431c2208f464d8bea84bf1684021926f220a14bc15e854d2335) (ReplayFast.packedGroup 6 0x2fe20acc1db0faa3fdc0ac43cdac8a0f34792842d1b2d0f56a0c8bdb11f10f0e3498b8b07b50e6630e86fc86e3114c680433d9b36495217bc93f15050b361b88ed2854f32546768ca318f109061da94c2823b17dca12400f801e03542a6811d0ad2167c12081371dbe01942a6800f29520472120c56913ee007c608411d801e03542a6811d026e09044f9852e8483035408e813724de0b347238e55085635da08ec11d0482003c76f80d50a9a24943cf868f09d109060078edf059a03542a680430102016c36889271c8e39547278e3f1b9e3ea41b49189048a38ea08ec00f1dbe0b3408e80430482020446e805b2392391c72a84111ca504760078edf0006001c06a854d124a1e7c34a868f054e15ac2978bb904324d6c08e42a7801e3b7c06a854d0f3e237434a892521fa019449382a712f20fd417b432b84ea157a166c00f01aa0b3409b8edf0f3e003c06a82cd21fa15345e180d5059a04dc0ee954111ba1a540078edf00ca0a9c4bc82f78af22a3c0ab8a5b1526167454685cd0602197439686a90ff50b36007800301aa153493789251fee0bdc166801f0db6122400c42cd81aa003c2a6892505ee000c7fb926f000e556c2d08b8322aa0b3217bc0032a022b8c1fa42cd8a9a167c2b387710bd2556c24483b7205a23546a18e171eb224cc7bb42a7a9d6477c19e414d806640442d7400f829a003c12082751e990906001800705ed003e34786950b2e163c0a680f90006001c06a854d06560064874838b001e287456a81c30e160fa482e85f50a45003e874838b20f653ac07c83670006001c12084e509ba18e417a86fb059a0bc400783c2848343a4816907b29d603e407a8003000e246c936940b2a82090411182f105b609d422e4241a05a2c64003821504820e6459b881b153a297415395a68657053413a8003000e05342c786950d1e035419590fd20f653ac2cb80f90a9a4174627874d2a823ea41e181bd05e2085479393b7217a3a0a1e1c70b000e088c120855e865753ac34786950b2e163c07c8003000e01e41c3812907b20f7c5d08ad509e624c4404820f074613ea0a6c003000e03542a6813700f20e1c0a6858f0b2e1a54347878500320f0c195874d0f722b5437d83d50d8a362a1e1c0d5026e05342cb80190f0a163c03e8385070e01e44958c490006001c1e181bd1afe4eb41ff821520760f621ffc00705d2313a1e1c68f0b2e163c003854d04460904109854d0e161bf4308863b0abd090631c86fd0df5053606a813700f20f0c001800705ee31242a68241284a05341098ec2878715341ff40d58c6609c406a43498d0e21fc97140d58d3215349d38348811f58b432b808f01a90d262a6821d0d320b1408a8c2d0b1a000c00391dd06910e9e2a28fc885ef15346e192e10692166a139c1af0356266a01fc03f1ac509062fb85f910160bd4345418f8b9e1c9c2f9417d8a8a07a2033c17d031e06ec9e982f10a9e0be4001822300ce2ea42c987350ee2439435e80ed17ca2b420c7c2f502fa0bc42a7851f0a3a073c0c79347058a0a541068b8b0006080c1cd80f5097e127c261849283231b7c20b80e70735063e0be818f0432083477b80670d7a05f42d08733052a2e2c178854f05f2140c44a83df15a1063e17a817d05e2153c28f82c52a9e3eac00e869311ba08345c586de82fb0b9c28f82f5031e2efc0be854f0ad60be482e81f51ffe4244504418f82fa363c2a789b282fb0bc417a82e705f205f42c98003044608348ef81cf0a3e14749a38877032248941c28137177e063a0c8c1cf0a3e14749a385930a9e06442b9823f20d22efc7cb8b8b004646a444e83df1fce294c84083c2832321dc0c7d171048e42ac24d95dc82fb019c17882f505ce147c2b5876726ce05f4ae98d5482fb1ccc0d994eb177e46a456c406786ce009c459856b004e0d9c2d0873300ce000c7fb801922b6441415e81c507b206ccb05933880cf0d9c01385a10e6625e48a78fab00ce15bc70286bf05ea53942d0402786ce009c2b5821922b64f4c0be90b90a9e25e20bec02704323c2c10f80070ef103b68ac864d00361222013c21f000e0d9c2fb8667004e0bdc0be85910b16486400f91cb12ae01942da83d301da04da0bec3670bee0bdc013821f000e199c39a955b04e6146c2a78065074e45540be818f1f5e1af432886ef12aa076c0c88626831f25549aa841682fb009c13983670bee087c003866705ee153c03281db0e6a102c45086bd0dde121c0c791a9048205f4b2243a7843e01940ed8ff70e6a07141ec840b07765404021895484e70d9c2fb82f7004e1cd413986e5074e0f7c93782f501de116409b43a786ce1cd413986e50d7a1afc2fb82f7004e0d9c1d380ed16f10e9e10f806507363fdc0ed8043025203e441542f78e6a15346dc82e3843e001c90c86da804f0b8c01385f7043e001c726873506ce0c5c1d38b8b0dca09cc2a782f709a21034096826f20ba4da43378abe881b17dc10f80071c9a1cd41b386e504e6153c5c5840d15be5912206c5f7043e001c726866f05ea4da217bc5f7043e001c726873506ce009c1718317074e1b94139854f1716199c26c840d0cde4da48aa82f6881b087c1b38955081a00740ed8abe89b317dc10f80071c9a1cd41b386e504e6153c5c58567062e556c333812d04de42744bc8e93025653fc9bd8eca874f)))) (q (q (ReplayFast.packedGroup 6 0x39547578e171ed63ddc497853b0aba180c19180ef025a336c95789210f1e0d9c42493130b560f4c7ac40ef8c3e03ba0d0c26f0017011c299400580a6011c23d8053000a187c034840a800b014c0348243000a37b470d8dcf1bc219fc005827b0f8e0aca002c24300d2068400080391a2e342c6888d4704f600143ce807a83431524200824300d23ff43c8874f03423acc71d8e891a221574ad0836729f60ef475a85150da63ac41e986251d55068612185491ffa1e3c0348f751caa002c77340698a9e01a4121826f04ea09a493781a11caa3b9c66d8f791d5e385c54f827b0f1e3eec2b189ff1e850686937829d1422068465c8c9d1956333c6498c7704f600e42b192f7254106861588fbf034237b46e78de11b1a2d920d0c5491ffa1e5c3b081a1247a393a0d0c5491ffa1e543e587970ec2068491e92e91d4506862a482cd03410ac63408e3f19720b34a8e8dec853b49bc2a78eef19c6397475b8e1f1f7e09ec14e867316263d2c182923c853b4ba43e687612b1a0d9cb04429b9dce3b942078ee880d303e4034804724de43f4007829b093607c43d58ba3048e06fcaee429b801e1164077415f9062091a047c0f912cd01a604786930006001c034408f800611642a7800700d2023c08c80f904de01a418b80470e0a549c361924505f5046606a870b0bee187437e9260811f1a4c34d826f01ca000c0af82d324c2083c1378659057a514a034c26f01aa153c937804716264da4001806901ca2c5c0af942511524982034c26f062e049407c812b008e285c57e87090e22023c03490ab06820462034c55f05f6065c034428182e61252132c26f018a0a3410584b0845b104c66c418f8406375c02d8c05008a555470b8d67082a3854213818f085a38641de8e1f0e0e540c4368e128413098c20a8e1501e241a480b8f631e5107fe7b98daf082a20047b641f78aa22db20f3c24304060fdc30d8c9b12be2bd4309418f885a3f620bbc42d19b5015e02b8eb51cda39920b8c42d1eed030e75a80571cca344473692bd0bd2030a0afc5f70bf20b4a062c31704c60a3492e8f0b298e55fc36540c3818a498204cc00324c101be2cb86ca80a739c479180531bfa15146938bdd00dd02363d9820880df49ec7eb878f03ad014e69382c70b5a37f401c808500de3c94007808d1d8e53743c787970f2a1e4c7eb876b0f96217c0ff820300a609d49ad8e97048a026418680c30ce655cc44a8c6b0c8d02669ad8275010a00e404c9271245d026613a83bd112a55cc0bc86ed29d60a02029cdfd00de3c940468ec729ba1e5c3bd8039058e365c02980991d2e09ac8348f1b082a3c7204ccdfd04a24baa029c09900de3c946fe8085001e3c840468ec729ba1e5c3b58d9703ce1bb412885ad0f1e3f5c0ff82030f26217c3ca87cb0ec23f743da8039058e056c0ae815f05f609ac74b80db059605dc029827b02e20aac7238575082d014e74b8203001e37f4763880f045a3c6c28b85fd0c0e28c4412804900a6063c7ff88831b8607da0c7d503258611c2029c0ad1d2e3b1c6fe880f1e3616b42a28c171c8e081402985bd0536113c14e41779b2e3a5c7638dfd04a2003c79080c30ce6370c157817184f209ec7238c0d22b63c244528cc2818737f4158841704f209ec6068e46813301bc7928dfd010a003c790808d1d8e53743cb876b1b2e079c376849b04a216b43c78fd703fe00e42a2830d043a0ba452a81570b9e17b43f586790f91023603782c71e4a003c7908dfd0072023410193b31fae1e3c9af408d9e4a09c40428dfd007216b42a281c7031e365c04690c127a63a5c784824b01b60c7c7fe878f1fae1d240248b470e265792046c271062e003c79080851bfa00e42a28e4729ba1e5c3c8876b0e9e079c3768f1d05f6056c0b8817724fa026481680c5047e330c3a889692a1602342f480c3260e0fac464423f86f603320f3cdfd00723c7c44a8ff8831f3c940078f211bfa04b4661818f1c8e4b3c066418f9e4a003c6fe93d31e122324489406f858e37f42a284891b2e063c74b80e5074e099458b823f2412186413c828d1c8e04b4661804f068e079c3c782031f76485c790877124c2110c062836700dd0e9e0c78e970912365c6fe8039058e151476382531ffa41943ca82030f960394134823f2412147c30a86191ea609e41d3877129ea14ba1d3cdfd1d8e094c30f8c1d0565063e2448d97010a37f401c82c70b5a15140e3824d0596180c7fe90650f1e1e4c3cc82030f6a217c44c8f1f074e3b1c0c78b411e361e3432d85d301be155402487a51c8d0e9e0bc8dfd0a8a3ff43ca8865182e09bc18b82fb1e3a1b345a183a70c6e173c3938674831f37f412684891b2e00e42a28ffd0f26217c44c8f1f02f2114c3cb876b05923b1c0c78165034e06a45e983bd205a120c27184dd0dd63f920c7c0390a8a09347fe879310be22643cb876b0f1e419430185ad0efa1e043c1904b10d622340c786cd092616fc1de92832059124e2e7947b1f8a4af40058758831f15147fe879510ca0e9c31b867f031d114e6fe80390a8a3ff43c9885f11323c7c3cb876b20ca02142d68c5f24fa2c641de848309c61b341788453074d11c6788902d08e1122607a861f0799114e2f48dbc882f3c2479088c917011036890920f21dd102e3519475048e294a1ffc945012e281450343e985ea) (ReplayFast.packedGroup 6 0x439406a85790582126c00182b300260cd4037922516360ac402c82bd0582405c0b782e512a101be03780588567153c1a082b28563326c0ab82b1133d0ace02c926f0212000c00385c70b2e1a6c872857905860a9424d9233034e055c3b482f68213163c1c080590d3643942a780d50d260b040018007008e03e409590f108b22034084905d06821eac1f7925127f6137c1e1903d0731016602c82a3031f0e1c09b809f865a017a02cc2a3013e0cb402c409f85461a8c2a894eb210a3cec1b38003000e19cc49581371892301402284e711ba0d04abf95470566133424c860f12be03ac0de8223042625f42aa809f2366063a159c2a31e761a8cabf878529d64d42151c2a30d463b7c2a8833f026d0a8e2a7958d05450ac652793771491027e6a38f811dd636c47ae8e1b04a2027a151c13724de259214fceeb1da60dbc773429d865a000214dd44d1dcd0a4e00c8003070a076c22188ce85030dec1de904f0e0e4c4c7b5427b9a0a38741e88e1884cb3e4470b422d9e924f4c72d42058c52489a0f9c1a502e64c2415141f188c60ddc58841cf9e0a3b441e08ee28343150c43a8c728333520c2f7417d81ea303a08dcaa1235e29ea06fc57f09ad020e9f88665001e4962034c5bb150d018e7b191cd034900165628a9908c2584455c400180a6000402c8edf000a49240a54005808e549c0028edf04de1164096826f08a209948a7892f28c2291202cc0530002016402f812d071e15d4137818105260a0202fc053000201640028f751dce017c1c18e171e860c7c2ad8f7700c6154413a8b6d08b23abc7b58609048a21f43c78c331cf1018e03485c480bf014c000800500be154413a8b6d1d5e001422c8f6b00b20e3c66d8ee71eea385c019824503b21e3c3da8de701bd017e0298001029601661b38005070e0e0470b8cdb1e8601440be8f76800b017c002867300c6016413a91c508b2541202cd0a9008e03e4339805908b2042498080e3162651d40c0865880b319cc0e7804704de51d42a78b1312da4c045c192030a5a42741d4805880c70014031826f04ea51d42b5926f167242ea031c04701f207c400286730212038c0318b1321a6020c07794750cb20fac05f40ef8c8e1ba45da4083a1a603e482e942307da196438b406380be011c07c81f100c6001433980832ae6451c30240838ce601a48579155217501a61c7812d28e9018e2a78551081604b41c7405f81f2001433980471dbe017ca3a826f02563f443058f26800b001426b405f8a9e42e2002c00506ce3b7c02f86a3184651f445982190e76546202fd4eb000a0d9c137812508b2583c2704005808e001402f826f08b203e4092812b0212417479384d700c6583ca7582bd09c2553c1c740638aea58c482981f280bf001426b804700be154476f827521d21164007838f210a2db413a81cf01f243f483d96111746434c2958f8f0655017e02386a3184651f42a7896d00d20124031805f02e607c412395d31e16080c9ca8fbf00e21d6c3ae8fd70f22074c70e93c91bad01a62b58e0522b2553c38084c5017203e483d917112962032002c05b025a001493784d70d460e8407c81290aa22db43808f2717560a7a002c12d04ea49bc2e2400180a601a400280010106396472e867d0b8a020c0008e5d04de11642098e5281070004034808304de052a041c45901de35c404180ef0cfa066422c8001023604b4116411b80d21712077c083000201a470f811b28ea03ba08dc23f025a338a077c0011c3e020c077819919c503be00080831c3e352c5e0836f180a3d2a066c269008e18ba041c0691f0200047c18e1b0a9203d473e8d470b5a00e4a6e878f0f2e1e4c7eb876b10be49ec9d98899040a34e48028bd3083249f47e281a92476430a000c0011b9e3b7c03480cd071e154408d800101de020c6f040cd80d23b7c13a85510236116400080cd025a37b2077c27508b23852041cedf0392011c03482750aa2046c22c8001019a0d9c19186091c3637b42ae800301f204ac70e800702123c9c29c802301c6020c33985190b5a375a066c3671c36373c6f08e150d0609ec2b68e0b0706324c184807b8a723872000c27508b23b7c1b38551023601a406681a105364eac077853f0d064cac428874b1f760004951824505390006000803919fa01ea077c0ef1e8d0a7675684d51d450a6e14d853f0aba1a0c45e8b03048a32aa14dccdf1d6609140a641a1819a09d476f83670aa201a4023800301f2001c084802301c60684096812b0cb20e3c04186730536337c5538f80853706645e08c768343033476f836700d23bac29f81a1070622f465c41a180d23bac29f827508b23b9476f836705363b4cab984410ce63582066c069019a38fc0348e5904ea116476f83670aa2011c001812d01f204ac003838f193a042482e8f270066008c07180830ce61a4416196111a6a46cc11185550e35020e97883970c9223ac37480830fad03362a88047023638ec72c827508b20a94341824514a64214a75800301f2001c82e80cd068208dc9a840cd9ca6103c72b400580a6001406640ef9ede231c75940cd819a01a47ba8e551dce385c7bc85511dbe09d422c811b1ed63abc122827b11e6037c7a187b707063f0c90b8cda819b01a47ba8e551c2e3de476f8367025a033466d400580a600140d0840104de116430f80691eea)) (q (ReplayFast.packedGroup 6 0x55346a181d90f1e1e5c20a84271fba1d8493a91992b5235046a28c77002a0ef41e9837b006258bc69b800919c907ae1b381ea83ef07dc69341eb9a9234146a3853f1a4e15440008cfb2a9a350c5b68d1101b6092c0ec8415084e1e3c3c88d411a8a1ed43a7860f0dda4a3c325867304e216142868d170a2617b43e4822f29264b9a0dbc00f1a8d061e04b91ce81db008439589e501da1c2435481870d7a1afc5488b1f036e29ac8e8820901f61f7c52287d1203e2f2a0c3c9e51532455c8c988ae81db00844f281af0e5619cc186818703d6291415b8ee701da02d40ab8a3b0b9e08c454c915707ae1f7c33c878705c229aa118c18703d60bd452241eb804227940d781bf0e560ab431894390bfe4b943f08a910dea21cc26482871531061e01089e5035e06fc3958673061a2a5c3378457054a0adc9718a45223a1f8c31880fb0ca21ef412e8737280608940f58db51a1a061c09e80c10cb108260d58314829f1ac445740b5a98a02d415283ab029d07ae4f28a79109a2a620a7d4c5016a0a9454981150b6629e44f2917905ea2a6205ac06b016a29e400180ed134e2dac0d783150fce1ddc8378a8c816b000c7fb94c5029e07ac56182a50182179405a88ad041102d600194c5029e07ac076820307ee08c454980b5188a2cbc4e18b2d222654d431482f5166102d654982a5016a44fc4f242318bca0304a6282a50413271c1fa414fa98a0a947a98711218e084a076c231298a1d9c2f4894f054a053c2a6854f00a603b485a820904d20a8c54540eda98a0a943b382190bd2253c0a7955b01da19bc2a782430c9a456400d8adf1b0a0edc8168a8a81db153c2a682f31ea645c43b8915900ce006c326915d01da09a41db8ef9205a31a2118d4c5022a1d9c10f82a51b8a0bd47a99171046208941428ff71312016cabd85fb1586014c104874105e609ac63482a3ab2210d459142858b6627945358a9908ea29e2104c76700a6090c1de91890bd20ff46eb85ad17ba142a0ffd44d1ad5079e9bf911f012a16e480541c181f22b5a0c0c1a9035e281a0b7d12720dd047e6f88ccf06de337a05ac0b50ee5027e002812b013d00ae4cb89c313a20e744e64005853a001200ec56512b500160b782c305820074005802b0d960604002870b12b6177c515927520fe0bac2af400582de1b2c0158003000a084c8af80bd131900160c08003001654a400e90cf02de0b0c015850f0d960b04339957b1f5640943df907f05d60d144538c9b11c2079c3898b09000a12bc08f89ee830305bc365802b003a433c937846f0aca05d68af8212805700ac0828175008a000c003800b06b205bc93782c305820074a9495850aa2498ca9c83c5021100ae0828175008a002c0b78c0511ba049c937801d219e0ccc1ed86cb0a1e214c01585250a5a16c41d4945f030210144ae402b8006001c01581271b320eec4b480f308060704105880482eb0414414915f02de0074867817501aa0e3c7d594290d9505d60ba858f02de000c003800b0a9e1a6c4a982eb20fe0b0c160801d2b9105d600582eb20fe05bc16182c1003a498ca9c855e82df05bc151809f026e011400583870d460f6c7e0416f8546027c09b8045020a002c1c390850006001c09a811702221a8c3d48943189235fc4958785003a433ca9482d702de0bd4a5a81fe82df301479d83f50d461544022800702de49a4a2f8215050a0bea0b7cf3b000e25741118175075a0d5204fc09f05450526023847a803b0a7400e4075a0c21bba037c0030fa901666d78f7f08423db200ec0032cb600742a8861100b20b049168ddb2502123c01181c12676264202cc01d0c2204d41358b60803b2decb2d800b0582405c127400b80b20b04037800b057a405c00e82c30936000c33994eb00ea06d4172823904764a04783801502220524293851f0836551c0b783d31fa20d9c2d2895b0706232c9fd82a50dce07d404893b5236608246b3416f80b20b0415e806f00ea0b940b7407580de007402c82bd058201d47c7936480eb53ac02c82c100de0af403a406f80b20b04001800700de0acc34886970aa21b843eb95f32bca14d2159c32d0002126c02c82a505820b0ca758c9b03eb4b34527406f803a256c037801d00b20b0c160855103ea0f4ca7582b31fa2068c165895f09be45dc17d42cb9f1e2e6a159c1f500220cd402286ed0e16016415e8703179253ac00e82c12c025794a0e836309c25184a3441f580de1c0cad481a30dda4394272406f8006001c381806f0e22240c38585d50aa217d48aa8059057a41e42ed85d70bb217a400e81f52b5e52447e041f580b20b0419a81f5000603e40958be883eb0cd41e983bd00b20b04001800724ae257c2a88367003a0b0c24d86732a8e07d403c838324a24dac0ad95dd056214349da91b310ae315c68242b1a90a36c20fac003000e3d9483f81b5161501be00e806f0aa24c82037c5d9003a201ca0e8059058653ac15e85db054a0f9a00ec54f00de249402c926f0a9e01bcac6915f0d360af416182c10006001c38281f51252217400e92ed2a9e11220fac0590a9e01bcac6869b21ca035416182c10936042664d95dc80df016434d854f0d2649bc15e8003000e165c2c7810900de1c1437d86c50562006c0fa8acd0d950ac68728003000e136c19a947309bd01be02c926f021241fc1c085970d36) (q (ReplayFast.packedGroup 6 0x160c28893cf0f2e1d840038001007201dc018944b00e2025c56e4077801253743c8874f0a8a007c10c85e9190a36c427793071b4a4f4c6bb403b806200ec0188077003e05dc0188077085a002401c800700a6537458987970ec2403c7a14077801e001c00494dd0f2e1d840298039003e338c061803b8b2e0b045224031801253743cb8761003e095c1258077001e338c018803b009e3972061cb13201e3d2a03bc007001253743c8874f0a8a014c10c85e901864f4c03b93070a1a397471d8673018b154441b40c3800e0024a6e87910e9e151402985e900763cbc03bc2b11f062cfc2a8957f106d00ee3c9885f0f2e1dac004803904320314061400780ee00ec068832d000e007c2f4800909ae307c2a5935d0f26217c1e786290b810346007801f0012338c06883771ef101de196801f0432002496785e900ee152c2f4935d0c821e447c084791e9101de2a5834326ba19043c88f8100cb5894116403ba57200ec2a5832d003e40ac81c8065117a372a032c895077a086432681bb2bfe1dc201dc32d00ca007e10f803b001e007c937813b00a62f740ec836725ba07dc03b812d008604a44fb87d51afa088c10482431f2e2f82104c5e91ffa1e4c42f8429041217047bb42239ef20da47a542098c52135a03bc1f7043e00ec0ec8367003e4b740ed926f17ba014c00785e9044608246b38db51b6624ec20e80770b5636acafc8da884130824117c4351c3d08262f4843504123e12111c03b043e07641b381db001e090c8d48c9b0e1e2c5c3b84209886a10c449d841f1efe16ac7b895f91ec107de01d81d924de0cbc02941d9807649bc00781d903ee088c104959104ae04b45914223807607649378053001e0cf46e89188841300ec9378053001e04ec5ee83310fe2217c2f482091f0a40147404209807649bc029800f02762f7419887f110be07dc0ec8257025a17a46d990051af507de01d926f17ba014c2f4820903ee3bb4a6b8e430a1507de01d801f03ee1a0426b420983b200ec93780531dce07dc1298d9b231107de0ec803b24de014c00795912571076601d926f00a6003c09d85e9001238749c285430fe206de42f90051bad00ee01d821d03b206dc0fb8e17025a359c70e807b0432087c2f48009041208bc705858310a2215c42a874b1f761fcc42f854300a6088c6e78e2324d2456c02d85472afe0adc21690dd1c3d088e70e85e9001213541a593271c2a088ca32870704f5088e803900529d9082601d81d9036e07dc0969547043217a460293d300a64e149968dce83ef385c132836f041106de0ec807b007604b4aa382190bd207dc6d98f7726be1e443a781b706ea0dbc0298c051e9106de4c181b683ef17a400482232a9207da111c1d900f600ec093812f025a551c10c85e900120ef41e78053180a4d7c3c8874f045e088c2c1422f8aaa456c9da422386ce22c20fbc1d900f600ec09695470bd2002473c935f279e16043c885110e9e11ac2c141d99cfa386c7c0854500763dd40968db12a8e17a400481d9161e03ec65a41d9877a507c022842d1f823e0a03dc53f00f500ee0ec803b03ee0a7c10c81d900760d9c6e28053265e087cabd91551b8a01ac10f821d09ae3d4ca9294bb0e5206c4236850110821dd406780a9146a28e20fbcc0500a500ee0ec832d16b207641b3832d119254c42fd87430e821c74abf83431b8a01ac10f803b1bba527c7a9952506fe52ea01dc1d906ea385c0ec837503ee0d9c19688c92a6217ec3a187410e3a55fc004803b1b8a086410f85e925f21e543e584d727a619e47a98a652a4a52ec7bb893b174a4ff42d485a7172d07de1968009079e507c1ba8f7683b308642f4800903ee088c19694b324f20f3ca0f92f90f221d3c0ec422383ee014c1de8dc5265e135c27394748413301470541f7843217a400482090072386c0fb8dd6841308246eb8e7f1cfa14fc9af92bb279d08260fb8e1b2a923e020fbc1f71c3a243c2aa855d2c0507de29f935d0f261e4442f874f200a076695581b7a60e08b2068c5e91f0a338c9058e80815f39549938f42811f26948c889ae800f007c032821f000e1a4c7d08869001e0b0404783cc801303446a581b71a0a002497c87910e9e02bc2f4854b0a7a34cc0ec93071bba342a0ecc00906ea350a057c0af03ed034600484291a8502be1178d45015e0764001820901a20024682854b065a2f74111830d05d20b6c95c836703b641d45e682d91a3619cc68b8d4d0f9102be00180d1015d08be00484231a850766004832d112a40e46a1842b0822076467d40d18012350c068842b19f507ae00181da81a3350c00481eb1a8600240688d3306d234142a5822f122631da117c20301a234cc1178009065a010c02d8081001e0e22117cd431a1600241b493f7087e11046a091c903d503466a180091a0a152c1968bdd045e345c0688c77085633ec21484230822352c6a28d4125ea0fcc0078d470722334cab18d0a81a3350c004842b19f6017410183f7001210a421184111a9635146a0926d01a2121c05c8788845f350c104812d19f610ac00442099a8631dc00483771a0a0cb495c8411085210ac81c88951a82352c97a8cfa83ef350c00481eb8852352a0ecd2f51a8100266a1800119f600242168d4a8013003c6828d4703d60024682800119f6092c0fb8d1080133524693800119f6) (ReplayFast.packedGroup 6 0xc03b406580060192015c0030055023e001808e84e7000c139415980060562031c95900c50dbe00183fe8233000c08c436980060eca1acc95917410d564ac8b988697000c505434792b223621a2c95915e907ee00181fa8683256461f433d92b20d62198c9591fe9086e4ac821a8643000caef423792b208da18fc95915f90c264ac94ac860b256438a42f78006414216bc0032a490b4e0018ff6859b000c5e342cb92b21b0a164c959128d0ace4ac896a838725640e142b192b24fca151c00312c50a7e4ac894c85132564362415592b20552142c95924890a064ac91fe84f7000ca7e426792b23e4a118c9591e2908be4ac875e845b256437d422392b23ec210fc003137d086600189b8842f000c4db4209800626f20fbc0031359076e001899c83b3000c4d441bb800626820dbc0031329060e00189a482ff000c4d1417792b214d20b8c003135505a600189a682c3000c4e44121800626ba084c003139d03f600189b481bb000c4cc40db801e1a9206cc52f00cf003c03340d7877a154494790e901ae50546c788911dcd035e978953e81930ba44ee40c793221b8424284e281872da45958b8716c502c607382d8815b3c141268e9081370ab426b408d82423a7474a8373194d01ee314865308be4b9203bcb5716aa27245a6845f294d0196801830f035e273a02cc1b1030200845954051a1f2467a01dc1bd0cc6115a01cd27507b100c61c9839c80532a4c53c83572321008e2cb955e803f000c00f804302521f541688ff70086258402d8129024604b40ed8269185e3bc200fc01f079a000c0ed83bd0956008c0148fef138e003c02988c92571008e1e686110006076c91682671aa60af4148828905ce191a00fc3df247e0f62003c0310bd2008c004801f001e001c70e827b1c32324c70f8fbf2b0e21843b5842f00a2058493e8dd6800f00c40078009000e00e4599935d0f2e1dac01d83b500a2058493e84331d0100ee00480070062003c599935d0f26217c000801f004617a47be8cdd1b5e39ec802805906ce165c01d807680b3008c7be80090bd2001c018800f16664d743c9885f000239ec80283bd1b5e007c66e8053043202c400891591cae013c02c803b24d63ba202cc031000e000400780230bd22ccc004935d0f26217c7be8de91eb6014c02c8031003e008c2fb817f12f50146018805324de000463680230bd236bc6b38db3079636d2011c051004600c42f48009001e001c01c8b3300a600040eb8db31b6a1e4c42f8de91b521c1c9868daa80af2a0cb2a8a8080a3007c0118d6700020cb4018800f0012324c70e85e91bae482c2fb85f9278a2c1ca2b4023803e008c24d80310012003c7d1805100ae31446708e1d1f0a071c0038b331072014c3c7879707a63f5c7ee876b1ebe026c19087d9010e0324063815d00ca1db473f883320fa4a54210941a80af0144018800f0012008c24d85e900ae014c1e9816900f64f3c2d585ad1ce901ee2a08fa3001217a45ec8c931c260c842d58cbf200e302c04380c9018e216c0ae8fd71fba55b46eb81cb1a5a1adc032876d1066108423f4065809a03643a440578062003c02b40518046014202bc007045d014610e849b14f646448aa8aa0804700c4011800f02e23e12011c009079e014c01194651c2e1c1c20a8e14804700c400483cf00a60f247d1800f0bd2014401188b70b5a019402b8707085a413a032c031001e3a0202bc0f5085a1b9a028ccd719b61c1c20a8cd8804700241e780530792008c73a8e790e0e105473b4023843a1b342a280091f46075c3c9885f0f2e1dec3c78fd701ea126c10f927b058e0144011905105f646441219155026e12344d780fd054a0b240648182804700c42fc85f7043a0ef400780f509360bcc87081092bba1fe48d482570046085cb038d9480a300c42fc85f701ea17a406b80db00ae1fe41318136806300c42f48f811c3639f42d6801f000e337c0298d392ce500c602880070002014400480070af201ec9ae87910e9e014c00f80650bd202346428dad06f655c40188176811b002403281b707a20ef42f4807b00a2001c9ae879310be37a43c8874f0f1e3f5c0298039003e06ec45b81d924f64ecc17f86b10186335c66e870719b20c8c06e8885015a4c4c1b393070b0614342ab85590e3e0232061c1b701860dec1b381b700a2001c02983bd209e55d438395a90dcd030e0288579018601920ecc0510af2007c0328ca11cf20dec06141bb801201941e88051000e01ec9ae87910e9e014c00f85e90a2216b42c18ca11cf60d9c14041b780a2002403d935d0f221d3c3c9885f003e01942f493cf200a1444650858306f639e2061c0310185047e08f946080a3007c0288c9306f6385a028c1f70002359c0298009003e324c017821900f617a40db827b28ca076438388511c2a0c8c06e8dd7110a014402781ba836f0864032807b0bd207640db885483ef007c649800900ca17a41bc920b1bad076695593070377382c9e98dce80cb387429f85e91eee002410c801f007233841bd935f09de01943c84177865a03460008d8e81870024017807b043217a469f80c310ae21643b08799259601c4024935f1b9e438c70540c38bd2143433980c31bda1a0c70b40c380f601de07a800903d24cf404b8add048609448d48b7520ea3ba2018c0090bd253743c8874f0a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c745a784c916ae1a74aea408d94f6279c0ab81610e5e474203dc2450119017608886a2805b53ec816401b85d20eea009c0070b4100468a3800329d6008416483ab29f64ee482d91df157e138ca6294d70021000e0df804300de4394071812d0246010c0df870300060c2402e835480071cf43a287370e02010c0038019037e0084282800929f638b427181550006017402d8ec511923d4c1b740038e8a1cdc380804302aa121c02e93db0005004600881bf09924554009848b00064a6ca7d866d071e1474498878905460eda009d0e50dfe00440df84c900064a6ca7d866d008e0e3c28f8079025a03ac11b4003a2aa000c1c480190715000ea75915506c229ec001816116aa03b4a624011a1ca1c0437f87030e7a004c0088353228e006c01695bb0f4210240ce829f017602fc1988938805b06fc264848b07d60ec424186590f120cc410d8647230e282200dc0130022451c1a890e50e7a1d0437f87010042279c4e281bf099229ec0fa848b07d60ebc1d88483034a088c03e8137054a006c19b8177005a18741318b891b6a03ec5798aeb00f6294a016c73d25e1006e1c880d512a9004600990e5037e132400883630036149c28d873d1b860ce44aa839b258600b200dc01106c6149c28d801321ca1cf437f81bf099240646e190910322565c070958109160ec41a0865906622afc8458a088023439438e802113ce27140df8a7b0022006c02e819304ce0ac409e82a501ea0c4c3f3878302ca005624d91468027439439e8741037e132453d801306ba4e6c999851b02720ce415283ad0005004e8a390e50e7a1d0438187010e3a00844f389c5037e132453d849b03de0a9418987e70f06004c00a852306ca04b46e183cc802b00844f389c5037e0cfa009ca7b0042279c4e290e50e3a06fc26487010e061d0439e81ef054a0c4c3f3878309361bfc1c18013067e0d92009c51b0a4a149c3fb90f10026005483f83b728190cfe08290f5032507be86981bf1ea60cfc0f7838311862b3410d433f80320b242b041efa5fa149c6e194c101d628220b1c1ef0ad215c435240f781ee058a115c0a9045509b6027802e8457050409f826c8403080c1dd410d821a0f92017c5ad010a00bc03883e50eb63f5c424822b04010cee7b183ba850b54e4142931e85c703e42c48987074e0baa164c011003606fc133402785ea53ac013417b907e1f04173944f14d101d637c893e804f05ec0888075004e4c8203ac36705f2044439982c9057a0f34005807527162b92164c367013e04b482e92cf12f2143c99141b3822221e20bdc17b00d60444399947d0dde06cc17c800b026e417455f417b82221ccca3e86ef00161a8432f86a3004e06cc1648019026e42440bd42c982221ccca3e86ef00161a8432f81b3038a10141b3811112aa0fa40bd4111801e0bc4164811105c604da164c2c905860b8e171834511850b2617882f90c7e4174371873301d2433c5e4811105c643f479d8c4a822304441e281110c7218f44038b9a83f704bc0024111801e044437189908223450c31e86390dda18fcb119085215a2eac1e180e9050207ec19f80451f82027c41a811100ed07ee37695290c7a18e431f9623210a42b45d583c30cca03a4164804300fa23ec19d81fa85931bb41ef863f175642b41e5944307d20b221e5c63d0c7218fcb118bab0cca4264a8982f1118504460888a2e87870a045ef87a92a0600540f583c3075e3f04a2143c5801e3cea1e1c6632bce0a02171c6390c7a201c1719142830f06a40c343c18a0e132a02cc1af00b100ee161803a8777001c461421d843a38421d9c0e517f90eb61b38c3a8753090c60c43a7825a304a1cecf7b25b9097e12f84f4867b03e419e4399836a03e48af95c505d6133c4008399001625521ccc5a5022a44321bac2f301f20e1407c844d06ea06d407c82bd0b2e0014365810508de0e64ae295130a450e6607c838486eb001c06a81b501f20dd21a5c1b501f20d9c003834b01aa0dd62d0800508860e148af95c513950d2e1b3811a860f03e422642a38182230a0fac3f31185046e1518007036a001407c811b03ea014c2158db083eb0be417982a5060d046e17c8007036a001401082f3054a07d408d430785ca008466493d911ca1ac431a84f9032a264c24d84a7060e2aea0fac2f9036a0014172802100a60f7c24d94c303ea0dd466488e50d6218d427c89930329046e0ab82a5096e014c1ba811b199216ec7bb42a385f2008400382f3054a191ca4f909f02a63e0a14cc0f9026d010615194b900820d2a124c20d053107c60c681f1049107b60f688c2872f15dc0e14327864e54f21c3cb7d1ab62fd2167d611229d008e011878481b71cfc06d423b8c1a1a7a11cc60d27a905161678a4e81930bbc0644075a706326c03a86cf2969044e11c931b0475021e0ab831523221f9c3f28777103221ac0898087096603f2089c4b31561021e8c883b5093601ac92191210a6200bc04382eb13e9021e04384a1028a044a0b7c15702de06dc4f789e913c62d24895416f870e2a2407e8ab102de44ba1c3c387030629f454180ab097643da1c3d12f22f21f9c555948d02410b26169838504f60b24464800915161e6c0b44385801e0dfe93783cc86ef0c0c054876c81bb08344614041835e037201fcaed008200fa1b9c2ef089901de4ac94768007) (ReplayFast.packedGroup 6 0x3842be862d2a69056e2bd85cb2695048e52781ad02ae12d4833883d10e6056c0a783d70715038652781ad02ae12d483383e7077a048c47188df05fe11a4339884110d61dd441d882d1022412c52a81c52a6a15e41a081dd0412170c42d88630e963f743e780e11492085c1dd830d055d03860d686c126fe41bc92180e124ee0f9425442178182179489995370f422934525839308f908265cf86ed1ef9077652781570e5a17242f885ad0b5216ac83586c1090228cc52491331499071625a86230cfe442c9a585c92011048e0e882ff147e055c5278469035a0fb4104809d096a419c41d904b107e21ec091861f1f7a193c37c81dc8247238c46f873907ce293c0ab81c5149a048c2ee420994aa055c52781ad04120fb417f84b520ce20ec82592c10c9e1be451f81dd822a0ae415081dd042a1d645194209949e055c0d6809d07da0bfc10f8217043218a415c80b11ed206f481f820887db293c23483ed14850f9e1f38a4f08d212d478043e785e20f9a1f6cc8b149d0f9e0ad8a4f096a139452a86730c8e14821f2c5a90d5e1acc80442ff85fe0f941788a5487cb293c0d68157096a419c41e8873029e0f5e16d8a4085ff293c2348a430556322a141c1bd000a42f213fc097097109f608881c483131ac40a082ff04fa0a0c13f8189286109f635882ff0ea60f5c3ed827d249d0f8604f839087b702c465c43d7835219aa1e9d4eb14a50f468ef8a548797544c04c43c9a6c6013c5d6407b80f64fba1e2c0091b66190402943c381f657c2110c5cd015647ec32e813d09da125c40c822084ab35bc12a8e3085b302c425685c480af03a4940829700ae288c17d41cf80d6034419694d6816301ac068832d1dce0d9c0bb8429016224b46fc80e700f20b6403580d1065a090c1ac81cf231102c6035817704ea01ac0bb80d11dce10441b380b11de637bc3208d18875f366c3418e36847b1c9c11e868318290e961c4913128510c961c286a285ab34546cf42b389064b0c203852d25650a0692790c3044a51ba0afc15f235109b60d79129061d0586106820b2132198416a402d805a0582053c097253a0c9405280a71f7e0f920a1c26d1b0d048e396960d108221ac3ba883b0fa2412c4238143094606c42e780a906ee361c835966d00aa499c9a2804d0aba14e40174057836a03e409a403182ae008c01894eb0082048c3968281022203b437286eb00ba308c24d8a190af21654159808f21b24ddc9a28a7d0dee173c51c86bb05ce0e4c1d7805714d10a0601194eb1d7a00c4544802329d6464409141e784260eea091c1570082048454189ef158a044407686eb00ba1a8424d85790b2a0a0489683d7223e1f9c51e85cd267e1aec55583a5154100c601194eb02ae1c8436681e713c6048c01883e1010f278c4f78041010e05ba0f3c02329d601040ab867303ce45e40c183ad14fa0ede1d8821114f50ec60ab8721077644cc1f98a81072651121d6d215108221ac3ba84bb0e421734055921f26ee4e8c8379545012a319a0f3c02329d60104366867302ae04845418123225e00c43f383e10b9a57a461a881903ce05ba018c6cd006227bc4f483bb226652d48c84031a2f22aac1dd913307e600c455d4123a9d6008c1d6812315410eb601194eb00820e6e25e81568717290c8bc89dc86df2a0c5598f67024102ce703805306de4ae40598c9286df014c95c87f51925037e06f815686cb48941dd4007800e5852030c00700c107ee00381fa81bb001c06e416f800e05ba0f6c00703d9021e003808681b3001c06c401d800e007204fc007013d001600380048527001c1494273800e09ca012c0070049006600380188133001c04c4157800e055a1b1c00711010d86003884a86bb001c5c941a3800e068a1aac0071165054e003815286a7001c23b4351800e3112190c00706410d160038b908683001c9d7433f800e110a19cc00725610cde00384f08663001caa14313800e2d12184c007215d0bde003859a856b001c3a342b1800e2802151c00715f10a7e0038afe850b001c586425f800e2bc2120c007160908de2e38b8a84470dec2ae804f167616120fec0070d95044e146811283eb0b0435141ef822235720c2c18503de2aac5138a8283df1ca444b921b015629f20d2c00b282900460088136833b09045454193832e157a0c8c3b5030a0bdc04b82b4830b060c44b812082ef27040684161814e033a0aac8ff1fdd04e66868d28824745e44f340ed82220a12075c2990081038e101821526ae07f2068c053007b32e477680d100023b6c2d58ded24de3b9c0228d8f007a038c3399475112255647e086cd077a1062071d26f1dd637b46c7803d26be1e443a785391dce355c6028ed281a33b9c02280d11dde4cdc7748001084e363a068cee701a2109477440d18e0e3b9421080d081c30f24afb40bfa76641947eb885b0c6a48ba01dcacf007502368379349126a0d7a016c04d009e48e200ac18502c9000e001802d0029000e0468003037e53ac8a394fb12f24b3c2b4955b26f6097a046d1df00220234a7592f0811b53ec046801521ca1cf456940bb953227948c58a78811b09bc0084015802209bca7591df1712477c00a94eb22aa000ca7d86470b42242a00ac01129d6455407a905b02ae008415281bf0176005404640bb93ce29ec6ff87e30f7a2b845aa81410286)) (q (ReplayFast.packedGroup 6 0x135c06f831700263baa08bc36709ae037c08b82a5037a004c81f90fd2042513416d82e91c4e3c1c03482451d75045e0de80a509ae0d9c16981eb022e03d41f4822f00ee1ad409e819705d201a466a82a92aca286c4ef84bb1d7d045e1b384d701be004c17882e900d2191c0e540a585de135c06f83670026045c052417d82ae185c26b4167aa26492a08bc027013605ea011c02303460e62033c0670611043e170806881570bcc18340a586963baa042d17d0775009e0528a83004205f40528a8323be2a240ab80270306278c0558a7b02ce29a4170808500d102ae0528a8323be2a240c18157032a2a040558a7d033629fc36b90e5022e0d0c380810f08a9066e0ab81951502029454180ab14fa17348ef8a89004e1c9c329845f187a509a055c0ab014a2a0c1dd91df15121abc0be802706ca1b541f9834314fe0e4c1fd845f088d06560528719150505f624d80a5228e2a0a0bdc2f300d102960ab81830362009c47488ed02f60b9417082e713c601a4544862b217e12ec79585b900a229ec35583b114fa0294206417b82ae060c013872711d223b4534817b05ea0bcc54489e30d6223c40b384bb242a05042dc8a7b107620f41d887d110e629f492686d9081a180c052417b94d2055c0c1802700d205ec17c8a890d6218ac902417b80d229a401389e3028242c2055ca79004e11ac055410f87f2204a055c0270ce60d440098f74804f135c0c180ab14f2009c544819b032a29fc230810f13c612ec0ab872d0ba220f4821883b0fa220fc410911b14fa06c48888a8102f601a416082e114d2493c861817d113d05ee0c182110efe48c453d8a6907f22fca087c02715120bcc172806909f229a2055c19b032a29fc26b818302ae00c415282bd0582296403480ab13c60b94534944f0f86210c22d953c8157135c01882c100d20af452c82a50306066c0ca8a7f015629f408783b71511043e0c1815701da126c0bd90ee8157065453f84d700620af452c810f0602066c0ab818303621cb405583ad04fe2a2453d873304fa2a0422d8fec8337085c26b419589ae085c26b88dd0686045c0c1815709ee1cb40d88195069e29f405585cd22124e8c035849b0b4a03b475e4195832a119c53c419589ae060c0ab81dd09ae085c26b961107f223741a181170306055c27b81b12a7a20ec41e881120864dfc53e834d14f2066c013806b151216944f18ebd032a48c486181d0832b135cb0888dd01ea08140ca8635041201a41ae959d05262cf2102c18302ae0776410883f2a7a085a0cac4d72c220fe40c18157086e07740ca953d268620f437b887321050656b0883f9032a2a0c4f188ad246208120eec4d703ba085ea758a8283bb135c46e83430306055ca9e883b10224dfc53e834d14f20de40cdca790306135c0138a8902ae06c40cd88dd2c220d0c1fc84670966112c8d2883f0af2200c410820906fa077421d42098c3e18d43518205858201a20cdca790306135c0ab872d14fe11842e8911b064e20fc53e80a9104e28e49128343229e55040cd41dd865a060c0138a8902ae06c446e961106860fe48848acb14fa2a04233832f089610d453d883f074620841ee84cf13c648c444f81d180d20b8453441cb9282095206fc67301bd07162318ac709f9061eb20836b280102b60c680ac82bb15448ef805b29d60e52040c277045201a203bc05b008601dc040415ba8c6234a098c2f500d1048e3bf810b85d201a2042d33f0b7622348eb4069810a01a482d8a4280d302141e98123026207440d7808523be19cc0ad8069050a0a7c15886d5280a13048ab82a3170e1f9c1208777030e1c6412f4069810a477c52a815b024627740ae813103a202148ab87e70fc21f9440c887310d6042c5758919123a130445782050dba1b5481880690dee1aac35685990b72024c05591ac8217455c3f08873010a451c263820503a2455c3f2886b0fc221cc339808523be191c0988afb280a22bc36a8f790b32042c57b415d824604c40e880850b76462c0ae89fd0daa27ea0aecc3503a1056e04283d10ce602148ef8647280a117c7bc406983a206bc151806915d104c60ad813114a5056e04291df14aa055c39781d12a1a1f8c3f2887b10d629142bf948b0df219cca02846b0d09040e2e38102826353ac042412380420212085c0ab0af21a0c5c68a1f06bd0386842800f28f902962dd85b702b61cb43c6878b0ec61d5c070921f243602941cf40e1a1de21043ba883b102206c404a92c926ee4dfc965906e810b038452195d9010a293c259810b05e2048a085c10b15c9048e1778a028217293c2348a5308ce12cc24d808502160be407689f88217280c1718a9881c3021417789dc810b293c25a95dd05e229540918a4f096a055c0e8805501c206b439690670b9e21044358089037220ec82587590aba1fbc93387752cda41ac52995dd0e7e0c0c41f8821010a15743f78539009e072c3e8837b044617ac01783230879021625a805500d606b483388410eea59b404a886b0e5a499c41d904b20d616b404281cb0b9e20fc4108847038a03d40ae8377021606f41618130838b12d475f8439064608aa091ca4f035a055c25a9067108e1fa45198123042a290c0e28a43149e12d486c41c5a2ae087a091c2f1149e06b40ab84b520ce211c3f49125148503860e88a4f02ae12d40ad84690246) (q (ReplayFast.packedGroup 6 0x3f040c1c01f05d200c4121838506ce01ac1ed84d7075e05c20bfc06b003e0f6c1c282d9077a05fc1c1833305d2055c018802709ae00b4155922503060b5ca5d823d14bd060e01682030466481c32186051cf21b343dd8f7682ff05f400f416f808205ba0bec36704860ef40b8d18900a5007e00f8385028700e4174806b065a022401e41298da251fc71b401f82520084174801f23be53ac0ab802700ea2a6454589e5231605a2094c143070a04a20a1c2f502e2090c0a1805305e6139444a8075231105c6174838500d60bcc02083bb005205bca8988c922fa453c11386a282870e14094801e827f01d4044918901a104a6035832d007a00e403a808905da0bbc0284039808a0d6a00fc12903d60ef41c2801f00a609dc95c83df05d200e4afd807511920eecb08933307d63802094c1eb077a0e1465883df07b2007c0298277257257ec03a82cf119102a60f582d3008604a4054822e824701ac0bb412183d60b4c02188b900ee09ec0fa8cb7072d043609683cc81fb07ac09682bd28c60f3207bc05b0e26191a064c0790e26082c4b483a7068e0bea054c2d30032003c00983391b3a308c5ce40a78cd20b1204ac30f268209ca049c12d070902261dd80750169015610a813480a32a4c54c89e50246360a027c215023900be10a8016805b0eec00bc2ef20b60d9c08e815705e2048409f802d036e27d446288c113be00bc26b801705b6278200bc6550362173c054872d06061ac43c380170ff6168c3a9876f0f5e15f42bd87db2cda029c067402f805a0bbc0ab905b05e204840db81b1023a173c4fa858713ce04fc4ef872d037a0c0c39f82db007607f4002801d05061a944f080c901c227ac4f4864f0d621f4c703805113da126c110402da0b60bc409f815702421cb408e85cf05de00b4339873f05b60ba40fe801d0d461a94034861f0c9e00bc0dc845d0506013c53b81410785013e0ab81ad0efe0eb4537402f81fa0da43f5817e805b06b40ab872d0b9e0bbc26b80f705de00b40ab85cf06ce02a401784bb242a048c8ec938100aa20ec2db8095009e01c4825875b1a3e081a017c157015207240d6872d0b9e0d9c181891114ce19540f081df011220ec420904b0fa213ac3ba886b040e1664b3680cf24ce15f4017408982ae3af4877402d835a055c2e78367028602a43ac87ad0f62412c3e088430eee219ca9e92152cda033c04486830cee24444868a6701260254145802d0219050e0ab872d0b9e03de07e83690376195407b883b0f0e0b6c0bf4121823a048409fc2b902e10486174812102ae0bbc4f780a90b9e0b6c0348a6102ae2b143908121035229c4615911503121f1401d8ab281ef419c0ab40a7828641aa028c5cf01524e049a2805528da01445f840978a521f9c3bb872f014e04fc29487e70eee1e0c397809701ee029a0bac6b10502187c841417185d204d608a81bd026a408425282ef197504760b88027023a416c51e4171861a0eea08ec3bb05d2076c0ab81b10e5a0bbc4ed84b509fe20f4821806911a20b6c51b401d801e007408e83bb05d21cfc15d80690766091a08ec2150061007609b800f0002006400e838500d201e41ec804312622584123401d803200041ec801d00f20d6200ec00f06490006000818f0039040e04f81368003153c081831724de0cb41dd800122be04720a7cab1269203f2081c317003a009c19681570e5e0e041dd922504061a4c2c782a50a9e49bc2bc8001268231b400487df0fca1f4443585f30bde171c2e685c90e0a08b40b88ab105960a240d785bb14de2aa48b28103210d0476184811d0425051682d8ba6822f385c7bc8257000236b2081d1570fce1f743c184c10d5e2e1c750842122d10076007801302060d54924926f03fa00740ba4103a4922de206fc6c714e1032e46681d6814b135c013809b26b218c41b7407b80f6235a04ecd211e0a3b443208df880eb135c04e905b00e9027606f80750042477c1b380130776009c101872b014a055c04e81b713ea06bc18a81990fce16ec2db8777019639f460d8e1a813b009c0d5807502ae1cac18a814f1452029403a83bb06ce055c01381ab0e560c5406f81030fc221cc4a491df054a02740a282d303d601dc4568c99022d053e3f0887323be03f40be8145029e05fa0bed1df01fa1f8c43d80df0d19040e01381ab0e560c543f2886b0fce1ddc06f89492a2605c42f98103019d02960ab80a508d6009c1528dde814b01ac06f836700263bac04ec07507760d9c04e80a52772009c39591df028a54348b787e1193221cc08bd225022d0516013809b021d045e537814f156102969dc8027004227ac23285e70756276204ed3b9004e0eec06f802106ce06dc4a4915102e101d608b8027014a010426b80df02ae027403a81450df219ec9f2911f13dd051601380df0082055c03a82ad00d20bd401380df0082055c1b38075055a01a41528313062a0b843f1887b0d0a11b4a26961929e2123203ac0750691027608b8027014a135c0a2817d00d2026c04e417d828a0d9c08b80a509ae004c30f81570776080c18980270082037c1708199062a32a43f387df0fca1e0c3e8886b2916172caae89ef12022b1453886210da6467481791a6828b045c01380a50082135c0a282ad026105161b392e3293e05f204ec15700d2051404e862b059a27d208bc367022e) (ReplayFast.packedGroup 6 0x34c0348317018e46a2066c0d3019a184404ec09d01a3580408891c4819b035c069809d077603dc148828f051a034402380e5019a3d8c4549379025607ca068c0d701a603dc146827900d20274000801518da034406582bd0f1e1e5c03a8fbb0ec2525407980da81a3035c06980f700d20af406840f7813a405c162809f0016093a079c0151cba08fc67140db9b6a005464384451cc1035e0698069013a05248d440d384d2098c04840c5802a25ca05cc337003a0cfa04ec0b904d2039400a809d162e1c3c18b83bb01a620c4904901728a60b1429382e505ce420432c9053041e0f04382873d071a0312069c0b901f202e4134809d054a0c5c15e8027012a01a407a82250fc61ef412e806901a318c426b409d817209a404e80c785b6085409a9208813b02e41348069004e03447d488312412405c293851f05ce0274063801d05ed031e351809b14110276034839d0d46031c04d8ae7013903461dd80b904d2005407280d701a609240f68b3901a2007403382b481a7005487e80d281af0eec0138015017209a403480e501ae082c1068249052e1c7437f8173028e0eac0d383150fc21f94439886b01b603cc5e78579004e055c75e8599011e4364562828713dd03ce00a83ab00ba4b3c01440db804e01a404d82b517ee0a6a06bc3bb2a26035c0078013184623ba06bd4d927d600546609541075607fa069c2130e223d4a068c0150721031e03480151216094ca5140b9879a024400a80d50722024418b83cd01d209ac00a80b900ea2e9c1b980288173024418b83bb079a035430880e904d6005405c9281277a52241728133193206fc062ccc1005102e615e8091802a04da02dcc7519964ecc64f40558c2604444af403d954a1904069401fa1ca05ba00ac05b025a005403e801f062e0eec01e81fb00aa154406480c50c260c7c2ef895c80ab016c096801f00d23aa400f805b062e00f40fd925d00a9017e38182351151015601e8001119a007c02d831703f60b1413c84d7065a0eec101812d02ae01a408b800901224d7433e857b0f1e24dc72e403d80b60c5c1dd801500f2049c00f8055001e032401e82c500be059c1c4405f81d24bc201ec05b062e0eec00f801500aa03241e5800f025a01f4093836700d219cc15e811103461a5c34882fb068e25a405c8f63041e264480d9061124603cc01e92b9077a031c1df403d81a2092c01e405580b604b401b83170776080c00a8367003e04ec0eb878f1f76035c02a82c524ba09e41c2805f02524ae202ac12d00a9035e02d812d003e0f54034405b802a01ac1ed801f00d2016c00a8031805e00c2068ce9d1a1e2f0471c405b805a026c10a8026807b33e46cf8bc11ae9005600a8045065a007c034806b00b63b7c096803d08f6063202dc0151962016c0fd815709ae01d439380cf82d20a94035831700c2009c6a78a8c80b7005400f806900d60cb401e92751281015e178821505b604d403a85e0802b007c5fc806b002a015c1de801900b601d406740bb82d20ef40ab82a5023606748ef80ba819f05a41528317004e046c32289e480b7015c1de8019002a0b0c08d80cf0d2e044402d40cf802a007c034805507a9015e00a8037003e015c00980751c0e4ae40eb878f1f76017c051c07502d20a940358317004e016403287e70eee41bc54680f700c1017e26b8157003e01a416a94190af60c5c1dd82c524ba080c13c81e51c96392202bc0150586015c00786970222046c02dc2c303fa007c15e8127025e01ac0b083cb29d605ba02bc01506fe007c0348055176e4ae4a0c4055857a405c4aa40158146015400f838501ae1a8c02e806902460944068805b07422ca438e8015003e01a41288245219e017c6c095eb1b110056013806b00ae0b9402083150fce3af43c18777011e4644067801513dd035e351805d00d20bbc16d8b5f01b6061c82d8b9481a331241c28f3b03cd028e00f8069164609440e74055803e01ac03a92b901a254cc02a876680bf37349ee401f81ae007c051832d025a017a06bc0a3003e04b4035832d007a027c1748088815f04b405440a385d2007c09680a3003202bc03c80b10062009c26b835904d209d415584910aa62ecc52e40af8146006400f8003010a01d404483e9096d028e00f812d015e02a405140af80f20d641ec40a3877a007c096824300d604fc042c12d02420eea00fc06b003e0a9415f80270582135c39580a3010a00b41218385056e0574602922502fa01f4aa3800903a61e3c7dd82f3032243948a386d70e0602bc7ed9098815f0b0415280090322477c06b8c05244a080c26b80af04c6257415981510cfa36520becdd503b105761b38053078a46242158d9a8147007c1608085005a080c03c84d7070a090c0be8c050302451c87284c70e02028c6bc815d205223340ea878f1fae002491a86e70cfa3e149d98e80814702140c090e50e0605f400f8c050dae0b040168203057e009c26b82a5070a090c03582710426233405181d50f1e3eec13680af08be07da0c0c01f010a00b40be8c0505e60afc035922502ff0bd40b7417d82fa021600f82bf05820adc1c2811b004e135c152806b00ea27940b481811b821f9c3bb906f010a2a3200fc385003e0b640c18551008a05fc8ef81bf115a01e462490e529d600b41ca8e2f0e064df44ae417f803e0e1416c817f00fa)))) (q (q (ReplayFast.packedGroup 6 0x2e402582a700b605b481a841125e633a2025c1570e5e07a499e804b035e0e6c96f916a809b055c39781d913ce29b44ba86c6807b01a401e82750012024201ec09d0012008c04080690036080c0ab82e9004e1cbc17082f501f21a8c05084d706420e1ca8690650fbe1f4491485bb25bd00ce17d91a317c6064a004c00900920054019800125f6035409d81d70f1e3f5c2bc8157054a0c5c01383bb26821f94435820302ae02741f885ef2766029a019c023007a00ca024c26f00d100f614e800982ae0a9400a80090002035401f813b009201a47fe82b705820afc3c78075004e0eec1ba82e11fae4d04101803d0fc61f7c026805a8093027498581f9062e36d41dd824d0406036c02c400980120122026c7c1009901260118033862e00549678391005702ec5454009801201a4138800900d20afc17983bb02ae0b040138075056e0a9446682e126821f8c3ef87c1009a03da004c243004600ac02a831704863a4c00a907f054a00cc002800b2a5206d40048b0903222a72019c243054a00540558145001206449fa402b813a326a011c023005600c400a803325f6008c0158367077a055c95c84d70e4e00b41018215004e019403481d305e60bd43c787971fae1d8402d85af201e01cc038950d00921f9c40c937f00f6021c1d59026810f42f475e9191155501ee04e90b52a2637ec71e40658136039468994dd20c6035a019c023002a040c011802b002a055c26b8727005a085401982f305c20bd40328137066a000400a80f5020229d403d93b92b2501ee0138ebd010e023c8c880de80cb009c0ab9513018a1c0c87280411d7a021c18a91910fce1f7c3f08ac500ca29c2019c02b005a08540138069013600cc10680ef013a0054040845901f234c4773845104361812019c02d0406135c19983670066015483a91dd228e0c146204033802a32e4019806902ae000404e808101a602b403d80cb08b20f242bd878f1c8a11cc720402380460b0404c83bd00560d9c011824302e1013645e82fd09ae07a499e804b009a06bc91c875514ae05044ef4099804600ac04c82b71f56000400a838e8133008c137827101320c5c152802b0796080c01382f505e6090c1b3801502ae135c8af82130b8e1c0c87280411d7a05fc49f9119030a05348328e34814f0274732824d1d01016604e930b065207e46da824d017e33da028d1a3017a492a011c02b06ce0ef495c80510586014c00a8023013a00040058005066607bc0c5855f0472498a028c02b06ce0ef495c805300560ccc000802d042a0b1408a820309ae01a41de808d00a203e402c408d858a4bc43748239178a029a028c09d119a4c2c6da862b00a101660008115013a00540958f2720ba082c0b3838e80a3027419493d103f100ae028802b05e60ba417082f500b253ac01381570e5e010475e831523221f9c3ef87e114e227bc56280658f061f44439817480b3055c01380750112019454c816913ca29ac3f387df0fc201648bc87830eee1f444398a9302ea023440a819e80f702740c68e6f049a398a028c07b018201a401583bd013a005495c81c5019a003c07c907b01860444842832b20b60142061c02b00d2030403d83bd2572033404e81c52ae60f7a03dc0c100d200ac03d808b801e022a03dc07500d2027400a807b018606f418d803b02c5030e00a8069013a01ec03a83bb1932220c0f1813f07bd030601580c30182031c16d82f1042a04d42f040c789ae055c01383bb0ece4d043f38777011a544c0688edf018d034600a8cb9000201a404e808101a6116449a8ee727be2fea061c07501830004034809d002a002c002809f036607040c583190452157c11d80d0805700ac198802b00260cfc06a8001013201a407180c3013200ac00080d50026030403480e3062e009c152815726821f9443587e710321f7439786930af202740ab83df02f2048c11b85f281c702741ea40c186620cfc00980d50002026404e801500d2317406080c39932547cb0840c1813a005424e402b805604841798317004e0a9404a87e70eee026408b808c80570ef404c811f193203040998317004e0a940a3815726821f8443987e70fba027400a83df07b2126c1c982df00fe2a640ab872f05f6302401590d9018653a4269818b0c3e301c2af40c3942a45145b140c1828e026408f8c99062e0ef404e82c502723fbc8f3866f018217940718015060e009c152815726821f8443987e70f0601a41ef83d9145a126c5c58393153200ac02c90d901862e9c07a865915ce04f474c81651425030e54c8b670c56030a0a3c099023e32641de801500ea04cc967413f80ea01fc04e948681c711640714133813e5844071c05501c501fe088807e82470bec6048a9902ae0f64912839300564484507914516b5047e18b802701320a9408f815702464d0208fc015023d048e3f38777024504a602381bf1ff63f92091d225011904861608074822f0adc8be40f7840600549ca408d82ae009c0b48a8d00b20232071c06904060c5c04e801502d63594466832903f24ab479b91b10b5a046c3c786cd1fae038a079d5cb1129039604e8ecf048a3a7a066c0cd013a364474340dbabfa33da06bce6927663b3a045c09d002a022c05681f10c820712069c09d031a3a3a066c2450496363a063c09d11ea01a204ec0c70c22034c04e40c7819a) (ReplayFast.packedGroup 6 0x236121855e811704748638068810f544c08e40819152047203fc2430ecd01f612180fe80f7517c08e4073801235f2038c009095501be121936880db070c0344065a3c201a2031d65300d1017e198806880b7468c08e405980124f5a02ac2130239014605e811c809b083c08e404b84d201a2023c10100d101160048dea808300246fa403f820e01a201ec0091bed00de0048258806b00241304033801237e2018c5e5023900ae13a8068803f0024649400d800600c400f8069001a000c05880238136009a00fc0090006007c13a830b03ea135a00fc003001a0eec018800905b20bcc17a806b003e008c9c2802b2a2605ba015c38904d63eac5de8fff217a4fd2011c06b180a48940b7401f85b2431c03c807d115a06fc85291e104620e9403e9337228d003600680030061005e00480270776026c1018df71ba634041b88deb27661e8c0d04015801237b2006c0070012000c013809b1bd9001e0348003000e1a8c13a8136800f01a400382750019004600884d6801b000c09b400780120132001c015002e000c003800900ea0af40fd898f1f560b0c0fe812d0486018464c93bb2c2201fc28d8527202e192c5db4007800e0bbc00b811b000f0c5c0018017002a001c006811100150036001801504860b14013801702ae001c39783bb001a1b8c3748bc5019d0036001800705ce005c15291df003e005412182c5077604b4097800d006e008c92e8155289900360f58045196200ac454945102b1001e0018017002a001c15e81fb048604b40f582fb0016518c60480092c5e12aa005c1fb025a00dc12180fd0045001e001801504860b1400b8a99025a049c0978007006e002c0518022801700240ab80270e5e0a9418887e70eee1f8c3de806b0486089492e825b00c218ac006400785f60eec0228cb100de0b440194003862e005c08d8009000e000c14e93ec8007002400a8243000e417407a8017054a000c04f82bd004e02543f187bd04c2187c93194eb005a01443998bc90165000e00b8007002a090c0058e07006a000c152949f003f00240a98e26800700248ef800305f6191c57383bd058e38cc7048dd9122e3422005c017000e00541218459008e14cc0058e9303fd002e8ef812905f5001e004800727da001c00f803d001607bc75e8040807b00240df800527d9007e03a8007802e005412182a5000e00fc025801f004e014408882e70046044c01e4051801202543f187bd15320d5c44b86351e2e285200fc2a5002a005c003803f004e02543f187bd00a2090c16281150776457c00f80e90dd21b8c5e291a2803f00fc00a8243003e008a028c0090486191c57393cd0045012e003803f002a477c16e94eb0012090c323802308123722003c009002e005415280070096002c01381ef06ae225c6b680fb1429012e00a8243058a045402583bb0aa20232025c0150486007c64d40078012005c00a824323be06fc002864715ce36d40038e30808300247128c9706f638aa016c0092709007e004925d0771005e00f82ef0012007c00a8017025a0eec0978127020a01f4031833d005a2c040d19414805b01f4096812f020a0cf40d28c9b01e2012a00fc3170012005c09783bb004e01ac00a8243054a02543f187bd0082043430f80c904b60184112802d02221a5c00f402d848604b41628a1720ea479c38085090c0a00b2020c017077601f40938015048604b460281fb058a481c0288333011a326c14680410c0a0292028c00903f601f47e0804d89ae404c70b4041a3be364c02f82fa802f0104177801680970024a9740418722005c00a82eb0486002c18340238012090c67a941903f20ca401185430d9a1fb417d8fd72649008e004802319e900b60048984804750640fc8329079e400200bc31700460f8401180f50776009c00b801504860a9416281250012544c04a87e30f7a09641128051071d008e0168023002e00541528009004e02543f187bd0776544c121915f0016084c2f1895b1802187c37681bf04b60894a43402d801200541218ba7054a009c02083450fc61ef4162811522be0eec00b91a3044a00b412d403d80120ee2016c0090c3e0ee2011c31700120eec0138017002a090c15280950fc61ef401180f504c2096430f8225007a0494016403d81da256c9318193042500b61dd82c5142e42ac019402380120a9401380950fc61ef41dd8017002a090c8af907f04261c4438580230c3e096c1128a1701da157a011c0090e22090c152895b142e0894af78258802f005c15e91e2802f0c5c00a8243002e04ac1c883bb04163c9a00bc317002a090c162829524ba03744bb8c9a802b002470b8069001209c4160901309ad00460208ebd11362b146158600801b04245ae81af20dd00260088009001a0004045400d8022090c0048023002a04dc14c803d21d2381c967802d0096003410a82db05e2416c00b8ea480970044004809d002a32e4122806c801b009c1da8009002a0a640ab80110486071c0f4933d0096003486c81af23be01744f783e3012d00b6008800900464ae45458031005a080c10a8065004d00f6004814a8023008c04e8009007a003c04080f500d20bd417082f305d2009c0268001002a01541b3801101e50156011809d001200f4007808101ea01a417a82e105e60ba4013804d002a000497d813b1ffa1e3c7eb801b0406)) (q (ReplayFast.packedGroup 5 0x80400681eb05a6001c00080090086027c05480771e760202004c005000e000c000800d18920024014811100ba308c06c81e680130b940da965b0751001600280070002003c09b4005800e000400680e1000a0024021809f015209ec4644005807606f439f836d000a01ca004c385040200046248007001a3cec02a8cb10011001e03a800d0002000c003807f0029001e0008003001a015a001c00d0006002c04f810b000e02bc042400f813e0162003c003008e002c085803f0676001c100800f0022027c000804b219e308c4bc8fab00a90046008800b0216000c01f80010026000c00680f90262042c01440138402003c0df808304ce308c164954f0141004600580690005002e00180f9001a004c03a80f50002042c08781310056009c0448a99012a010401e80330fce0d4c31486d30f0606ac8618b208007000c0008385026d000e085801b026205ec0018001001a002c04581370d463cec03181eb00722db402a90cf1f56237404d80708017009c03a809d15320104549898106a5000e00680250216080400088ad001a02440df810b011604dc032807b00d6029c4648177298a1a8c842873d143201b2000c003001e003419f8013043a000402f8375057a00440f5812d220a24f4030800b21663492008c0030002003c09d800d043a0dd402f80270af20a9404a802d0fc61f943de886b005e03d401a8037039a180c0298059003e0c7443a81570fda1cbcada85f2801b0034018801d00220bc4085807d0172013c055815e80230034018801d002202c41c28023003200041ec807901310046006800f002e00c40248047009604c4087817b001a000400e802701720d8402690b5008a0b5ca86808f0fce1f84847884310e64ee40084045808a00cc2148ee6809b009c00e856b167203ac1b187e70fc2210c4398010802f0034018801d00020d9c011803d001e36dc00b4049826e00c618b800d012602b407c80ad00a2003434980f5054a012401380950fc61ef401b82250b2a016c08c80e7040200c402680350af2196405180670c6a053c0ab406785ce5354076405b8b2a163c349822d0e0a0b2cb024051815a03d41528049001a009c04a87e30f7a00dc1128201000201bc0928067010e016c8f380510a45019e07a8027012a1f8c3de803500ce548a056c00d005f035400083cc801b00bc0064069809200ac351401b8406006c0344085810a01a2055c243040604d202bc24300ad02260448068807300e403440a7828601a2052c24302b5028e1218d308013002413240a1959a047204ec11d016a01a204dc3c700d102661ac8068812f090c1d9409199320472047c009016d) (q (ReplayFast.packedGroup 2 0x1c004800523be1cf4010808320b6038483d8137012e0232002c00d000a000c0058009000a001c100800d00020a6487e80290222017461180d900a900260038003000200340f58009004a477c39e80210106416c79d80e1014a1c341008055032e0232004c00d000a000c004800b85e20bbc16d8b948013) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33478 : (runProg 6 (evenMask 217) (s33478,get4 s33478 0) p33478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h42 h76 h82 h84 h86 h88 h94 h104 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33478 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1048 u22 22),Z5112,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2125,(R Z6444 u118 118),Z2125,Z2125⟩,⟨(R u49 Z2920 49),(R (R Z7252 u82 82) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3866,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1350,(R (R Z5263 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2319,Z6735,Z2319,Z2319⟩,⟨Z3087,(R (R (R Z7473 u40 40) u85 85) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4239 u20 20) u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5576,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2479 u40 40),(R (R Z6905 u70 70) u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3249 127),(R Z7685 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4704,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1847,Z5812,Z1847,Z1847⟩,⟨(R Z2669 u20 20),Z7097,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3455,(R (R (R Z7830 u40 40) u104 104) u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1228 88),Z5164,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u42 Z2146 42),(R Z6552 u108 108),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2966,(R (R Z7278 u82 82) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R Z273 u22 22),Z3939,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1392,(R (R Z5281 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2351,(R (R (R Z6786 u40 40) u85 85) u104 104),Z2351,Z2351⟩,⟨(R Z3120 u108 108),Z7596,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4390,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5670,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),(R Z6981 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),(R (R Z7751 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4771 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1896,(R Z6030 u70 70),Z1896,Z1896⟩,⟨(R Z2698 u84 84),(R Z7135 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1287,(R (R Z5223 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2191,(R (R (R Z6635 u40 40) u104 104) u108 108),Z2191,Z2191⟩,⟨Z3006,Z7337,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4121 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1436 76),(R (R Z5307 u20 20) u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u42 Z2367 42),Z6839,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3162 127),(R Z7632 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4522,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1763 u106 106),Z5743,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2546 49),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3298 127),(R Z7774 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4828,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1930,(R (R Z6142 u40 40) u104 104),Z1930,Z1930⟩,⟨(R Z2777 u22 22),(R Z7164 u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1314 u30 30),(R (R Z5243 u20 20) u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2247,(R Z6668 u118 118),Z2247,Z2247⟩,⟨(R u127 Z3049 127),Z7396,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4198 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5542,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2398,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2398,Z2398⟩,⟨Z3209,(R Z7665 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z689,Z4612,Z689,Z689⟩,⟨Z1814,Z5778,Z1814,Z1814⟩,⟨(R u49 Z2609 49),(R Z7041 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3357,(R (R Z7802 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z935,(R (R Z5061 u20 20) u84 84),Z935,Z935⟩,⟨Z1977,(R Z6212 u82 82),Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3663,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1154 u24 24),Z5143,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),(R (R Z6468 u40 40) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2932 49),(R Z7256 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3875,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1364,(R (R Z5267 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2329,Z6747,Z2329,Z2329⟩,⟨Z3094,(R (R Z7571 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4243 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5581,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2504 u104 104),(R (R Z6916 u70 70) u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3253 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4716,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5816,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2673 u20 20),(R Z7102 u108 108),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3464,(R Z7834 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1241,Z5183,Z1241,Z1241⟩,⟨(R u42 Z2150 42),(R (R Z6575 u40 40) u104 104),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u42 Z2977 42),(R (R Z7286 u82 82) u108 108),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z3982 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1398,(R (R Z5287 u20 20) u84 84),Z1398,Z1398⟩,⟨(R u42 Z2355 42),Z6809,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3124,Z7604,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z602 76),Z4418,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5712,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2532 113),(R Z6995 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),Z7755,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4775 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1905,(R (R (R Z6074 u40 40) u70 70) u104 104),Z1905,Z1905⟩,⟨(R u49 Z2705 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3525⟩⟩,⟨⟨⟨Z88,Z3765,Z88,Z88⟩,⟨Z1292,(R (R Z5227 u20 20) u84 84),Z1292,Z1292⟩,⟨Z2212,(R (R Z6640 u40 40) u104 104),Z2212,Z2212⟩,⟨(R Z3015 u106 106),(R Z7357 u108 108),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z364,Z4146,Z364,Z364⟩,⟨Z1464,(R (R Z5311 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2377,Z6844,Z2377,Z2377⟩,⟨(R u127 Z3166 127),Z7646,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4550,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1787,Z5751,Z1787,Z1787⟩,⟨(R u49 Z2550 49),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3317,(R (R (R Z7780 u40 40) u104 104) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4859,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1934,(R Z6152 u108 108),Z1934,Z1934⟩,⟨(R u63 Z2808 63),Z7171,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3582⟩⟩,⟨⟨⟨Z139,Z3827,Z139,Z139⟩,⟨(R u94 Z1320 94),(R (R Z5247 u20 20) u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u42 Z2254 42),(R Z6688 u108 108),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3057 127),(R Z7424 u85 85),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4209 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5551,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6873,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3216 94),(R (R Z7669 u40 40) u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z696 u30 30),Z4630,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1820,Z5785,Z1820,Z1820⟩,⟨(R u113 Z2623 113),(R Z7047 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R Z7817 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5065 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2015,Z6256,Z2015,Z2015⟩,⟨Z2859,(R (R Z7225 u82 82) u118 118),Z2859,Z2859⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1174,Z5151,Z1174,Z1174⟩,⟨(R u42 Z2138 42),Z6492,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u113 Z2947 113),(R Z7264 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3880,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1371,(R (R Z5272 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2342,(R Z6755 u82 82),Z2342,Z2342⟩,⟨Z3101,(R Z7576 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4251 u20 20) u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5604,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2514 49),(R (R (R Z6964 u40 40) u70 70) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4726,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5869,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2684,(R Z7113 u108 108),Z2684,Z2684⟩,⟨Z3489,Z7841,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1262,Z5192,Z1262,Z1262⟩,⟨(R u42 Z2154 42),(R (R Z6603 u40 40) u104 104),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u42 Z2981 42),(R Z7291 u82 82),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u79 Z328 79),Z4006,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1416 u20 20),(R (R Z5291 u20 20) u84 84),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u42 Z2359 42),(R Z6816 u118 118),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u63 Z3128 63),(R (R Z7614 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z612 76),Z4458,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1735,Z5716,Z1735,Z1735⟩,⟨(R u113 Z2537 113),(R Z7001 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),(R Z7760 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4781 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1912,(R (R Z6082 u70 70) u108 108),Z1912,Z1912⟩,⟨(R u113 Z2738 113),(R (R Z7155 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1302,(R (R Z5232 u20 20) u84 84),Z1302,Z1302⟩,⟨(R Z2236 u108 108),(R (R (R Z6645 u40 40) u104 104) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3019 63),(R Z7365 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4168,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1479 94),Z5477,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2384,Z6850,Z2384,Z2384⟩,⟨Z3185,Z7651,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z657 79),Z4584,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1797,Z5757,Z1797,Z1797⟩,⟨(R u113 Z2575 113),(R Z7026 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3321,Z7784,Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4867,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1944,(R Z6184 u82 82),Z1944,Z1944⟩,⟨(R u63 Z2824 63),(R (R Z7189 u82 82) u85 85),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3832,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u94 Z1327 94),(R (R Z5254 u20 20) u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2295,(R Z6718 u70 70),Z2295,Z2295⟩,⟨Z3068,(R (R (R Z7446 u40 40) u85 85) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4214 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5556,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6879 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),(R Z7673 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4646,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1827,Z5792,Z1827,Z1827⟩,⟨(R u113 Z2634 113),(R (R Z7051 u82 82) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3393,(R (R Z7822 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z5070 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2025 u104 104),(R (R (R Z6324 u40 40) u85 85) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7233 u82 82) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5156,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u42 Z2142 42),(R (R Z6542 u40 40) u104 104),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u113 Z2956 113),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3885,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1382,(R (R Z5276 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2347,(R Z6761 u82 82),Z2347,Z2347⟩,⟨Z3112,Z7591,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z550 79),Z4385,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5653,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2524 49),(R Z6976 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),Z7747,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4764,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1886,Z5992,Z1886,Z1886⟩,⟨Z2694,Z7131,Z2694,Z2694⟩,⟨Z3496,(R Z7847 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1282,(R (R Z5211 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u42 Z2158 42),(R (R Z6631 u40 40) u104 104),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z2992,Z7322,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z340 79),Z4030,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1426 76),(R (R Z5302 u20 20) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2363,(R (R Z6822 u40 40) u104 104),Z2363,Z2363⟩,⟨(R u127 Z3151 127),Z7622,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4482,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1759 u106 106),Z5723,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2542 49),(R Z7010 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3294 127),Z7765,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4816,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1922,Z6120,Z1922,Z1922⟩,⟨Z2764,Z7159,Z2764,Z2764⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1309 u30 30),(R (R Z5236 u20 20) u84 84),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2241,(R (R Z6650 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u63 Z3031 63),(R (R Z7380 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4178,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1527 94),Z5532,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2394,(R (R Z6863 u40 40) u104 104),Z2394,Z2394⟩,⟨(R Z3200 u30 30),Z7659,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z669,Z4602,Z669,Z669⟩,⟨Z1808,Z5762,Z1808,Z1808⟩,⟨(R u49 Z2596 49),(R Z7033 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3328,(R (R (R Z7798 u40 40) u104 104) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z888 u20 20),Z4900,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z6205 u40 40) u82 82) u104 104),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2840 127),(R (R Z7201 u82 82) u85 85),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3595⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3859,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1341,(R (R Z5258 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2304,(R (R Z6726 u70 70) u108 108),Z2304,Z2304⟩,⟨Z3080,(R (R (R (R Z7469 u40 40) u85 85) u104 104) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z476,(R (R Z4230 u20 20) u84 84),Z476,Z476⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5563,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R Z2475 u40 40),(R Z6891 u70 70),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3241 63),(R (R Z7680 u108 108) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4688,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1834,Z5805,Z1834,Z1834⟩,⟨Z2647,(R Z7069 u85 85),Z2647,Z2647⟩,⟨Z3399,(R (R (R Z7826 u40 40) u104 104) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z1037,Z5105,Z1037,Z1037⟩,⟨Z2083,(R (R Z6423 u40 40) u104 104),Z2083,Z2083⟩,⟨(R u88 Z2903 88),(R Z7237 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1129,Z5114,Z1129,Z1129⟩,⟨Z2128,Z6448,Z2128,Z2128⟩,⟨(R u49 Z2921 49),(R Z7253 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z194,Z3868,Z194,Z194⟩,⟨Z1351,(R (R Z5264 u20 20) u84 84),Z1351,Z1351⟩,⟨Z2326,Z6738,Z2326,Z2326⟩,⟨Z3091,(R (R Z7482 u85 85) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4240 u20 20) u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5577,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6907 u70 70) u82 82),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3250 127),Z7686,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4706,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1848,Z5813,Z1848,Z1848⟩,⟨(R Z2670 u20 20),Z7098,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3456,(R (R Z7831 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5167,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u42 Z2147 42),Z6558,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u42 Z2968 42),(R Z7282 u82 82),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z300,Z3943,Z300,Z300⟩,⟨Z1393,(R (R Z5282 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2352,(R (R Z6788 u85 85) u108 108),Z2352,Z2352⟩,⟨(R Z3121 u108 108),(R (R Z7598 u40 40) u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z593 76),Z4402,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5704,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2529 113),(R Z6992 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z7752 u40 40) u104 104) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4772 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1899,(R Z6052 u70 70),Z1899,Z1899⟩,⟨(R Z2699 u84 84),Z7136,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1288,(R (R Z5224 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2197,(R (R (R Z6636 u40 40) u104 104) u108 108),Z2197,Z2197⟩,⟨(R Z3012 u106 106),(R Z7338 u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z349,(R (R Z4122 u20 20) u84 84),Z349,Z349⟩,⟨(R u76 Z1439 76),(R (R Z5308 u20 20) u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2368,(R (R Z6841 u40 40) u104 104),Z2368,Z2368⟩,⟨(R u127 Z3163 127),Z7643,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4534,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,Z5746,Z1765,Z1765⟩,⟨(R u49 Z2547 49),(R (R (R (R Z7017 u40 40) u70 70) u104 104) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3299 127),(R (R (R Z7777 u40 40) u104 104) u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4849,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1931,(R (R Z6143 u40 40) u104 104),Z1931,Z1931⟩,⟨(R Z2778 u22 22),(R (R Z7165 u108 108) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1315 94),(R (R Z5244 u20 20) u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2248,Z6672,Z2248,Z2248⟩,⟨(R u127 Z3050 127),(R Z7411 u85 85),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4199 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1533 94),Z5545,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2399 u106 106),(R (R Z6868 u40 40) u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u94 Z3210 94),Z7666,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z692 u30 30),Z4616,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1815,Z5779,Z1815,Z1815⟩,⟨(R u49 Z2610 49),(R Z7043 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,(R Z7806 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5062 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1999 u40 40),(R (R Z6216 u82 82) u108 108),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2850 127),(R (R Z7222 u82 82) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1161 88),Z5144,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2134 u106 106),(R Z6474 u108 108),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2940 113),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3876,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1366,(R (R Z5268 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2330,(R Z6751 u82 82),Z2330,Z2330⟩,⟨Z3096,(R Z7573 u108 108),Z3096,Z3096⟩⟩,⟨⟨Z512,(R (R Z4246 u20 20) u84 84),Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5583,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R (R Z6925 u40 40) u70 70) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3254 127),(R Z7736 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4718,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5856,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2678,Z7104,Z2678,Z2678⟩,⟨Z3465,(R (R Z7835 u108 108) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3730,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1254,Z5186,Z1254,Z1254⟩,⟨(R u42 Z2151 42),(R Z6584 u108 108),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2978,(R Z7287 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z309 15),Z3994,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1401,(R (R Z5288 u20 20) u84 84),Z1401,Z1401⟩,⟨Z2356,(R (R Z6811 u40 40) u104 104),Z2356,Z2356⟩,⟨(R u63 Z3125 63),(R (R Z7605 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z603 76),Z4420,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5713,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2533 113),(R Z6997 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),(R Z7757 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4776 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1906,(R (R (R Z6075 u40 40) u70 70) u104 104),Z1906,Z1906⟩,⟨(R u49 Z2706 49),(R (R Z7152 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1296,(R (R Z5229 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2214,(R (R Z6642 u40 40) u104 104),Z2214,Z2214⟩,⟨(R Z3016 u106 106),Z7359,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4154,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1465,(R (R Z5312 u20 20) u84 84),Z1465,Z1465⟩,⟨Z2378,(R Z6846 u118 118),Z2378,Z2378⟩,⟨Z3175,(R Z7647 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),Z4554,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,Z5753,Z1788,Z1788⟩,⟨(R u49 Z2551 49),(R (R (R Z7021 u40 40) u70 70) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3318,(R (R Z7781 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4862,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1941,Z6156,Z1941,Z1941⟩,⟨(R u63 Z2811 63),(R Z7172 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3585⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨(R u94 Z1321 94),(R (R Z5248 u20 20) u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u42 Z2256 42),Z6706,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u127 Z3061 127),(R (R (R Z7427 u40 40) u85 85) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4210 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1538 94),Z5553,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6875 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3219 94),(R (R Z7670 u40 40) u104 104),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z697 u30 30),Z4634,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1821,Z5786,Z1821,Z1821⟩,⟨(R u113 Z2624 113),(R (R Z7048 u82 82) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,(R (R (R Z7818 u40 40) u104 104) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z960,(R (R Z5067 u20 20) u84 84),Z960,Z960⟩,⟨Z2016,(R (R Z6266 u40 40) u104 104),Z2016,Z2016⟩,⟨Z2860,(R Z7228 u82 82),Z2860,Z2860⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1181 u85 85),Z5152,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u42 Z2139 42),Z6536,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u113 Z2952 113),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z249,Z3881,Z249,Z249⟩,⟨Z1375,(R (R Z5273 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2343,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2343,Z2343⟩,⟨Z3106,Z7577,Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4336,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1629 u30 30),Z5607,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2515 49),(R Z6972 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),Z7742,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4732,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z5870,Z1871,Z1871⟩,⟨Z2685,Z7115,Z2685,Z2685⟩,⟨Z3491,(R Z7842 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1265,(R (R Z5208 u20 20) u84 84),Z1265,Z1265⟩,⟨(R u42 Z2155 42),(R (R Z6604 u40 40) u104 104),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z2983,(R (R Z7292 u82 82) u118 118),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z331 79),Z4014,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z5299 u20 20) u84 84),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u42 Z2360 42),Z6817,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3136 63),(R (R Z7615 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4470,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1750,Z5720,Z1750,Z1750⟩,⟨(R u113 Z2538 113),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3291 127),(R (R Z7761 u108 108) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4782 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1918,(R (R Z6084 u70 70) u108 108),Z1918,Z1918⟩,⟨(R u113 Z2743 113),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1303,(R (R Z5233 u20 20) u84 84),Z1303,Z1303⟩,⟨(R Z2237 u108 108),(R (R (R Z6646 u40 40) u104 104) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z7377 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4170,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 Z1480 94),Z5511,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2388,(R Z6851 u108 108),Z2388,Z2388⟩,⟨Z3194,(R (R Z7653 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),Z4590,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1798,Z5758,Z1798,Z1798⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7028 u70 70) u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3324,(R Z7788 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z4868,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1955,(R Z6186 u82 82),Z1955,Z1955⟩,⟨(R u63 Z2826 63),(R (R Z7190 u82 82) u85 85),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3847,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1330,(R (R Z5255 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2300,(R Z6719 u70 70),Z2300,Z2300⟩,⟨Z3071,(R Z7452 u85 85),Z3071,Z3071⟩⟩,⟨⟨Z455,(R (R Z4216 u20 20) u84 84),Z455,Z455⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5558,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6882,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),(R Z7676 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4676,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1828,Z5794,Z1828,Z1828⟩,⟨(R u113 Z2635 113),(R Z7052 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3394,(R (R (R Z7823 u40 40) u104 104) u108 108),Z3394,Z3394⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5071 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2027 u104 104),Z6402,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7234 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5159,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u42 Z2143 42),(R (R Z6543 u40 40) u104 104),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u113 Z2958 113),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3886,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1388,(R (R Z5277 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2348,(R Z6763 u82 82),Z2348,Z2348⟩,⟨Z3115,(R Z7592 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z551 79),Z4386,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5659,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2525 113),(R (R Z6977 u70 70) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),(R (R Z7748 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4765,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1892,(R (R Z6002 u40 40) u104 104),Z1892,Z1892⟩,⟨(R Z2695 u84 84),(R Z7132 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3498,(R (R Z7848 u108 108) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1283,(R (R Z5212 u20 20) u84 84),Z1283,Z1283⟩,⟨(R u42 Z2159 42),(R (R Z6632 u40 40) u104 104),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2995,(R (R Z7325 u40 40) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z341 79),Z4034,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1427,(R (R Z5303 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2364,(R Z6824 u108 108),Z2364,Z2364⟩,⟨(R u127 Z3152 127),(R Z7624 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4502,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R Z1760 u106 106),Z5724,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2543 49),(R Z7012 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3295 127),(R Z7766 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4817,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1923,Z6124,Z1923,Z1923⟩,⟨Z2767,Z7160,Z2767,Z2767⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1310 u30 30),(R (R Z5237 u20 20) u84 84),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u42 Z2243 42),(R (R Z6651 u40 40) u104 104),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3036 63),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4186,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5533,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R Z2395 u106 106),(R (R (R Z6864 u40 40) u104 104) u108 108),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3201 u30 30),(R (R Z7660 u40 40) u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z671,Z4604,Z671,Z671⟩,⟨Z1810,Z5763,Z1810,Z1810⟩,⟨(R u49 Z2597 49),(R Z7035 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,(R (R Z7799 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z5058 u20 20) u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z6206 u40 40) u82 82) u104 104),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2841 127),(R Z7215 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3596⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3860,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1343,(R (R Z5259 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2316,(R Z6727 u70 70),Z2316,Z2316⟩,⟨Z3081,(R (R (R Z7470 u40 40) u85 85) u104 104),Z3081,Z3081⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4232 u20 20) u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u94 Z1549 94),Z5572,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R Z2476 u40 40),(R (R (R Z6894 u40 40) u70 70) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3242 63),(R Z7681 u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4692,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1838,Z5807,Z1838,Z1838⟩,⟨Z2652,(R (R (R Z7075 u40 40) u85 85) u104 104),Z2652,Z2652⟩,⟨Z3418,(R (R Z7827 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨Z1038,Z5107,Z1038,Z1038⟩,⟨(R u42 Z2084 42),(R (R Z6424 u40 40) u104 104),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7248 u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1142,Z5117,Z1142,Z1142⟩,⟨(R Z2130 u106 106),Z6458,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2926 49),(R Z7254 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3873,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1356,(R (R Z5265 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2327,(R (R Z6741 u40 40) u104 104),Z2327,Z2327⟩,⟨Z3092,(R Z7485 u85 85),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4241 u20 20) u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5578,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3251 127),(R Z7687 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4710,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1854,Z5814,Z1854,Z1854⟩,⟨(R Z2671 u20 20),(R (R Z7100 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3458,(R (R (R Z7832 u40 40) u104 104) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1235,Z5168,Z1235,Z1235⟩,⟨(R u42 Z2148 42),(R Z6564 u118 118),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u42 Z2971 42),(R (R Z7283 u82 82) u108 108),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u15 Z302 15),Z3963,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1394,(R (R Z5283 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u42 Z2353 42),Z6806,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R Z3122 u108 108),(R Z7600 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u76 Z594 76),Z4408,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5708,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6993 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R (R Z7753 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4773 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1900,(R Z6062 u70 70),Z1900,Z1900⟩,⟨Z2700,(R (R Z7138 u40 40) u104 104),Z2700,Z2700⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1290,(R (R Z5225 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2198,(R (R Z6638 u40 40) u104 104),Z2198,Z2198⟩,⟨Z3013,Z7342,Z3013,Z3013⟩⟩,⟨⟨Z353,(R (R Z4123 u20 20) u84 84),Z353,Z353⟩,⟨(R Z1442 u84 84),(R (R Z5309 u20 20) u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2372,Z6842,Z2372,Z2372⟩,⟨(R u127 Z3164 127),Z7644,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4538,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1770,Z5747,Z1770,Z1770⟩,⟨(R u49 Z2548 49),(R (R (R Z7018 u40 40) u70 70) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3300 127),(R (R Z7778 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z811,Z4850,Z811,Z811⟩,⟨Z1932,(R (R Z6144 u40 40) u104 104),Z1932,Z1932⟩,⟨(R Z2779 u22 22),(R Z7166 u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1317,(R (R Z5245 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2250,(R Z6678 u108 108),Z2250,Z2250⟩,⟨(R u127 Z3051 127),(R (R (R Z7416 u40 40) u85 85) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4202 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5547,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R Z2400 u106 106),(R Z6869 u108 108),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u94 Z3213 94),(R (R Z7667 u40 40) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z694 u30 30),Z4618,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1817,Z5781,Z1817,Z1817⟩,⟨(R u113 Z2621 113),(R Z7044 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,(R Z7811 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z939 u20 20),(R (R Z5063 u20 20) u84 84),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2001 u40 40),(R Z6222 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2852 127),(R Z7223 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3668,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1162 88),Z5148,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,Z6482,Z2135,Z2135⟩,⟨(R u113 Z2943 113),(R (R Z7260 u82 82) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,(R (R Z5269 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2338,(R Z6752 u82 82),Z2338,Z2338⟩,⟨Z3097,Z7574,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4249 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1606,Z5585,Z1606,Z1606⟩,⟨(R u49 Z2509 49),(R Z6959 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R Z7739 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4720,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1868 u108 108),Z5859,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2679,(R Z7105 u118 118),Z2679,Z2679⟩,⟨Z3467,(R Z7836 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨Z1259,Z5188,Z1259,Z1259⟩,⟨(R u42 Z2152 42),Z6600,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u42 Z2979 42),(R Z7289 u82 82),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u15 Z317 15),Z3998,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1407,(R (R Z5289 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2357,(R Z6813 u108 108),Z2357,Z2357⟩,⟨(R u63 Z3126 63),(R (R Z7612 u40 40) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z605 76),Z4436,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1712,Z5714,Z1712,Z1712⟩,⟨(R u113 Z2534 113),(R (R Z6999 u70 70) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),Z7758,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4778 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1907,(R (R (R Z6076 u40 40) u70 70) u104 104),Z1907,Z1907⟩,⟨(R u49 Z2707 49),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1297,(R (R Z5230 u20 20) u84 84),Z1297,Z1297⟩,⟨Z2229,(R (R Z6643 u40 40) u104 104),Z2229,Z2229⟩,⟨(R Z3017 u106 106),Z7361,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4156,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1470 u30 30),Z5427,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2382,Z6847,Z2382,Z2382⟩,⟨Z3177,Z7649,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),Z4576,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1789,Z5755,Z1789,Z1789⟩,⟨(R u113 Z2569 113),(R (R Z7022 u70 70) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3319,(R Z7782 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4863,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1942,(R Z6164 u118 118),Z1942,Z1942⟩,⟨(R u63 Z2814 63),(R Z7175 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3586⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3830,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1324,(R (R Z5249 u20 20) u84 84),Z1324,Z1324⟩,⟨Z2259,(R Z6713 u70 70),Z2259,Z2259⟩,⟨(R u127 Z3062 127),(R (R Z7429 u85 85) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4211 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1539 94),Z5554,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6876 u108 108) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3222 94),(R (R (R Z7671 u40 40) u104 104) u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u94 Z703 94),Z4636,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1822,Z5788,Z1822,Z1822⟩,⟨(R u113 Z2632 113),(R Z7049 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,(R (R Z7819 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z961,(R (R Z5068 u20 20) u84 84),Z961,Z961⟩,⟨Z2022,Z6292,Z2022,Z2022⟩,⟨Z2870,(R (R (R Z7231 u40 40) u82 82) u104 104),Z2870,Z2870⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5153,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u42 Z2140 42),Z6540,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u113 Z2953 113),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z258,Z3882,Z258,Z258⟩,⟨Z1376,(R (R Z5274 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2344,(R (R Z6759 u82 82) u108 108),Z2344,Z2344⟩,⟨Z3108,Z7588,Z3108,Z3108⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4356,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5615,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2518 49),(R Z6974 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),Z7744,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4751 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1873,Z5871,Z1873,Z1873⟩,⟨Z2687,Z7117,Z2687,Z2687⟩,⟨Z3493,(R Z7845 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1273,(R (R Z5209 u20 20) u84 84),Z1273,Z1273⟩,⟨(R u42 Z2156 42),Z6608,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u42 Z2984 42),(R (R Z7302 u85 85) u108 108),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u79 Z334 79),Z4016,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R Z5300 u20 20) u84 84),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u42 Z2361 42),Z6819,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3137 63),(R (R (R Z7616 u40 40) u104 104) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4478,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1751,Z5721,Z1751,Z1751⟩,⟨(R u113 Z2540 113),(R (R Z7007 u70 70) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),(R Z7762 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4783 u20 20) u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1919,(R Z6100 u70 70),Z1919,Z1919⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z7157 u40 40) u104 104),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3795,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1304,(R (R Z5234 u20 20) u84 84),Z1304,Z1304⟩,⟨(R Z2238 u108 108),(R (R (R Z6647 u40 40) u104 104) u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3025 63),(R (R (R Z7378 u40 40) u104 104) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4174,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 Z1483 94),Z5512,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2389,Z6855,Z2389,Z2389⟩,⟨Z3198,(R Z7655 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z659 79),Z4592,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1799,Z5759,Z1799,Z1799⟩,⟨Z2594,(R (R Z7030 u70 70) u108 108),Z2594,Z2594⟩,⟨Z3325,(R Z7790 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),Z4872,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6188 u82 82),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2834 127),(R (R Z7194 u82 82) u85 85),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3854,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u94 Z1333 94),(R (R Z5256 u20 20) u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2302,(R Z6721 u70 70),Z2302,Z2302⟩,⟨Z3074,(R (R (R Z7461 u40 40) u85 85) u104 104),Z3074,Z3074⟩⟩,⟨⟨Z459,(R (R Z4218 u20 20) u84 84),Z459,Z459⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5560,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6884 u70 70) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),Z7677,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z710,Z4680,Z710,Z710⟩,⟨Z1832,Z5803,Z1832,Z1832⟩,⟨(R u113 Z2636 113),Z7058,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,(R (R (R Z7824 u40 40) u104 104) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5072 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2028 u104 104),Z6404,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7235 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5160,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u42 Z2144 42),(R (R Z6544 u40 40) u104 104),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2961,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z3907 u20 20) u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1389,(R (R Z5279 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u42 Z2349 42),(R (R Z6772 u40 40) u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R Z3118 u108 108),Z7594,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4387,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5663,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6979 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,(R (R (R Z7749 u40 40) u104 104) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4769 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,(R (R Z6003 u40 40) u104 104),Z1893,Z1893⟩,⟨(R Z2696 u84 84),Z7133,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3500,(R Z7851 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1285,(R (R Z5218 u20 20) u84 84),Z1285,Z1285⟩,⟨(R u42 Z2161 42),(R (R (R Z6633 u40 40) u104 104) u108 108),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z3002,Z7333,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z343 79),Z4038,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1430 76),(R (R Z5304 u20 20) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u42 Z2365 42),Z6826,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3153 127),(R Z7626 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,Z4518,Z618,Z618⟩,⟨Z1761,Z5739,Z1761,Z1761⟩,⟨(R u49 Z2544 49),(R (R Z7014 u70 70) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3296 127),Z7767,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4820,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1924,Z6132,Z1924,Z1924⟩,⟨(R Z2775 u22 22),Z7162,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1311 u30 30),(R (R Z5238 u20 20) u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u42 Z2244 42),(R (R Z6652 u40 40) u104 104),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u63 Z3037 63),(R (R Z7382 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4194 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1529 94),Z5538,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2396 u106 106),(R (R Z6865 u40 40) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R Z3202 u30 30),(R Z7662 u108 108),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z676,Z4608,Z676,Z676⟩,⟨Z1812,Z5766,Z1812,Z1812⟩,⟨(R u49 Z2598 49),(R (R Z7036 u70 70) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,(R (R Z7800 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z917,(R (R Z5059 u20 20) u84 84),Z917,Z917⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R (R Z6207 u40 40) u82 82) u104 104),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u127 Z2846 127),(R Z7217 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3861,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1344,(R (R Z5260 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2317,(R (R Z6729 u70 70) u118 118),Z2317,Z2317⟩,⟨Z3085,(R (R (R Z7471 u40 40) u85 85) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4234 u20 20) u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5573,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2477,(R (R Z6896 u70 70) u108 108),Z2477,Z2477⟩,⟨(R u63 Z3247 63),Z7682,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4696,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1840 u40 40),Z5810,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2658,(R Z7081 u85 85),Z2658,Z2658⟩,⟨Z3451,(R (R (R Z7828 u40 40) u104 104) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R Z1045 u22 22),Z5109,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2099,Z6428,Z2099,Z2099⟩,⟨Z2912,(R (R (R Z7250 u40 40) u82 82) u104 104),Z2912,Z2912⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1153 u24 24),Z5138,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),(R (R Z6467 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2927 49),(R (R Z7255 u82 82) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3874,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1361,(R (R Z5266 u20 20) u84 84),Z1361,Z1361⟩,⟨Z2328,Z6745,Z2328,Z2328⟩,⟨Z3093,Z7568,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4242 u20 20) u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5580,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2503 u108 108),(R (R Z6913 u70 70) u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3252 127),Z7733,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4712,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1860,Z5815,Z1860,Z1860⟩,⟨(R Z2672 u20 20),Z7101,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3460,(R Z7833 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1236,Z5179,Z1236,Z1236⟩,⟨(R u42 Z2149 42),Z6568,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z2972,(R (R Z7284 u82 82) u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u15 Z305 15),Z3978,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1395,(R (R Z5284 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u42 Z2354 42),Z6808,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R Z3123 u108 108),Z7602,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u76 Z599 76),Z4410,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5711,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),(R (R (R Z6994 u40 40) u70 70) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R Z7754 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z758,(R (R Z4774 u20 20) u84 84),Z758,Z758⟩,⟨Z1901,(R Z6064 u70 70),Z1901,Z1901⟩,⟨(R u49 Z2701 49),Z7144,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1291,(R (R Z5226 u20 20) u84 84),Z1291,Z1291⟩,⟨Z2210,(R (R Z6639 u40 40) u104 104),Z2210,Z2210⟩,⟨(R Z3014 u106 106),(R (R Z7355 u40 40) u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z354,Z4134,Z354,Z354⟩,⟨Z1447,(R (R Z5310 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2376,(R Z6843 u108 108),Z2376,Z2376⟩,⟨(R u127 Z3165 127),(R (R Z7645 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4542,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,Z5749,Z1786,Z1786⟩,⟨(R u49 Z2549 49),(R (R (R Z7019 u40 40) u70 70) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3316,(R (R Z7779 u40 40) u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4855,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1933,Z6148,Z1933,Z1933⟩,⟨Z2806,Z7169,Z2806,Z2806⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1318,(R (R Z5246 u20 20) u84 84),Z1318,Z1318⟩,⟨(R u42 Z2253 42),(R Z6686 u108 108),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u127 Z3056 127),(R Z7422 u85 85),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4206 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5550,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6871,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3215,(R (R (R Z7668 u40 40) u104 104) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R Z695 u30 30),Z4620,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1818,Z5784,Z1818,Z1818⟩,⟨(R u113 Z2622 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3373,(R Z7813 u118 118),Z3373,Z3373⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5064 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2002 u40 40),(R Z6232 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2855,(R Z7224 u82 82),Z2855,Z2855⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1165 88),Z5149,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u42 Z2137 42),Z6490,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u113 Z2946 113),(R Z7262 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3879,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1370,(R (R Z5271 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2339,(R Z6754 u82 82),Z2339,Z2339⟩,⟨Z3099,Z7575,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4250 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5598,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2510 49),(R Z6961 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),Z7740,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4722,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5865,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2681,(R (R Z7111 u40 40) u104 104),Z2681,Z2681⟩,⟨Z3488,Z7839,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1260,Z5189,Z1260,Z1260⟩,⟨(R u42 Z2153 42),(R (R Z6602 u40 40) u104 104),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z2980,(R (R Z7290 u82 82) u118 118),Z2980,Z2980⟩⟩,⟨⟨(R u15 Z320 15),Z4002,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5290 u20 20) u84 84),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2358,Z6815,Z2358,Z2358⟩,⟨(R u63 Z3127 63),(R (R (R Z7613 u40 40) u104 104) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z608 76),Z4446,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u42 Z1723 42),Z5715,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2536 113),(R Z7000 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),(R Z7759 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4780 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,(R Z6080 u70 70),Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R (R Z7154 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1298,(R (R Z5231 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2231,(R (R Z6644 u40 40) u104 104),Z2231,Z2231⟩,⟨Z3018,(R (R Z7363 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4158,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1471 u30 30),Z5467,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2383,(R (R Z6849 u40 40) u104 104),Z2383,Z2383⟩,⟨Z3182,(R Z7650 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z656 79),Z4578,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1796,Z5756,Z1796,Z1796⟩,⟨(R u113 Z2570 113),(R (R Z7025 u70 70) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,Z7783,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4866,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1943,Z6168,Z1943,Z1943⟩,⟨(R u63 Z2815 63),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3587⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3831,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u94 Z1326 94),(R (R Z5250 u20 20) u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2267 u12 12),(R (R Z6714 u70 70) u82 82),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3063 127),(R Z7433 u85 85),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4212 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5555,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6877 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3224 u118 118),(R (R Z7672 u40 40) u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z704,Z4638,Z704,Z704⟩,⟨Z1826,Z5790,Z1826,Z1826⟩,⟨(R u113 Z2633 113),(R Z7050 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3392,(R (R Z7820 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5069 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2024 u104 104),(R (R (R Z6322 u40 40) u85 85) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7232 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5155,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u42 Z2141 42),(R (R Z6541 u40 40) u104 104),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u113 Z2955 113),(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z262,Z3884,Z262,Z262⟩,⟨Z1381,(R (R Z5275 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2345,(R Z6760 u82 82),Z2345,Z2345⟩,⟨Z3110,(R (R Z7590 u40 40) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4378,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5649,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2521 49),(R (R (R Z6975 u40 40) u70 70) u104 104),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3260 127),(R Z7746 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4758,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,Z5872,Z1885,Z1885⟩,⟨Z2690,(R (R Z7130 u40 40) u104 104),Z2690,Z2690⟩,⟨Z3495,(R (R Z7846 u108 108) u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3749,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1280,(R (R Z5210 u20 20) u84 84),Z1280,Z1280⟩,⟨(R u42 Z2157 42),Z6616,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z2987,(R Z7306 u85 85),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z335 79),Z4018,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u76 Z1423 76),(R (R Z5301 u20 20) u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2362,Z6820,Z2362,Z2362⟩,⟨(R u63 Z3140 63),(R (R Z7617 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4480,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1754,Z5722,Z1754,Z1754⟩,⟨Z2541,(R (R (R Z7009 u40 40) u70 70) u104 104),Z2541,Z2541⟩,⟨(R u127 Z3293 127),(R Z7764 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4813,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1920,(R Z6104 u82 82),Z1920,Z1920⟩,⟨Z2755,(R Z7158 u108 108),Z2755,Z2755⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1308,(R (R Z5235 u20 20) u84 84),Z1308,Z1308⟩,⟨(R Z2240 u108 108),(R (R (R Z6648 u40 40) u104 104) u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3030 63),(R (R Z7379 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z406,Z4176,Z406,Z406⟩,⟨(R Z1499 u85 85),Z5523,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2390,(R (R Z6856 u40 40) u104 104),Z2390,Z2390⟩,⟨(R Z3199 u30 30),Z7657,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z660 79),Z4600,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1800,Z5760,Z1800,Z1800⟩,⟨(R u49 Z2595 49),(R (R Z7032 u70 70) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3326,Z7795,Z3326,Z3326⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z4873,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6194 u82 82),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2837 127),(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3594⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3858,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1338 u82 82),(R (R Z5257 u20 20) u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2303,(R (R (R Z6724 u40 40) u70 70) u104 104),Z2303,Z2303⟩,⟨Z3079,(R (R (R Z7468 u40 40) u85 85) u104 104),Z3079,Z3079⟩⟩,⟨⟨Z465,(R (R Z4222 u20 20) u84 84),Z465,Z465⟩,⟨(R u94 Z1545 94),Z5561,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2454,(R Z6888 u70 70),Z2454,Z2454⟩,⟨(R u63 Z3238 63),(R Z7679 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4684,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1833,Z5804,Z1833,Z1833⟩,⟨Z2645,(R (R Z7061 u40 40) u104 104),Z2645,Z2645⟩,⟨Z3397,(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z969,Z5104,Z969,Z969⟩,⟨Z2029,Z6416,Z2029,Z2029⟩,⟨(R u88 Z2892 88),(R (R Z7236 u82 82) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5161,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u42 Z2145 42),Z6548,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2965,(R (R (R Z7277 u40 40) u82 82) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z272 u22 22),Z3931,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1390,(R (R Z5280 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2350,(R Z6783 u85 85),Z2350,Z2350⟩,⟨Z3119,(R Z7595 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z556 79),Z4388,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5667,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),(R (R Z6980 u70 70) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),(R (R Z7750 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4770 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1894,(R Z6012 u108 108),Z1894,Z1894⟩,⟨(R Z2697 u84 84),Z7134,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3505,(R Z7852 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1286,(R (R Z5222 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2189,(R (R (R Z6634 u40 40) u104 104) u108 108),Z2189,Z2189⟩,⟨Z3004,(R (R Z7336 u40 40) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z344 79),Z4046,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u76 Z1432 76),(R (R Z5305 u20 20) u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u42 Z2366 42),Z6828,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u127 Z3154 127),Z7631,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4520,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1762 u106 106),Z5741,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2545 49),(R Z7015 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3297 127),(R Z7768 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4825,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1929,Z6140,Z1929,Z1929⟩,⟨(R Z2776 u22 22),(R Z7163 u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1313 u30 30),(R (R Z5239 u20 20) u84 84),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u42 Z2245 42),(R Z6656 u108 108),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3045 127),(R Z7391 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4197 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1530 94),Z5539,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2397 u106 106),(R (R Z6866 u40 40) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3203 u30 30),Z7664,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z682,Z4610,Z682,Z682⟩,⟨Z1813,Z5774,Z1813,Z1813⟩,⟨(R u49 Z2608 49),(R (R Z7038 u82 82) u85 85),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3353,(R (R (R Z7801 u40 40) u104 104) u118 118),Z3353,Z3353⟩⟩,⟨⟨Z934,(R (R Z5060 u20 20) u84 84),Z934,Z934⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z6208 u40 40) u82 82) u104 104),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2847 127),(R Z7218 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3864,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1345,(R (R Z5262 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2318,(R Z6731 u82 82),Z2318,Z2318⟩,⟨Z3086,(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4238 u20 20) u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5574,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2478 u40 40),(R (R Z6904 u70 70) u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3248 127),Z7684,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4698,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1843 u40 40),Z5811,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2664,Z7095,Z2664,Z2664⟩,⟨Z3452,(R (R Z7829 u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R Z1046 u22 22),Z5111,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2109,(R Z6432 u108 108),Z2109,Z2109⟩,⟨(R u49 Z2914 49),(R Z7251 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33478 ok33478)
