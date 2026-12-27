import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s14273 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1004423675128807474) (lf 286725) (lf 286725)) (node (lf 134702591025301) (lf 891810587452407858) (lf 134702591025301) (lf 134702591025301)) (lf 62129454243881) (lf 10939072528)) (node (node (lf 1206973497100812292) (lf 8117233999950018412552) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 1548445) (lf 8121147447) (lf 136353133387896)) (node (node (lf 86322065875085) (lf 8707773004689676255240) (lf 86322065875085) (lf 86322065875085)) (lf 794703) (lf 2056415) (lf 1008923970718318616)) (node (node (lf 10994736874783047434250) (lf 6789203550022498926628) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 778331) (lf 3391797) (lf 122608163479612))) (node (node (node (lf 1597587) (lf 122609103093828) (lf 1597587) (lf 1597587)) (node (lf 1107986675685277862) (lf 1098979471933341752) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 15906726091) (lf 100066497314840)) (node (node (lf 3422724115) (lf 6272640657369000624136) (lf 3422724115) (lf 3422724115)) (lf 1630403) (lf 136905775554745) (lf 98959536357392)) (node (node (lf 1237135) (lf 765688907030675468) (lf 1237135) (lf 1237135)) (lf 16376365266) (lf 3162371) (lf 1116978477548830748)) (node (node (lf 1941645) (lf 891802890871013412) (lf 1941645) (lf 1941645)) (lf 942183) (lf 3342661) (lf 1004392886789505044))) (node (node (node (lf 1105927) (lf 122609103208522) (lf 1105927) (lf 1105927)) (node (lf 136351858475188) (lf 1044943972181000260) (lf 136351858475188) (lf 136351858475188)) (lf 7449927727) (lf 1116982328255512604)) (node (node (lf 3691192343) (lf 9002776794681489833992) (lf 3691192343) (lf 3691192343)) (lf 7047159879) (lf 16846315707) (lf 7516569616)) (node (node (lf 417827) (lf 9002749779680795328532) (lf 417827) (lf 417827)) (lf 66526426882073) (lf 3293461) (lf 136347495825454)) (node (node (lf 33538930286643) (lf 6936777503711955402790) (lf 33538930286643) (lf 33538930286643)) (lf 8929278100447367282850) (lf 3178861) (lf 1004406082002976804))) (node (node (node (lf 9195012228) (lf 6124949611188743929864) (lf 9195012228) (lf 9195012228)) (lf 1126003273486450842) (lf 16309182643) (lf 112162401181750)) (node (node (lf 3959660571) (lf 846751501300236296) (lf 3959660571) (lf 3959660571)) (lf 120410416455883) (lf 139104664527037) (lf 123152819290128)) (node (node (lf 126456052375714) (lf 1098959680724041748) (lf 126456052375714) (lf 126456052375714)) (lf 68725987057693) (lf 3309861) (lf 1117015866581385312)) (node (node (lf 33538661720085) (lf 1044926379995103270) (lf 33538661720085) (lf 33538661720085)) (lf 16443547813) (lf 3449251) (lf 122606687289382)))) (node (node (node (node (lf 1106053) (lf 1004411580903374904) (lf 1106053) (lf 1106053)) (node (lf 9002857884217955877012) (lf 1098976173398458418) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7584161833) (lf 102265520603152)) (node (node (lf 13758603405) (lf 6125057697579801018376) (lf 13758603405) (lf 13758603405)) (lf 516155) (lf 16712130803) (lf 1008923975214694486)) (node (node (lf 8117414157133615939732) (lf 8560280116893024223240) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 925793) (lf 8658067577) (lf 123152819290136)) (node (node (lf 1400997) (lf 9002812838871671652388) (lf 1400997) (lf 1400997)) (lf 1827031) (lf 3506487) (lf 846751503112175624))) (node (node (node (lf 2483101701) (lf 122610311200836) (lf 2483101701) (lf 2483101701)) (node (lf 1515577) (lf 9003056044246666379320) (lf 1515577) (lf 1515577)) (lf 1941613) (lf 117658683621400)) (node (node (lf 5570453523) (lf 747672309497905160) (lf 5570453523) (lf 5570453523)) (lf 1035945575865442498) (lf 1153058410315284712) (lf 85769423388688)) (node (node (lf 2214830097) (lf 846753700323491852) (lf 2214830097) (lf 2214830097)) (lf 1761367) (lf 3293443) (lf 123152819290152)) (node (node (lf 11142328850567594819598) (lf 8560181053094384680996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1925349) (lf 3342667) (lf 1004403881905946644))) (node (node (node (lf 13355786375) (lf 122609640079442) (lf 13355786375) (lf 13355786375)) (node (lf 33539064422427) (lf 127550328864836) (lf 33539064422427) (lf 33539064422427)) (lf 7584194665) (lf 119857706909736)) (node (node (lf 5838659591) (lf 7305712368694143107080) (lf 5838659591) (lf 5838659591)) (lf 860229) (lf 2072701) (lf 98963563118608)) (node (node (lf 1466531) (lf 801722102096216084) (lf 1466531) (lf 1466531)) (lf 8120901657) (lf 3490073) (lf 9150593965840568942644)) (node (node (lf 33538661834789) (lf 9002812839971183280166) (lf 33538661834789) (lf 33538661834789)) (lf 7047258149) (lf 3285391) (lf 1004418176631062564))) (node (node (node (lf 1138699) (lf 630578719186059272) (lf 1138699) (lf 1138699)) (lf 33539064504349) (lf 13724918087124272316468) (lf 100066497790006)) (node (node (lf 10537361547) (lf 8560136001704948105224) (lf 10537361547) (lf 10537361547)) (lf 130306960629963) (lf 9445872513899808129212) (lf 1135043453861691408)) (node (node (lf 22542605918217) (lf 6272640672762163413028) (lf 22542605918217) (lf 22542605918217)) (lf 121510733389981) (lf 3309867) (lf 9150566962934502342742)) (node (node (lf 93091568025198314593337364) (lf 9002857878166480322602) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7449927719) (lf 3416479) (lf 1004400584847409194)))) (node (node (node (node (lf 1138823) (lf 1004423675531460664) (lf 1138823) (lf 1138823)) (node (lf 93694038668630720082395158) (lf 8707908135768241799218) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15638249700) (lf 119857706909712)) (node (node (lf 5301739535) (lf 6936714436824497684488) (lf 5301739535) (lf 5301739535)) (lf 1548449) (lf 16577880279) (lf 119857707090010)) (node (node (lf 270359) (lf 9003074032256896827400) (lf 270359) (lf 270359)) (lf 1728595) (lf 8658034785) (lf 138546787516440)) (node (node (lf 11476967565) (lf 8560118002699601379364) (lf 11476967565) (lf 11476967565)) (lf 106390194929471084095537184) (lf 3440955) (lf 1004413776705437704))) (node (node (node (lf 2483200005) (lf 1004413780866187334) (lf 2483200005) (lf 2483200005)) (node (lf 66524279136281) (lf 1062952873400762428) (lf 66524279136281) (lf 66524279136281)) (lf 1639378441600868458) (lf 10939662360)) (node (node (lf 14161436819) (lf 8707610875103090622472) (lf 14161436819) (lf 14161436819)) (lf 8486466157489704943750) (lf 1153058410315186360) (lf 100059182333968)) (node (node (lf 6509830161) (lf 9002857861673805905932) (lf 6509830161) (lf 6509830161)) (lf 1108007568553951382) (lf 3244301) (lf 1008908577555300398)) (node (node (lf 63225878470707) (lf 8707908128071660404772) (lf 63225878470707) (lf 63225878470707)) (lf 1925351) (lf 3408225) (lf 1004413777510744084))) (node (node (node (lf 13355901063) (lf 122610311200856) (lf 13355901063) (lf 13355901063)) (node (lf 94905178124558541550665754) (lf 1062977062656868420) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7852679219) (lf 13691805742)) (node (node (lf 12282159239) (lf 9002812823478508863496) (lf 12282159239) (lf 12282159239)) (lf 7046995977) (lf 68727329366109) (lf 1116992771199516688)) (node (node (lf 10773348921001831055364) (lf 828743701202665492) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 121510733439179) (lf 3522845) (lf 1135007169977909302)) (node (node (lf 64324987412517) (lf 8560118003799113007142) (lf 64324987412517) (lf 64324987412517)) (lf 7852564549) (lf 3178869) (lf 801731999512805414))) (node (node (node (lf 5033517067) (lf 8559919828922833928200) (lf 5033517067) (lf 5033517067)) (lf 1548475) (lf 16712114419) (lf 1008908582051905594)) (node (node (lf 1286173) (lf 909801896486141960) (lf 1286173) (lf 1286173)) (lf 1062970472097464460) (lf 974959) (lf 7516520472)) (node (node (lf 57727112241161) (lf 747687702660694052) (lf 57727112241161) (lf 57727112241161)) (lf 15101304989) (lf 3440943) (lf 1008926170815397978)) (node (node (lf 103915996995749) (lf 9003056036550084984874) (lf 103915996995749) (lf 103915996995749)) (lf 15638257863) (lf 3408255) (lf 122606955724842)))) (node (node (node (node (lf 1204363) (lf 1004413780195098684) (lf 1204363) (lf 1204363)) (node (lf 101717107957927) (lf 9002857885863061717048) (lf 101717107957927) (lf 101717107957927)) (lf 7449976939) (lf 138549404860432)) (node (node (lf 1140957193) (lf 8117306057544056471560) (lf 1140957193) (lf 1140957193)) (lf 140750106329248) (lf 66528306077785) (lf 1135030262339436640)) (node (node (lf 1319067) (lf 6125057699778824273932) (lf 1319067) (lf 1319067)) (lf 16443482323) (lf 2105597) (lf 1008892084880785436)) (node (node (lf 1351821) (lf 846766895805202468) (lf 1351821) (lf 1351821)) (lf 1153045214564941984) (lf 3178821) (lf 1044957718224109576))) (node (node (node (lf 11074084997) (lf 1044957722384859206) (lf 11074084997) (lf 11074084997)) (node (lf 66524279021593) (lf 1098981670956761148) (lf 66524279021593) (lf 66524279021593)) (lf 1135037413930598604) (lf 112163273539612)) (node (node (lf 10182836931262867980292) (lf 6936741458422261956616) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4765294601) (lf 8255135803) (lf 136347495235600)) (node (node (lf 1335331) (lf 9003056020057410568204) (lf 1335331) (lf 1335331)) (lf 66526963769431) (lf 3440913) (lf 117655261069358)) (node (node (lf 8929043885775664726162) (lf 6789167522324991524902) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1925315) (lf 3162467) (lf 1099000914557960212))) (node (node (node (lf 1677860873) (lf 1062972122370768988) (lf 1677860873) (lf 1677860873)) (node (lf 138001260109979) (lf 9003074085033454960744) (lf 138001260109979) (lf 138001260109979)) (lf 16577880275) (lf 112162266964020)) (node (node (lf 48929945329673) (lf 828737104132898824) (lf 48929945329673) (lf 48929945329673)) (lf 7047159817) (lf 114852675792889672658288700) (lf 1008919572671741968)) (node (node (lf 1368103) (lf 846758099712180244) (lf 1368103) (lf 1368103)) (lf 1810525) (lf 3490079) (lf 981902380201885782)) (node (node (lf 64325524332597) (lf 8117414160427787976742) (lf 64325524332597) (lf 64325524332597)) (lf 16443580645) (lf 3342709) (lf 122606687125542))) (node (node (node (lf 11476885643) (lf 6567707497755597504520) (lf 11476885643) (lf 11476885643)) (lf 12685107357) (lf 16712114357) (lf 119860459233370)) (node (node (lf 51131384569877) (lf 1044909887320522760) (lf 51131384569877) (lf 51131384569877)) (lf 999912930287337614) (lf 2105583) (lf 119860458373144)) (node (node (lf 57728185999369) (lf 8707610890496253411364) (lf 57728185999369) (lf 57728185999369)) (lf 139103053652125) (lf 3162419) (lf 1135030259722092640)) (node (node (lf 134702322573461) (lf 9002839868166017318962) (lf 134702322573461) (lf 134702322573461)) (lf 16577781959) (lf 3539327) (lf 1004411580500721714))))) (node (node (node (node (node (lf 548869) (lf 1062972119552196658) (lf 548869) (lf 548869)) (node (lf 134702859460773) (lf 97862441009202) (lf 134702859460773) (lf 134702859460773)) (lf 66527500754985) (lf 10939121680)) (node (node (lf 1206980094170578948) (lf 8559955857719852957704) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 2072765) (lf 7986896951) (lf 136353133650040)) (node (node (lf 88521223348365) (lf 9002920909869565952008) (lf 88521223348365) (lf 88521223348365)) (lf 925775) (lf 2023663) (lf 1117010363385823256)) (node (node (lf 10994736881380117200906) (lf 6936777502612443775012) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 778327) (lf 3359031) (lf 1004384089891045384))) (node (node (node (lf 7158066364012550996100) (lf 122609640030276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1107986675685277846) (lf 8560181064089500958776) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 16040943819) (lf 107214597963800)) (node (node (lf 5570207763) (lf 6567788562548890320904) (lf 5570207763) (lf 5570207763)) (lf 1663171) (lf 136905775456441) (lf 13690404880)) (node (node (lf 1826959) (lf 765688908372852748) (lf 1826959) (lf 1826959)) (lf 14765670548) (lf 3187075) (lf 123151745138728)) (node (node (lf 15906349221) (lf 1044925280483311652) (lf 15906349221) (lf 15906349221)) (lf 942187) (lf 3162443) (lf 1004393986301149204))) (node (node (node (lf 2617319431) (lf 1004423676739420234) (lf 2617319431) (lf 2617319431)) (node (lf 1531963) (lf 1062958370958917700) (lf 1531963) (lf 1531963)) (lf 16040943823) (lf 100066497314856)) (node (node (lf 5838675991) (lf 6789203534629336137736) (lf 5838675991) (lf 5838675991)) (lf 5973270537) (lf 16846250171) (lf 136347495284752)) (node (node (lf 1351843) (lf 765693305077186580) (lf 1351843) (lf 1351843)) (lf 8120967257) (lf 3326229) (lf 138546787516462)) (node (node (lf 31339638579237) (lf 7453286337776762372134) (lf 31339638579237) (lf 31339638579237)) (lf 7315726437) (lf 3244397) (lf 122606552907812))) (node (node (node (lf 9195012228) (lf 6567671468958578475016) (lf 9195012228) (lf 9195012228)) (lf 1126003273486385306) (lf 2007157) (lf 112163273752630)) (node (node (lf 6107144219) (lf 7305757404690416893960) (lf 6107144219) (lf 6107144219)) (lf 8634058124478226456770) (lf 139104664395965) (lf 1117015860944044048)) (node (node (lf 126455045701766) (lf 8707754996888236507156) (lf 126455045701766) (lf 126455045701766)) (lf 15101305051) (lf 3326245) (lf 1135030265090900064)) (node (node (lf 64325524299813) (lf 8560280133385698639910) (lf 64325524299813) (lf 64325524299813)) (lf 1892455) (lf 3506553) (lf 1004423674323501094)))) (node (node (node (node (lf 1204357) (lf 1004413779926663224) (lf 1204357) (lf 1204357)) (node (lf 9002857885867424645268) (lf 8560181060790966075442) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8121032745) (lf 13691543568)) (node (node (lf 918820095354028164) (lf 6272631650169745866760) (lf 918820095354028164) (lf 918820095354028164)) (lf 516151) (lf 16712130791) (lf 1008923977362178134)) (node (node (lf 8117414157133615939724) (lf 9003001974662858768392) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 794641) (lf 8658067569) (lf 1117015860944044056)) (node (node (lf 1548459) (lf 6936804524210208047140) (lf 1548459) (lf 1548459)) (lf 1827023) (lf 3522871) (lf 74773166587912))) (node (node (node (lf 1409392645) (lf 127558314950724) (lf 1409392645) (lf 1409392645)) (node (lf 31339772813353) (lf 891816085010546748) (lf 31339772813353) (lf 31339772813353)) (lf 13429788193594314408036) (lf 117660831105048)) (node (node (lf 12013707411) (lf 747672310840082440) (lf 12013707411) (lf 12013707411)) (lf 963883583311200390) (lf 9445854497302812360888) (lf 1116978477548142608)) (node (node (lf 6509830173) (lf 846753701665669132) (lf 6509830173) (lf 6509830173)) (lf 48934106587207) (lf 3318163) (lf 1117015860944044072)) (node (node (lf 1466419) (lf 1044925280483475492) (lf 1466419) (lf 1466419)) (lf 1990885) (lf 3162451) (lf 1004406080929234964))) (node (node (node (lf 11208351879) (lf 1004423677276291154) (lf 11208351879) (lf 11208351879)) (node (lf 67624059232299) (lf 129749620555844) (lf 67624059232299) (lf 67624059232299)) (lf 13577380161132323242088) (lf 123156241842216)) (node (node (lf 5838921751) (lf 801715506368626696) (lf 5838921751) (lf 5838921751)) (lf 565257) (lf 68727732084845) (lf 1116991671687872528)) (node (node (lf 1351717) (lf 9002812830075578630164) (lf 1351717) (lf 1351717)) (lf 1794139) (lf 3375389) (lf 1116991671688364084)) (node (node (lf 33538661834773) (lf 6936804525309719674918) (lf 33538661834773) (lf 33538661834773)) (lf 7852630117) (lf 3408241) (lf 122606553071652))) (node (node (node (lf 1006739467) (lf 7453115184498247565320) (lf 1006739467) (lf 1006739467)) (lf 68723570860085) (lf 13724936101522781798452) (lf 1116992774085738550)) (node (node (lf 12550643867) (lf 8707709954294892953608) (lf 12550643867) (lf 12550643867)) (lf 121509793849485) (lf 9335178535360133824700) (lf 85769423388696)) (node (node (lf 57727112241189) (lf 6567788577942053109796) (lf 57727112241189) (lf 57727112241189)) (lf 139103053766813) (lf 3326251) (lf 9150593984532266614870)) (node (node (lf 101716973740197) (lf 1044928579018194986) (lf 101716973740197) (lf 101716973740197)) (lf 108203214782563847118569510) (lf 3539325) (lf 122606955561002)))) (node (node (node (node (lf 1204359) (lf 1099000916973879352) (lf 1204359) (lf 1204359)) (node (lf 93696104730989123407855654) (lf 846777889579302968) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 136355080093924) (lf 123156241842192)) (node (node (lf 3154239495) (lf 738665110243147784) (lf 3154239495) (lf 3154239495)) (lf 2105533) (lf 16577781975) (lf 123156241973344)) (node (node (lf 221207) (lf 6051198665889813790732) (lf 221207) (lf 221207)) (lf 12470512451469747699730) (lf 8657969249) (lf 1135043453861691416)) (node (node (lf 15906349227) (lf 8707691955289546227748) (lf 15906349227) (lf 15906349227)) (lf 140752589668572) (lf 3506491) (lf 74773166751752))) (node (node (node (lf 4630683653) (lf 1004418178912763974) (lf 4630683653) (lf 4630683653)) (node (lf 31339638497305) (lf 1098981670956597308) (lf 31339638497305) (lf 31339638497305)) (lf 1639378441399517284) (lf 136352529055768)) (node (node (lf 1220629) (lf 9002758780282980319240) (lf 1220629) (lf 1220629)) (lf 581701) (lf 1153058410180968632) (lf 13690535952)) (node (node (lf 1319069) (lf 1044912086343778316) (lf 1319069) (lf 1319069)) (lf 1108007568553853078) (lf 3293453) (lf 123158993305646)) (node (node (lf 92487031301390908245950482) (lf 9003056033251550101540) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1990887) (lf 3440993) (lf 1004418175557320724))) (node (node (node (lf 13356032135) (lf 127558314950744) (lf 13356032135) (lf 13356032135)) (node (lf 94905178124558541550600218) (lf 1099005860212703300) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7718199347) (lf 123156241842222)) (node (node (lf 14429642887) (lf 6936804508817045258248) (lf 14429642887) (lf 14429642887)) (lf 860249) (lf 68727329366077) (lf 1135007169977434128)) (node (node (lf 88255274414891845003001860) (lf 9002839851673342902292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 138003542139091) (lf 3359007) (lf 1116994970223247418)) (node (node (lf 64324987412501) (lf 8707691956389057855526) (lf 64324987412501) (lf 64324987412501)) (lf 7852564517) (lf 3228021) (lf 1004400584578973734))) (node (node (node (lf 11476770955) (lf 8707493781512778776584) (lf 11476770955) (lf 11476770955)) (lf 12685107357) (lf 139104933028069) (lf 102265521045562)) (node (node (lf 15944730714125) (lf 945830694041976840) (lf 15944730714125) (lf 15944730714125)) (lf 129757137707148) (lf 115457138689183988937637950) (lf 136347495235608)) (node (node (lf 31338833158153) (lf 747687704002871332) (lf 31338833158153) (lf 31338833158153)) (lf 139103322218653) (lf 3457327) (lf 9150593986731289870426)) (node (node (lf 103915996995733) (lf 6936804531906789441586) (lf 103915996995733) (lf 103915996995733)) (lf 15638257831) (lf 3441023) (lf 1099000916034355242)))) (node (node (node (node (lf 1335435) (lf 1004418178241675324) (lf 1335435) (lf 1335435)) (node (lf 135802102669491) (lf 891813885987291192) (lf 135802102669491) (lf 135802102669491)) (lf 7315742795) (lf 89620666875928)) (node (node (lf 2214731789) (lf 8560027915313891016712) (lf 2214731789) (lf 2214731789)) (lf 565315) (lf 66528306077753) (lf 136350381572208)) (node (node (lf 1319063) (lf 6789140486433576091660) (lf 1319063) (lf 1319063)) (lf 14832787605) (lf 17249018081) (lf 85769423536156)) (node (node (lf 1941669) (lf 8117414159328276348964) (lf 1941669) (lf 1941669)) (lf 140752589668512) (lf 3227973) (lf 1099000913752653832))) (node (node (node (lf 10000375941) (lf 1062972120894373958) (lf 10000375941) (lf 10000375941)) (node (lf 12416639157) (lf 8707908141265799938108) (lf 12416639157) (lf 12416639157)) (lf 7584211051) (lf 963859940924637212)) (node (node (lf 10537312403) (lf 765686708007419912) (lf 10537312403) (lf 10537312403)) (lf 729159) (lf 16980599019) (lf 138546786926608)) (node (node (lf 303139) (lf 6567779561946705330196) (lf 303139) (lf 303139)) (lf 53332287348761) (lf 3178773) (lf 1008926169741606958)) (node (node (lf 8929061900174174208146) (lf 6936741474914936373286) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1925283) (lf 3309923) (lf 1004393987374891044))) (node (node (node (lf 2751602697) (lf 1099008066416705644) (lf 2751602697) (lf 2751602697)) (lf 138001260044443) (lf 16577880243) (lf 981883685752750132)) (node (node (lf 84626873552489231146975240) (lf 8560117987306438590472) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12175256455500754599946) (lf 114852675792889672121417788) (lf 113257214492688)) (node (node (lf 30239724216359) (lf 9002857866071852417044) (lf 30239724216359) (lf 30239724216359)) (lf 68725987057755) (lf 3178789) (lf 1117010369023246422)) (node (node (lf 31339638464533) (lf 8560136018197622521894) (lf 31339638464533) (lf 31339638464533)) (lf 15638241445) (lf 3252619) (lf 1004411579695415334))) (node (node (node (lf 13624500363) (lf 6789068426640514777096) (lf 13624500363) (lf 13624500363)) (lf 16980091067) (lf 16980549813) (lf 123158993854560)) (node (node (lf 51131384569869) (lf 1062924286098440200) (lf 51131384569869) (lf 51131384569869)) (lf 1071978770998050958) (lf 2105567) (lf 123158993305624)) (node (node (lf 1400875) (lf 9002758795676143108132) (lf 1400875) (lf 1400875)) (lf 9298167940976811278492) (lf 3227955) (lf 9298276029010826690656)) (node (node (lf 103916265447589) (lf 846774591044419634) (lf 103916265447589) (lf 103916265447589)) (lf 16577781927) (lf 123156241842243) (lf 1004413779524010034))))) (node (node (node (node (node (lf 155659) (lf 1099000916571226162) (lf 155659) (lf 155659)) (node (lf 134702322458773) (lf 1044932977064706098) (lf 134702322458773) (lf 134702322458773)) (lf 8121098345) (lf 98966985670672)) (node (node (lf 10537246859) (lf 8707529810309797806088) (lf 10537246859) (lf 10537246859)) (lf 16980091037) (lf 7986798647) (lf 138552156905596)) (node (node (lf 103914386137229) (lf 1044909887320686600) (lf 103914386137229) (lf 103914386137229)) (lf 647185) (lf 2023647) (lf 1135024762163740696)) (node (node (lf 15772115115) (lf 801730898189238308) (lf 15772115115) (lf 15772115115)) (lf 1843423) (lf 3424567) (lf 1004393985495842824))) (node (node (node (lf 872488965) (lf 6376063044) (lf 872488965) (lf 872488965)) (node (lf 1107986675685179542) (lf 1044936275599753272) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16846250155) (lf 13691543576)) (node (node (lf 5570224147) (lf 6789149491433807593480) (lf 5570224147) (lf 5570224147)) (lf 1728707) (lf 136905641238713) (lf 123151744958480)) (node (node (lf 999887088542466190) (lf 8560054939110678544396) (lf 999887088542466190) (lf 999887088542466190)) (lf 16376283284) (lf 3252619) (lf 136353133035560)) (node (node (lf 1062952877562298508) (lf 1062939679261229092) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 106994141370981130044981282) (lf 3260747) (lf 1004396185324437524))) (node (node (node (lf 4764803079) (lf 1062972121162809418) (lf 4764803079) (lf 4764803079)) (node (lf 33539064487979) (lf 1044946171204288580) (lf 33539064487979) (lf 33539064487979)) (lf 16040911055) (lf 13691543592)) (node (node (lf 3691175955) (lf 6936777487219280986120) (lf 3691175955) (lf 3691175955)) (lf 7047012361) (lf 16846119099) (lf 138546786975760)) (node (node (lf 1368227) (lf 6789203541226405904404) (lf 1368227) (lf 1368227)) (lf 6510288921) (lf 3375385) (lf 1117004869854494772)) (node (node (lf 31339638579221) (lf 8560090982201348735014) (lf 31339638579221) (lf 31339638579221)) (lf 7852597349) (lf 3309933) (lf 1004411579561197604))) (node (node (node (lf 1122438) (lf 6789032397843495747592) (lf 1122438) (lf 1122438)) (lf 1126002723126591642) (lf 13724936103172250681444) (lf 1008906383028650038)) (node (node (lf 6107389979) (lf 846751502642413576) (lf 6107389979) (lf 6107389979)) (lf 8634058123378647646346) (lf 9445872513900345131228) (lf 136347495825424)) (node (node (lf 1035927981061849222) (lf 1062930883168370708) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14832853197) (lf 3162411) (lf 136353133035632)) (node (node (lf 64325524299797) (lf 8707908129171172032550) (lf 64325524299797) (lf 64325524299797)) (lf 7047274567) (lf 3187075) (lf 1062972118746890278)))) (node (node (node (node (lf 1335429) (lf 1004418177973239864) (lf 1335429) (lf 1335429)) (node (lf 1499191) (lf 1062947375842787378) (lf 1499191) (lf 1499191)) (lf 136355080093924) (lf 13691805712)) (node (node (lf 1140973575) (lf 6567779555349635563528) (lf 1140973575) (lf 1140973575)) (lf 516143) (lf 16712130775) (lf 117658683834454)) (node (node (lf 8117414155484147122316) (lf 8707908112678497615880) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 925713) (lf 8658067553) (lf 1135030259721961496)) (node (node (lf 1400973) (lf 828752495953510436) (lf 1400973) (lf 1400973)) (lf 1843297) (lf 3359035) (lf 122604673859592))) (node (node (node (lf 2483134469) (lf 129757338239044) (lf 2483134469) (lf 2483134469)) (node (lf 31339772715033) (lf 103359999148092) (lf 31339772715033) (lf 31339772715033)) (lf 13429788193594314408036) (lf 123156241842200)) (node (node (lf 14161191059) (lf 8117315064743311228936) (lf 14161191059) (lf 14161191059)) (lf 1035941177349128326) (lf 1153058410315284664) (lf 3087335440)) (node (node (lf 2214797329) (lf 8560136003903971360780) (lf 2214797329) (lf 2214797329)) (lf 1108007568553951430) (lf 3326211) (lf 1008906378532012078)) (node (node (lf 32439284441139) (lf 1098968476817227812) (lf 32439284441139) (lf 32439284441139)) (lf 1876163) (lf 3277139) (lf 122605479165972))) (node (node (node (lf 13355835527) (lf 1062972121699680338) (lf 13355835527) (lf 13355835527)) (node (lf 32439015923739) (lf 1044956066809086020) (lf 32439015923739) (lf 32439015923739)) (lf 1990771) (lf 10939662376)) (node (node (lf 12282159251) (lf 8560090965708674318344) (lf 12282159251) (lf 12282159251)) (lf 7047159877) (lf 68727732019261) (lf 1008906378532012048)) (node (node (lf 29139809902597) (lf 6936804515414115024916) (lf 29139809902597) (lf 29139809902597)) (lf 51133398278219) (lf 3391773) (lf 1008906379606097974)) (node (node (lf 64325524299827) (lf 828753595465138214) (lf 64325524299827) (lf 64325524299827)) (lf 7315693637) (lf 3441009) (lf 1062972118612672548))) (node (node (node (lf 2885787659) (lf 7748263089678137262088) (lf 2885787659) (lf 2885787659)) (lf 68723570860061) (lf 13724936103172250566708) (lf 1116999922186387510)) (node (node (lf 14698127515) (lf 9002857859474782650376) (lf 14698127515) (lf 14698127515)) (lf 120960038027404) (lf 9445872510601273245884) (lf 98959536488472)) (node (node (lf 31338833174537) (lf 6789149506826970382372) (lf 31338833174537) (lf 31338833174537)) (lf 15101305037) (lf 3359023) (lf 9298167937122211463254)) (node (node (lf 101716973740181) (lf 1062942977796112426) (lf 101716973740181) (lf 101716973740181)) (lf 16040927463) (lf 3359103) (lf 1004411579963850794)))) (node (node (node (node (lf 1335431) (lf 122608163520572) (lf 1335431) (lf 1335431)) (node (lf 93696104730989123407855638) (lf 846777890921480248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16644907238) (lf 10939662352)) (node (node (lf 13892706443) (lf 7305649318299359805448) (lf 13892706443) (lf 13892706443)) (lf 1515681) (lf 16577650871) (lf 1117015863829921888)) (node (node (lf 188431) (lf 6272559594774731063308) (lf 188431) (lf 188431)) (lf 12470512453668770955282) (lf 17249050873) (lf 85769423487004)) (node (node (lf 15906201741) (lf 9002839860469435924516) (lf 15906201741) (lf 15906201741)) (lf 123709958095008) (lf 3350935) (lf 122604674023432))) (node (node (node (lf 4630814725) (lf 122608834773062) (lf 4630814725) (lf 4630814725)) (node (lf 66524279119913) (lf 1044938474623008828) (lf 66524279119913) (lf 66524279119913)) (lf 1639378441600868452) (lf 89620666974236)) (node (node (lf 29139004497941) (lf 6567806576947399835656) (lf 29139004497941) (lf 29139004497941)) (lf 5973270597) (lf 8389615707) (lf 123151745089552)) (node (node (lf 15100813469) (lf 1062926485121695756) (lf 15100813469) (lf 15100813469)) (lf 9076798001593970114710) (lf 3326221) (lf 13691125806)) (node (node (lf 92487031319405306755432466) (lf 9003074047650059616292) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1892547) (lf 3490145) (lf 1004423673115541524))) (node (node (node (lf 1677795335) (lf 129757338239064) (lf 1677795335) (lf 1677795335)) (node (lf 103916399648923) (lf 1099008059235991620) (lf 103916399648923) (lf 103916399648923)) (lf 16443662547) (lf 10939662382)) (node (node (lf 14429905047) (lf 828737102790721544) (lf 14429905047) (lf 14429905047)) (lf 729097) (lf 68727329235005) (lf 123158993305616)) (node (node (lf 10773348927598900822020) (lf 846758098370002964) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 8191345281055680184474) (lf 3408159) (lf 1008919579919646798)) (node (node (lf 33538930286629) (lf 9002839861568947552294) (lf 33538930286629) (lf 33538930286629)) (lf 6778560549) (lf 3277173) (lf 1004403883113906214))) (node (node (node (lf 13624254603) (lf 9002641686692668473352) (lf 13624254603) (lf 13624254603)) (lf 16980091067) (lf 16980582645) (lf 113263389466702)) (node (node (lf 33537050976269) (lf 74772696825864) (lf 33537050976269) (lf 33537050976269)) (lf 5302214727) (lf 2105595) (lf 123151745138712)) (node (node (lf 57728185999397) (lf 8117315080136474017828) (lf 57728185999397) (lf 57728185999397)) (lf 16980353229) (lf 3506479) (lf 1135026961187209306)) (node (node (lf 134702859460787) (lf 828760192534904882) (lf 134702859460787) (lf 134702859460787)) (lf 16040911047) (lf 3473791) (lf 1004406082942500914)))) (node (node (node (node (lf 1597579) (lf 1004423675799896124) (lf 1597579) (lf 1597579)) (node (lf 101717107859607) (lf 101160975892536) (lf 101717107859607) (lf 101717107859607)) (lf 7315742763) (lf 10939072536)) (node (node (lf 10035172900632860393480) (lf 8707601867903835865096) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 614467) (lf 113643749955258445950812216) (lf 138549404860528)) (node (node (lf 1269911) (lf 6789149493632830849036) (lf 1269911) (lf 1269911)) (lf 16443400341) (lf 2105593) (lf 1008918477186793500)) (node (node (lf 1548429) (lf 8560136017098110894116) (lf 1548429) (lf 1548429)) (lf 876645) (lf 3260741) (lf 1004393985764278284))) (node (node (node (lf 11074117765) (lf 1099000917913403462) (lf 11074117765) (lf 11074117765)) (node (lf 16711622839) (lf 9003056046445689634876) (lf 16711622839) (lf 16711622839)) (lf 7584211047) (lf 1008895937198424092)) (node (node (lf 12147990677) (lf 8560054936911655288840) (lf 12147990677) (lf 12147990677)) (lf 860231) (lf 16980599003) (lf 13690585104)) (node (node (lf 319523) (lf 6789140490831622602772) (lf 319523) (lf 319523)) (lf 8120901719) (lf 3227925) (lf 1117015860944044078)) (node (node (lf 8929061901273685835922) (lf 8560054953404329705510) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1990851) (lf 3342691) (lf 1004396186398179364))) (node (node (node (lf 2751668233) (lf 5460866824533992112136) (lf 2751668233) (lf 2751668233)) (lf 846779546229620890) (lf 16846315731) (lf 1008905283517022260)) (node (node (lf 84628054252200188107210772) (lf 8707691939896383438856) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12175328513094792527882) (lf 139105067245757) (lf 117655261069328)) (node (node (lf 56628540137479) (lf 1044916484390289428) (lf 56628540137479) (lf 56628540137479)) (lf 53332555816989) (lf 3227941) (lf 1008926176989413466)) (node (node (lf 64325255864357) (lf 8707709970787567370278) (lf 64325255864357) (lf 64325255864357)) (lf 16443613413) (lf 3375481) (lf 1004413778718703654))) (node (node (node (lf 7453250302387237781643) (lf 6936642379230459625480) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1548469) (lf 9298276040563618513076) (lf 123158994116704)) (node (node (lf 85837127663781805736280084) (lf 1098953083654275080) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1071978770998018190) (lf 2056439) (lf 13691125784)) (node (node (lf 32438747488267) (lf 6936741473815424745508) (lf 32438747488267) (lf 32438747488267)) (lf 1826911) (lf 3309875) (lf 1135043453861691504)) (node (node (lf 101716973625493) (lf 846774592386596914) (lf 101716973625493) (lf 101716973625493)) (lf 15503777959) (lf 10938941456) (lf 1004418177570586674))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1004406083345154104) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9002857885867424759972) (lf 1062947375842623538) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 66528037642281) (lf 100066497314832)) (node (node (lf 112710479093899) (lf 9002677715489687502856) (lf 112710479093899) (lf 112710479093899)) (lf 16980091061) (lf 7986667575) (lf 981902377450422358)) (node (node (lf 121506572181645) (lf 1062924286098604040) (lf 121506572181645) (lf 121506572181645)) (lf 7583948817) (lf 1153058960071049438) (lf 1117012562409111576)) (node (node (lf 1053944578863022218) (lf 801730899531415588) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1827035) (lf 3473719) (lf 846751500964691976))) (node (node (node (lf 1409359877) (lf 14965997636) (lf 1409359877) (lf 1409359877)) (node (lf 1107986125593821334) (lf 1098979471933505592) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15772246187) (lf 13691805720)) (node (node (lf 5570256915) (lf 6936723444023752441864) (lf 5570256915) (lf 5570256915)) (lf 1459221259480481796) (lf 141303956185273) (lf 7516389392)) (node (node (lf 2214830105) (lf 8560090967907697573900) (lf 2214830105) (lf 2214830105)) (lf 16376365204) (lf 3285391) (lf 1008923970718318632)) (node (node (lf 11142328850567594852390) (lf 1098968476817063972) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1892581) (lf 3293515) (lf 1004400583371014164))) (node (node (node (lf 11208302727) (lf 1099000918181838922) (lf 11208302727) (lf 11208302727)) (node (lf 67624059232307) (lf 1062960569982206020) (lf 67624059232307) (lf 67624059232307)) (lf 131407344877774) (lf 117658683621416)) (node (node (lf 3691175943) (lf 801715505026449416) (lf 3691175943) (lf 3691175943)) (lf 729157) (lf 9298289549712696230074) (lf 1008905279020367888)) (node (node (lf 1400995) (lf 6936777493816350752788) (lf 1400995) (lf 1400995)) (lf 66526963769369) (lf 3424537) (lf 1008905280094470196)) (node (node (lf 64325255864371) (lf 8707664934791293583398) (lf 64325255864371) (lf 64325255864371)) (lf 7047258181) (lf 3342701) (lf 1004413778584485924))) (node (node (node (lf 1122436) (lf 6936606350433440595976) (lf 1122436) (lf 1122436)) (lf 1548349) (lf 13724936103172250681396) (lf 1008913531129298998)) (node (node (lf 10537361555) (lf 8117414143935113560072) (lf 10537361555) (lf 10537361555)) (lf 8634058124478159274122) (lf 9445872513900345131196) (lf 138546787516432)) (node (node (lf 31338833174565) (lf 1098959680724205588) (lf 31338833174565) (lf 31338833174565)) (lf 14832853149) (lf 3244331) (lf 1008919573745631310)) (node (node (lf 64324987297813) (lf 9003056034351061729318) (lf 64324987297813) (lf 64324987297813)) (lf 7047274535) (lf 3391869) (lf 1099000915765919782)))) (node (node (node (node (lf 1597573) (lf 122607895248952) (lf 1597573) (lf 1597573)) (node (lf 65424633258007) (lf 1098976173398622258) (lf 65424633258007) (lf 65424633258007)) (lf 136355080093924) (lf 117658683621392)) (node (node (lf 3154255887) (lf 6789140484234552836104) (lf 3154255887) (lf 3154255887)) (lf 1548473) (lf 16712130743) (lf 1117010368419266646)) (node (node (lf 8117414157133615890572) (lf 9003056017858387312648) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7584096273) (lf 8658034801) (lf 136347495825432)) (node (node (lf 1941675) (lf 828752497295687716) (lf 1941675) (lf 1941675)) (lf 6510321753) (lf 3391803) (lf 1004411577682149384))) (node (node (node (lf 4630618117) (lf 134155384815684) (lf 4630618117) (lf 4630618117)) (node (lf 66524279136297) (lf 1044938474622844988) (lf 66524279136297) (lf 66524279136297)) (lf 1639371844329750628) (lf 123158389325848)) (node (node (lf 12013756563) (lf 8560036922513145774088) (lf 12013756563) (lf 12013756563)) (lf 1035945575395639430) (lf 1121531563521933496) (lf 98959536488464)) (node (node (lf 6509830169) (lf 8707709956493916209164) (lf 6509830169) (lf 6509830169)) (lf 999917328870719638) (lf 3178765) (lf 100063074762798)) (node (node (lf 32439284424723) (lf 8560280132286187012132) (lf 32439284424723) (lf 32439284424723)) (lf 1876131) (lf 3318163) (lf 1004411578487455764))) (node (node (node (lf 11208417415) (lf 1099000918718709842) (lf 11208417415) (lf 11208417415)) (node (lf 67623924949035) (lf 1062970465587003460) (lf 67623924949035) (lf 67623924949035)) (lf 7852679251) (lf 136350381572136)) (node (node (lf 14429642899) (lf 8707664918298619166728) (lf 14429642899) (lf 14429642899)) (lf 5973254153) (lf 70926889558125) (lf 100063074762768)) (node (node (lf 55528894308389) (lf 828743699860488212) (lf 55528894308389) (lf 55528894308389)) (lf 50033349713947) (lf 3440925) (lf 1116992771199991862)) (node (node (lf 29140480991253) (lf 828753596807315494) (lf 29140480991253) (lf 29140480991253)) (lf 7315693605) (lf 3482023) (lf 1099000915631702052))) (node (node (node (lf 5033271307) (lf 8117197971152999383048) (lf 5033271307) (lf 5033271307)) (lf 68723570810909) (lf 139104933028083) (lf 112162669617210)) (node (node (lf 14698373275) (lf 891787497708224520) (lf 14698373275) (lf 14698373275)) (lf 129756131049612) (lf 1056879) (lf 13690535960)) (node (node (lf 57728185999399) (lf 6936723459416915230756) (lf 57728185999399) (lf 57728185999399)) (lf 16980386013) (lf 3408175) (lf 9298276023513268551766)) (node (node (lf 134702591025331) (lf 8707908131370195288106) (lf 134702591025331) (lf 134702591025331)) (lf 16577798375) (lf 3383707) (lf 1004413778987139114)))) (node (node (node (node (lf 1597575) (lf 1004411581171810364) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123407757334) (lf 8560136028093227171896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16644907236) (lf 136350381572112)) (node (node (lf 13892706439) (lf 738665111585325064) (lf 13892706439) (lf 13892706439)) (lf 2105529) (lf 2039929) (lf 1117015865977405536)) (node (node (lf 86441664369572614215221262) (lf 6567707499954620760076) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 8929206034056095482002) (lf 17249050849) (lf 1116978477548240924)) (node (node (lf 1548453) (lf 846766894463025188) (lf 1548453) (lf 1548453)) (lf 1153045214564941984) (lf 3547567) (lf 1004423672310235144))) (node (node (node (lf 10000343173) (lf 1004423676470984774) (lf 10000343173) (lf 10000343173)) (node (lf 66524279119897) (lf 1062952873400926268) (lf 66524279119897) (lf 66524279119897)) (lf 16980484301) (lf 819744752848519196)) (node (node (lf 10182836929063844724740) (lf 6789167505832317108232) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 7047012421) (lf 8389615675) (lf 7516520464)) (node (node (lf 1843361) (lf 1098955282677530636) (lf 1843361) (lf 1843361)) (lf 6510288983) (lf 3375377) (lf 1008923970718318638)) (node (node (lf 6863008549520194945170) (lf 6567806593440074252326) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1892515) (lf 3514795) (lf 1062972117538930708))) (node (node (node (lf 22541666230281) (lf 134155384815704) (lf 22541666230281) (lf 22541666230281)) (node (lf 138001260109995) (lf 1044943972181147718) (lf 138001260109995) (lf 138001260109995)) (lf 16443662515) (lf 819754099167117364)) (node (node (lf 963870385950048390) (lf 7305739390291907379208) (lf 963870385950048390) (lf 963870385950048390)) (lf 860169) (lf 68726792364093) (lf 13691125776)) (node (node (lf 1026919682161262724) (lf 7305757411287486660628) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 9224371956382669815962) (lf 3440927) (lf 113263388786766)) (node (node (lf 33538930286613) (lf 846767993974652966) (lf 33538930286613) (lf 33538930286613)) (lf 15906709733) (lf 3309941) (lf 1004406082137194534))) (node (node (node (lf 13624270987) (lf 6051198663690790535176) (lf 13624270987) (lf 13624270987)) (lf 12685107381) (lf 16712114405) (lf 117661435977814)) (node (node (lf 51129237020685) (lf 990866690986770440) (lf 51129237020685) (lf 51129237020685)) (lf 1071978770998051014) (lf 2105591) (lf 7516569624)) (node (node (lf 57727112224777) (lf 8560036937906308562980) (lf 57727112224777) (lf 57727112224777)) (lf 14832738461) (lf 3522863) (lf 1117015860944175200)) (node (node (lf 134702322573477) (lf 828760193877082162) (lf 134702322573477) (lf 134702322573477)) (lf 16040911015) (lf 3506559) (lf 122607492431922)))) (node (node (node (node (lf 1335443) (lf 122608834625604) (lf 1335443) (lf 1335443)) (node (lf 135802102669479) (lf 1044936275599589432) (lf 135802102669479) (lf 135802102669479)) (lf 7181262891) (lf 98966985670680)) (node (node (lf 1204243) (lf 9002749773083725561864) (lf 1204243) (lf 1204243)) (lf 680003) (lf 113643749955258445145505848) (lf 1135043453861691459)) (node (node (lf 1826971) (lf 6936723446222775697420) (lf 1826971) (lf 1826971)) (lf 16443482261) (lf 2105569) (lf 1008892085954936860)) (node (node (lf 1941693) (lf 9002857874867945439268) (lf 1941693) (lf 1941693)) (lf 942181) (lf 3293509) (lf 1004411577950584844))) (node (node (node (lf 11074183301) (lf 1004418179181199434) (lf 11074183301) (lf 11074183301)) (node (lf 16711622837) (lf 108857557303364) (lf 16711622837) (lf 16711622837)) (lf 7584210991) (lf 89620667564060)) (node (node (lf 810733704834072708) (lf 8707628889501600137224) (lf 810733704834072708) (lf 810733704834072708)) (lf 581641) (lf 16980598971) (lf 123151745138704)) (node (node (lf 352291) (lf 6936714443421567451156) (lf 352291) (lf 352291)) (lf 5973401625) (lf 3277077) (lf 1135030259721961518)) (node (node (lf 1482805) (lf 6789203551122010554406) (lf 1482805) (lf 1482805)) (lf 1990819) (lf 3539303) (lf 1004400584444756004))) (node (node (node (lf 9195012228) (lf 6051162634893771505672) (lf 9195012228) (lf 9195012228)) (lf 1126003273486450858) (lf 16846315699) (lf 98966986162228)) (node (node (lf 84628054252200188107210760) (lf 9002839845076273135624) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12175328519691862294538) (lf 141304224719037) (lf 119854284357648)) (node (node (lf 100066766635142) (lf 1062930883168206868) (lf 100066766635142) (lf 100066766635142)) (lf 68725718605853) (lf 3260709) (lf 123158993436768)) (node (node (lf 64325255864341) (lf 1062940778772856870) (lf 64325255864341) (lf 64325255864341)) (lf 15906676901) (lf 3424633) (lf 1004418176765280294))) (node (node (node (lf 1155085) (lf 666607516205088776) (lf 1155085) (lf 1155085)) (lf 12685058205) (lf 8121147479) (lf 13691805808)) (node (node (lf 85837127663781805736280076) (lf 891787498916200456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8781650092016033906830) (lf 2056431) (lf 136353133035544)) (node (node (lf 58827831894059) (lf 8560054952304818077732) (lf 58827831894059) (lf 58827831894059)) (lf 794719) (lf 3326259) (lf 122606552866852)) (node (node (lf 134702591025317) (lf 9002857882564526833714) (lf 134702591025317) (lf 134702591025317)) (lf 1908841) (lf 89620666875920) (lf 122607492595762))))))
set_option maxRecDepth 524288 in
private def p14273 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x94a20ac415074e105a06dc5530a8e036a26dc4b509b509e60448279152d1d860d687609337035419949298b1617b2473c48704291d2e00980be8e931d2406f45518aa203fa3a4c5470aa51d1627085688d9714d42d045f991ce27640b4899a86230c4419145f78d961d2c18787490e8a145e09b851f0bc904d628b8134807f00fc0ab45eb87b6104a275c0e104da17aa260c0ed0215039e07380bb021112ee29a85c681d3022421b810d152e042c27484eb01d212ec102818703490986260826108b7116c28345f588a20e922f9c4c304c517c609b83978a2e0e5a2f5c4b704a515462a885ea86e70fcc0b14135826a0dcc1cc42af87fa0aba2f7c135072917a61e78a7d14ee10ca2f2c36d07310e4e1b683928bb700e40ab45d5826a0e622abc5410aad16f61ed81568a5314a42ab4461822e16f2058c0b108c206ea08ac22f022915261a085488b9f009c54740678462019a2e1c3cb0b8516de1188a86872f0e141cb45af851a2a62153c29b054d165e0188928896704ec2594595806629e20c1c13f0305060609f8180842f0a2c10b41a9851a06a216ec29d05b9084e145821284230a2c10841a7851a069a0a9c13b02a5055609d8154836b05040da4313853e0c4a2c5c5970b1515de2cb8576822f16dc08b40078b2a001a2b1c5950ac514d62ca85348aff16542bf45298b5e14a2299c5af0a6515ce2e785728b1f17a42c745818bd216022dcc5ef0b7114b62f7852c8b1b17bc2c645c98b921752298c5db0a610e962f283a48a43179429045ab8bca16aa279c5f509e517b62fc84f28b7f17c427945bd8bee13ca2ddc5f309e516e62f684f287d716fc1f543a58b720e922acc5bd0749155e2dd83a4822f156408b45538aae045a296c553022d001e29680068a5314a400345218a42001a144c13b079629aa128c28904a1094e144825285b70a7416d42df853a0b7a18ac29f06290e461bf83908b3f107c2cf4a8988c22a2253fc2a314fd297e14d8a5e94fb0f3c5364a7b826a29ea3b0c28914f9055e0a1815685ff0e2c17f42e785460b9a171c2a305c507b60a481ec85f30e2c17c42f787160bda17ec38b05f905860a28160836f05240db41b9829206e218bc2a5062d057e0a2815e855f0a84157433587120cd2199c38906650cc61c48330837b05240de41bb829206ea0c3c147030d0ab615082ac85530a8415442ab85420aaa172c2a305c90cb61c4832c865f0e241974357870e0d5a1aac38706a90e561c2839487270e141c94399870a0e62158c2a1056108161f082048bc30e243b0410f8292043a2a3c5e10a8d15562aa8116954f0ecc23e45858bc21612552c5410bad220627085d690e30fec1f984aa8563014c1fe82b0872f0dbc1cb45518b2e1542437c4bf04bd177e2f085de90bb23a443880f5110503de07b886f01f203ec42e486f910203d443740f790fa219c07b88e69547011c01b805e8ad716542b54aa187f60fdc28341b3828206ca54fc41d027e29ba54ec51905312a6e0a283f302c12a6604781a8952f03ac0854a95827e01b40c14a8b805e0a9a2cfc13f00e2060a153c3cd054d148e1e6841d053604fc036802f0a4515062d7859e89c316bc2a043dd87ba138423e45438b2a150a263c3b10766131a0b2c3fd02c9179e28f81370531172e2f385e90b9508160a182051515159e0cc8566804b01b40124a73879629ca549c5790a752a46150838b07120ac21cdc51f0735129e25184a70a0d2a3e06c80b68af317942bc4a8d828607f4545c03f02ad0e6e1c28137073525c6545817302da25c2545c9cd02d226324d2c9a507a60f3c52a49a5934a0f2c4d34a8981620c5a10ac28b042915b62f7856c8a9b17a42a64a87868e019a08ac4810229058e0a2816282cb05140b24a8587b212942074a83897a0dac2744a81887e056c0d44a7f80ea0b922dac5b70b690456145815b087e06a408a821694fb12e4072825094f70e141b88396821f118405881b8821b043408c810e94df0e94537843294f3074c05080b889670f240a944af896613dc2574a7794c6157253ac1771301170e2688432804b009404c80808a4b166c22485250b8610ba539c4d3086529c61d28a6f8b8217942dc4a6d827600b40aa4a6b83c60552534c29b054d299e20e842e94cb166c531c5db0b851596269846a8a4f149c2ea846a8a47060c2b285230b320a9a530c49501aa088a0a8c02f027e0f540a84a5f87a200cc1534a5d814602e2494c3d303ce05523b0c49501aa0cc22f1c29f089e028c18a45838172157c29fc5c90a7d0c1e183842e8a93030c23f80df093e10d62a485b70bc5019e14580c10902085c24f85830bde1772032c06700120192218c38507350e7621a839d086113b620d843289d713ac27a84ec8b5b05240fc876085f70e2c17d45a38bca168a2d3c5e50ac915ee29385ac8acf065c494452b8a56169a068c57b0bb6159a067c0cf01a6008a066c0d1019a008a0b2c05302c907b60f680ab03711d86055845703711d6e08d811d02151bfe37f876106761d6a52dc2d3145d260609d81508383070452d8a5d133e070c4ff41c1930207640e081d5131129760e381dd1305296e52d898194ba07340f1898094bb26540e489f894b7262c4f981d114311d5618483030ea9244e52d8a5d004a00a44894a5d94b621dc016885c94b7009c015803110bd) (q (ReplayFast.packedGroup 6 0xe241c583e707ca1e8c15887ae83470e241c583e707ca1f741588830814f0e241c583e707ca1f64158881e807f029c020879909f60e24282838b095200fc410882f104e12640d1834d10460b040a8881f07660aa20d1c827070a0e241c387690ee60cec383403f8082029c3cc83c7005e29a42d0859b0ac6298c0d1803f09361264420880f04860b6c3ca81710e4d0b6e16d87cb02d612cc0e88ac70ffd0b6e0fe83df0dfe2152121c79903d21f8455182c50f2900fe0c9803e83d30e241c587e1056220d20d1c799059a215a0c9c3c707420f9c1f28123064200bc1c4838707160a945448a690b3a1724232846909a213540c982b1102e20ec3fc81a303a21f120c9c7e50fae1f4c0d181d10f75048e1c4838b0fce0ac441e403f805e0f1c14d8389070e00fc4238a690b32168c0918321054a2a244028141074a106c20f885b031e1fca0a8c389070e2afa091c389070e0e8c2268a8f157e213a01fc02f078e29a42cc859d0b9200fc19040ad815606ea01fc3c705360e241c382a5151202b418b844d0756119423484d109aa06fc01f8123027607441d288030ff61fd420f81930fd1048e1e3829b0f8e1f343df87c102820e9420f81930f79029e3cc8829059a2142021c38907160f9c1f287e3056220da020c79900821ed43d8806f00861edc3d683c7005e29a42d08535010603ec0cf87aa814b0f24536407d851e1ea2021c06f0f320f0c20d87ad005e29a42cc85a10b36168c29a8a7e808301fc3cc8123023e0c740f4807d05be010416d841d00860c541218a950a4615a44118821105214ac5474043883a0f0c036813f063a01fc05280a7107e20843fd8453005e29a42cc85a10b56010a053c0a710460d3454785a50af629dc3fb40a7805e29a42cc85a10b36168c29a8a86814b0c1c41440418f320c740f482df00da04fc05288511096210c414829f083e0f1c0178a690b3216842d385ab05e20c5440080a908a60c4c00383a5065601041f18a91106d02963cc831d03d20b7c036813f00fe047c091807d0a0213ec28280a5107e210441083c7005e29a42cc85a10b56158c2aa83a300861fec22b81f9062a098c0d183dd0f8e12c40a8822902d6029a021c31d107e0a7c420838507120e2c0548a770626001c195804110622a4415082b1076e1f740218791006e008c17680bb06520e3c23a871d06be1d8a2aac5ab0b4e0a7c036813f05e20c543fd80a908a60c4c00383a5065601041f18a911061029620f80a510460d3454785a90b4a15ac2bd8a770fee0bc418a40a5883e0f1c0178a690b3216842d385a30ac62a3c17883150ffa15543e480a502a205d42c0c28f101915560d1881b048a167a18ac457015607e40dd42f184862a5216fc7eb059a1fc20f4c31d00fe0e141c48387031e0bc416d82df104e208c41081e910510b7e3cc82df060f210c14d8a8b0b32168c20d82dd0b36298c2d08535005e0f0c1838ab485bf0a6c545859b14c6168429a85990b4600bc3cc83c30b1a06243e3818b01490b6e03f82f1070a0e241c3884510b2215442681e9869a1d643ae833b0df1029601683c90b3216842d185ab0a6a158c556898102ea05ac0bb81e900de020c2aa881d10360d3405241e99032072405340a588c629dc05280a78fba202c3fd82190b59029653b806f05b6020c16f8081074604a40488315014a029c0f4855581f61e5c55187e283d30df43c081e90b021552174c2e915791b2e4ec86cb054d16ee2ef85ba8f331e6441548538472152241cc04915211e663cc88528a4f149c2ce47998f320ad441c4ac78f3e0c82558cab10b41109e1c3838b00f6109c173479987120e2c16782ab00921e623cfc389070e1e7a562c389070e0e2c15482ab076200441734ac3816e2b06440846a8e4f0e141c48ac1067a0d0c3934ac190a60b5c3ca4abf815a0c5a3cfc2a515110f7e1ef85da8f3b1e7c158879c957b0e1c1c5842105c52aee02482aa855f014c1574a93952606d2547c06f151d21e643c81d103a621da43cc87903ce223255cc219036d29c65388a5c8b07078407a858302a92ade21382e4956b01bc0404ab388362976224842e85bb01bc20d82dc8acb07942b280f50bae138452e44bf897e139a558c543016d0cd624a8334955f0f54556c03502a929de05484530629001600281b48bab0f5401a85d48aff0bac53b4559836a15fc2ac4aab8a7e16745344a99953217142194aa98bae2a662a08a5e88270eac1d984128acb113c2b24a7f94c629fa2e1c41d0b852a3e1a682de950f298c2c64a7f85be020c1af84ec8b1b13b420d858c94f3239c2b4853313b11bfe26884ec8aa716142a946fb80da0202194c3290dfe0ce41a086fa8b9f29e444085ce94f30f140e9845114d51636037858d0105175653485d50b4129de1a88a7e94d7126423449298a4e157a2eec4810bba143c49449d980da020a473c2450edf107454a415382a611a42e4855e8ed7114423443d387a6114423485d90bab158c0aa451b80720f840ab445b88be116a243c51b0ba9094607084b704a10e5609b83948197121c0658216841316142c841ab8356118c104470b868e0cec3b745dd84620304240821684a71774070826d096e094a380c76b0e160cf4380476b867e0d243b54703868a1c0a19ac0d506691c0e1a183370e0516361af82de882f032c47342538b1a) (ReplayFast.packedGroup 6 0x6ca000c00703d2000416c807c80030004021803f0006067440b4001807e01043ed8003102e00bc3e283c9008e0ffc00080811076062c3f6841d14ba171c2b180a5039e076c0af80a9043201a2040c03f0006067c40b402f8406146a001c03f00820ffc0178043000200ac07a80030f8a02040cd80a91076062453c87ec8007063c1d983ff0792000a017c03f031e0ec40cc802f0f8a20c41e481a110762acc2e3856301f600c40f081548007000c04680310b0502361c48387013e028c18b808c8083063c1da8123014e00fc02040a787120e1c2278451011a2a24054404183261f1409d8123078a063c1d983b1014e0ffc0a981a3000201040218151005e0234418829f074a107c20d87ed032a20ea0d1c12303261f140f383c503d229ac2ec85630345054e1e285d101f6079c0a941a38276165c07d41938fb6011c01c8062831f20e440f82cd03d1054e53581e881f71f6c1ff8aa3008102a61c4838b0151032601880b6814f0f9c1f281e9059a029a054c7f905621f4a046c38907161f7c158883281030f840fb85da80fb0e241c5878f05621e12034c3890716202415887d480870e241c5879c807f0e241c58aba805f0e1c1c5807505cd001e16082b7104d000600180010f320b2416d4001805e001c0008799007e0c9c21387a5083a090c1e182a307120e1c3d6832505362a2c544859905561e9a01fc001005e1e64003803f06321ecc14f84270f4a10741e187ad0a4a2a2a01fc003005e1e841f080070002109c3d2841d0f32090c1e182a307120e1c01f87b3151211543d3831700161eb414d8a8b0a46166412287ab03e2055a01fc311005f000c3cc80810f32001c1e18001084e00bc18d8043007e1fac0538823027e107414f8a70807f1e640038001005e0b3401f4043807e0b34021403f863600fc424844f063e215a021c31b1046113c18f882e807f209c21387f105360f0c09f841d151616641d283e707ca07a2017c799084e0b7c3cc803f089a05440348205005e215a01fc03f0f320f0c28084fb0a0a081427284a9011a01f40c98042811b107409f83c3014e20a441784d10d3e29ba03ec29b083a04fc0464069883a04fc1e1807d053601a4021884b089e02362ab8a8a80fb107409f83c31046029c414829f09a2113c537403f884e1e6401f84990fe2209c42880698536170c5328a8a807f1e6401f8827056e2b1441a403f8f320814017c2cd105d001e3cc802f0001000e00087990006001c017cac510760b0442a4007805e001c20e8001084e000c01687990792052c03f8a5d0b8e158c0d2898102ea01f2017c007083a00b43cc83c9005e276429a85c714b900be0008003000e109c3cc814b00fe069401f841d005a1e641e48385070e112452e85c70ac626040ba8283051e2044017877506ba1de201fc41d079204ec18d831f0592208c41780a7053e113c5384007800e0002017c385070e0d7c1b08770800f1e6421382de80071e64164838700020e2c21082e700d20ba4016879907921eb441480030a6615844c0808d02d61e3455187d8800700b404180fb033e2052000c03f00821e640038003005e02a400080818f860b343e540018a0a13ec2548081083600043cc83c3063604ec064829d0ab615842a08a69104620bc053844f074903263cc8081078600044c0816b02ea04ec20d829d00fe0324177828902a6113c0c7840308021d920c7c3c314e1054e18d8581103503261e1812315660bd42e085a305b902a601f831f008100be00080810f8e0c7c3cc8847015200bc40c40a9863620fc22783c309a60a240f18928805f0c6c41f879907860a3c423844f0f32202c0ba849b03ba054a001c03f0082001c3cc808107860c6c001883f034600ba001c03f0082001c040841b00de0c6c00180010f320f0c03f8385070e29a42d0859b0a6a298c041843301e2132405440038f320f0c41080a710460a74102882f089e065c0c4881500061faa054c2ef06f500be14f8205032e062442388190fde113c001c4d3153d00060178821005a00bc04087c30836000c000879907860c6c0538823040a20bc2278a6f09a6065c40a408d879229d2040c799059220b2003c03f00821e640c78081000e0f1c16d4081805e0b6a003c03f0082063c17685a1036e166416d859d0b9216ac3cc819b0a6a0c7c14d831b06b20df43df87cf0f921dfc3e381410152114c53b806f069e001c18980830102023406481290a5a1f2c2a5849901fa073423442ed831e29a416dc19b0f85063e18d831f005a1e641e4818f105e29a42d08563130205ac0bb87e715461e6a0c7c02d0f320f240db818f14d216842b180a503c607440cf87f4831f1e641e4813b036e208441180a70fee0a7422981d1014a156c1d2841f031e1faa0dbc7990a02047c3cf80ab063e066c0c7819f04c60b6c09d83c9005a06dc2ad85610a8229a4410882f1046029c3f5829d089e107c1d241b7805a0f244c080a5036e05d40b581bf10262ae43f341b7805a0f244c080a502ea05ac0df81e3036e201c10c87d685b70e241c587c30f9e1f243e387bd05360f1c017844f14d204fc20f8599074a0f9c1f287bb05621f12020c79900820adc3d642ab82820e9422984510f660c643dc41f183e2080c3d387b9028217d2020c7ad0f321ebc1c4838b05a20aac0248782807f010401f83268487))) (q (ReplayFast.packedGroup 6 0x138c15082a5001e0074155832f09ee046c1cc8342804308ac065401d801e011c00e83950d150076007801d09aa0cfc19e8632803b003c010801d026a12ca010c00f090e1412007c02104420cdc00780210a0a0882010c2150685003e007836d0042126c33b4021801e0db41b882e9012218e200ec3ad0d2d005e1698a40801f0db40108017003a003c19f846881230dbc1a18021002e007400783b5066a0db409382a10556140c15182a5065e048417f811d09fa0d5c145849b0d0619e433a86850702038c28484b50cfe1834272809103ed0dbe1b78021002e007400783b906ea11a21dcc49b06ea19f41a386828687126c1a1834506921a5a1a1c49b0c5e0d0c31942e98cee0db417443b586da11a21d6c339068218ba023c337077a0eb41dc83b5068a011a282c33f0c5d085615584f705420a9410a832e866b0a84152849b066a188c33683470cce0db43314501891e12b2110c3b9076a0eb41de8047068a1a2c1b68676823f047c28341b5891e0882068c245036a03442cf44fb81d60972276c2b30592295a271c4e3002e003c03144e38542027a191c32509c60c8a272c43f0ca1122e248848a89b30d7c1bd84d7069912ce1de83ad054a0c8c2598320850b04cc1428a9c89ab008400782a506460c8423c80be897f08fc2f3429f880e0a7a259c0bd08f9126e24682aa8933078c4c341cb8396078c24541cb839625040e6893a8397072c0f28988892b07740ea8a3888e7041c2f7446f88de11cc1e044898a3a1222225c519097d001612280050305105e2e5844a81ab125406a420984d606b43b08209082d124e1ed8a8c892307440f181e7128d122e24581cf03c227fa245c95b0392252a0aec0c10aa6029209ec1d10ba9000e2bc813d08a202841d2852102ba000a22ac45b0379069e21f815b0916069a1b5c51d08a9042e076836b15060684085448b84ee084a244c23d091e12c2234c6270c4a008a1e3c14702860692121c3cd078e0f4452c4223876e0ebc20740a98152014c121413f891e088a041c02b01ea020a036c13f00da1482232c47708e20f02154c3f1055111662a884d888ab08f401f444f80ca113a229c23b0bcd113e227882505961e4a227c2d5058e1e2a206c40d07810fbe1f784910781111e2e084ec853f04b402b885285130d24144407b80f62ada03ec447053e01f2226c6af00b21bb2223c89b11260adc44a444380ba016c350433389260cca21ac45d08b2141a218c48b09120f02213c51d047e09fa210c48d095109fe13f803e881b006c172440393ee289c0e8898e88030f442ca845115810fe61fc850687fb0124030438789ea13f4256400180021e62183c3f10821063e015818e846310a418340a584620292121c4950485014e1fe805286f305042ac40e986f203a2009c00b0026018a180c3870eaa0c043ab43ed801a005403143e3946a0b24516406782b6019a1c3c7550ebd0dee1c3837b02ee05a44f143e187ee05821efc3ed07bb0f6c20843c987ba264c1e4889c87bb0f741e4816711610f7646e816913a50f260b9816d12f10e8648288ab02d6225a1afc35f13ca26c40b4890c86bf0d7c44e816b11610d7e0bb835e871f102c204870e870f22b444c816b12110e160b9816913a90df60b6897a86f726bc0b8897486bf25e40b889b082df0d7c1a7889b111205bc447434f869e05d40b388ae869f0d3c46d435f86be05e40b6817312ed0d7e1ae896d02e226421aec17702d227421a7c16b11490d361a688e9112205ac453434d869a26740b8896e869b05a40bb89da86570f5c208432991b2263c0b489ce86372574165888286330c640b8817712d10c664bf816913790c1618288bb059222f2182c2d706090c4e18988e905922382189c2d7059628ba188c03110fd0c1e1e689a4860b0b2c4f541a38346112a181c2e105f104ee2c7813a84ef15cc2c3426384ee098a17ac00d0036022a179c0a905d90b9e1d382e685e3072c4fc42ef943225340e989f285db1c0c38042e985d20bb434b42e986860ba2176c3370d1d0ba619e868a85cf0ea422340cb82b6032a16fc3ed082103f628680b506c203f216ec5b307210b6e01d80be821b0ddc08640fd824e0e442d985b10a8e153407e80dc85830fb42064041888a0102158c331065a034c15642ab854a0a84196422786ee0bca06ac0d5044d095627c85030951080e11e84aa8227044c10141b7818208c412a81b6814b03040524067880a0d24033429f85a20b144d04289890208c424f4255886a037a128c3d911f9090e06a822480cf143c0334215823610c20ddc0af0375044e0a58879110e073c46840fd822603f2102c1e70ba9014e0298162840721e444f41bb84aa06ea0fbc48103e3030423041e9815606e20dbc481093d06ce2dd849e8347177c2e6419588a202840da41938142000a0c7c3cb0ac906061e684ec82a70a3454041518a2216da09dc26d04a1048e14d8a8a81f701b420e8180815312544cd40a787da0fbc28340a589020852051c1db03be227a04fc09f05960afc51f409f91fe0acc47a408d811a027c182830d0ecd027e04686d906061b82046c30b06120c0436d404d809a0492040c08106160c2436b40818daa0c343af407d857e26a2034c45b0375011e314862b0781010e44b88cb03922392020c443078100fe0998298805f11e4257400388a2) (q (ReplayFast.packedGroup 6 0x44a00dc01f002a006c0068468826b1a0402280a50a3204cc08580c506d61982088c0450c9e0dac32140c5801e099404783bf076e0ebc1dd840d014a01141428229035a04440628644818f04d432540c5835a09941468149028604e40a2814702b6054c3e889b712d6270c2b8857502fe05f4124814f029a0a742c281170426031c0628485090614a2088c265011e0294022828504520444096861d02b6054c13b8210822b12040a8844f0229054613284b90496069c32441158902143c132843f051a17b42c58577022a1912095c0a5008a04cc28c80e90cb104a602b8128808b02942f880448253101c13f40cb84ca05140a3815b00ae2282022c149028e02944378265051a051416e8045019604ac338863d0c96184c1248245025209a40ad808f0cba1f4419e869502ba18b2095c0cb008a0b740a48147014a21bc132814502560c3c30485ff0c1618041228269086e056c30289c7067a112430b81510bf904ae095837f0196011416e8149028e02944378265051a19cc31f861504920914134808f0cbe0cf434d815d0c61032e06580450292051c052886f0ce218f4332826903521972065c0450292051c052886f0342032c339866904d2197c0d4c23b0355032e0d080450292051c052886f01960c3c30340cb802a050c0a2800d0196017c111830f0c121804134816f047618120d0c149028a18dc31f80cb01aa144c31a861b0c8217fc14f863a808b0c6402281a10c0e0c3c33441a1808a05240a380a510de0bd41328149028a06bc4e081ad034210fc00a800d0cbe0cf4326822300be011a0d0c149028a06bc4e081ad05ba093c126826502fe0114095837f051a06c40d481a1041f15d42b98117041e13ca0d8c0a504ca023c0d884370c1506c60a2814312de029426489dd079e10cc2e38563155e275a0d7c04504ca056c1de412b826204ac2ff41a18a22144c34d833d0cbd011618c866505ba09940a48147014a21bc338817d068e0d640bf85fb099200540a18145001a0684325815b138225bc4ee81b1035e06b41cc83cf04ca056c09c8177005205542ad855d0a420e945318093008a1104242842d02a615dc1f5435984ca051448f815b0c950d1e0528143028e01fc0d284370cf50c6600a800d0196017c111804705d106ae0528149028606aa16ec2dd05d30ef432542dd8292051c052886f002a003416e86710c7a1a4c18c82690cba0cf402f82e90d2a088c20388bc863305140a3836f13750b760a48147014a21bc16e82f58ce60c3c30442dd802a003402f826502860ebc0a283b7028e0ba4450888b1172056c0b5816704fe22dc207823d067a0b72174c2650292050c1d78145076e051c1da8319081e0cf406582dd02b626dc0d6860500ae187a16ec63704d2195a136c1d107a506ae23d8206822711fc061846081df0e0c1c0868681c7167c2d3844681b706b44e040cb829205141dc40b382360a62052c2f50722029430c830f0d3902961e383ed05ea0e440a1814501c6185409880b30d2203bc33980cb0446011c05284d704da0d641af863f0342109a065c149067a18c432f8057046609ac462836d035a19a2059c13104ca023c1bf8149075e05141db835b014a103c19e86310cbe015c11980b3114a06d40ad86688167197c31883b7075e103c132828d0292007c0a1800d150a08f40898669016602fc06080db05d2039433940a58a1a05240a18145028e011c0b780a50cbe09ac1378673019618fa052c22902860cf411d869b0c6219a41a380a505b9038e1e383ed05ea0e441328143028a0c3c1b0861101c6011c0b783ad04760cf430386170bfa056c203815081c70d6c25a8265087e14340a4801f02860ebc1db8147001a0ffc207833d0bfa0eb4302812f0c160d9421481a500fe02242ff80bf01c602d40d5845886cb105c26d436185ea0e441f683c7061e0d841bd83650c150dee0a183af028a0edc1bd840f067a0eb42fc436186b20d842ff860b0112109e09984c0878f0bd41c883bd8c020c3c32643b9847a06d21dac143028a051c4dd816912f90bd628f8a7b07260bd21d6c149028e1814135826f0c12032c2ff42f582860ebc1dd814708720bd40d2427f8292051c13f43918c26192c31680570d320e441da865d067a1a543258613002a0034349850b00be18b4096822307590ed60a4814704d609bc33880cb0c790eb60a1814502de08a41328149080e1524457868902b6035433243918c2600540a2800d07220dbc1ccc05f114d0dbe3098391002a050c006836f00be22421c8c64b00ae18b21b7c64b04ca0054006815b02ce05a4332805f06db0ebc1db804711a608f4207435782da25ca023c143028a011c0b7433d8292050c11f833c868700540a183af028a0edc0068427081e0a9219ec479040d0cd60a18145123a246c0b48864865f04b428781f685d305240a380ca855710dc04483c6854b017c1a642a38a3e29ea13fc8bd048a2332132c6030caa0c3c1cd86528357124449f40ef81de099206ec23b04fd029624080c10a8e16142ef80dd014a127405981aa854305c40bb8972813f027c16382d5057623ba132c149028e1314132425f858a286a11cc8d7056e236a112c2b905a2288a110c51d050200fa10ac48f044904862868390819709cc27d4091846608e42fb4047851e0d3200ec25d04be046427a8298801f) (ReplayFast.packedGroup 6 0x5dc46941b9931e28940bb88d8836305cc0b388aa835f00040b040af84b202bc0de4017802e13b451f82bd1491005e16382bb002d003e00d800f09cd06b61658a1e835726ac0bc8896802b005419241a98a1e127a0d3c3d107aa08c44da41a18a0613e4256419f87e20cca067c0cf05aa0b1c47d419385aa0b1c46a41878676011a00cc011003105fe53082ae809b1474026417d8a3a21c206bc04f02bd032e06582ac818b031412a40198032035a0aec11503d905660ac88e3056623820acc2bf059628aa0a9cac10171054628a84e6829f13f427a84aa829b053444982d71345053616482cb1135052650c81e71299051e005813e828b077c4cf4143891a0ac209fc115037104ee19f876c8273096c0c340d58916035449f4135859625c2027c04f009603f2095c1d3032501362478202800f001c02640cb800e032a094c00708a901a60038068824b001c21a40a7800e029a08ac00708b5044e00382608223001c253410b800e141a07ec007024903be04c84ac800f03bc003838907160acc1638abb106903be413838b0712001c55d810a817f0ecc1d58410800f02fc3cc80fd01de20d4003879901fa1e3c167881e800f0b3400340bf800e0b341688794801300243a54037806e02fa085c2bb103d03f61c4838b0551001e00383890716209c40f82d915761e32077c2b3057e1e32074c46b074629ca072c1d30801038620284090e2d037652f8033156102ce28e80b3027d001622883cb09a6107423585d10b4e15e400240db87a2134429382a680a31234256400d801a0e6c174404d80a20132000c15915420fcc00040d5933e074c4c14097812e008a067c9070596292a066c50309f212aa065c3f507f1003e007846e818b003c232409b801e0fba04cc00f08610106007804080c3003c066405f801e033a011c00f004500b600783c0803f0ddc13c401588ba0d4c18b400d80360a3c006814301aa051400a896d005a017a00ac00d003606740cf80d5029205140a3801f005a26fc4dc891d13a6039400a402d803608ac117827d0bed007e065800d01aa006c1df8149075e0514335827d050619a4111865708fa101c4e281d1046a28a2006c149028a06d4006801b04fa0312006c00d028a05240da801b003e09f432b401f828a05240da800d003606740cf81bf003d005609189cc801b006c0ce819f01aa05240a18145028e003400a896d137e26e448e89d3005a1bec29785330b4e158406e4015801a08ac00d827d0c09003606d801b033a035400a8143028a003404c891902e601844304099889e08ac132808f0036067c06a8015028605140068099013603a407080611111038606a8265002a05140a3800d01c2018445040e9802a051400680611161038620e828d005a0f3c53e85e90ab615842ae85a70a66298c3b789d9085e12dc070843f0a16054c2b7820f0275036e00a800d00c2036a072c5990b42169c2b180dd8ede06b453e40db803603540a2819d123a026445240d580360a3c132815b00bf032c30386690cc2145c1878664803f181c32b8149003e00540a18145028e0034310805f00ae0f2419a88b71186223c0e7814d10f602fc07886cb11a9032e0a28149036a00540a183af076e003402f840f02dd031e050845106f1031606286210466195a062c22d0456187a061c26703950116022834e814b0a2c0fb404784de03f2022c17306b9006e02380450196006c1328149028a19341a1865f014a03a433440a5808e193400d8045002a050c0a2800d06d6088c152404784ca03140478045014a04cc28c810b0196006c1468149002a0514006843f018e083406a836b01de088c02f80470c920444323861d01ca12e428780c308fe04b423040c781ba1984022826501ba10fc062808f0196006c14680db0702039425c80c706860cf4327832f0c39031e32c80cb003601140528265029205140d689c102b60c3c06340db808a029409985190216032c00d826502920514324834302b6036c32d40c58196011405281330a32042c30884b90c2a006c1328149028a18041a180c50c0a181c074c15b01b5037602282ab0149027602b809c8037006c065c149028e0294437804502661464074866e80370294022828504521464099810b002a003400d80dd067a017c11180e90196044c30386210c8604a4335411384ca10fc14681130c02193c324861d011e143c240844f01ca12e409681f08227099421f828d02b6044c30885fd0c2e0e0425c85dc822709940ad843f0b5e15cc3408265087e0a342878481089e045412384f281970054006805f04ca0a3430a864d0d2218c4334869b011e0e04072812d02ba0914065401b814a011414282290a3204cc0858265051a05240a2812b003618543268691011e0e0407281130cd203541b5868d0d3618c41a080c3025a015c3a4411384ca052400a8143028a0edc00681128037029402282850a3204cc085812b04ca052400a8143028a0edc006801b0c02184425c80c50c0e044e0d6815b12d6078c4e48a85138a05dc02f88a2818b011405285190266042c308838104ca10fc1428229051a05240a280d506d6183c30b85fd068211fc28784070365006e02280a502661464085812b01d2031409a8497044619842878265011e10fc1468149002a051400680d501de017c00d812d0252192432380e50972)))) (q (q (ReplayFast.packedGroup 6 0x15e40ca8245031227ba07cc2ad00ca07ec0f580f9119a23a40fb8189117903e601c8027079603a400282ad03f607ac0df8a0502a6134c51740e983d600e4063800514be16842a185950336019407488cf059e2832074c0f90072031c52f859b14c616742e481bf01d103e601c80c7000a297c2d085430b2a01940fd81eb118a0b3c4fe40c7855a07fc032823880e309140388182800b00140fe81fb00ca0ab40cc82c905962172024c0a10b9d00160ff82b5000a066449b4005855a01940f5828500720ad42b380f9033607fc15681eb03fa01240028a4f14a2047c4ef82eb00a6290c1f28189018d001615a8567037e06640c48004809311440a0803901f2066c0ff82ad0486019402488f711f623e443482eb0892134c1f388f1053a106c1d285c10855012601c80f9033607fc15681eb03fa01245278a51023e0bac1f38191018d012601c80f9033607fc156824309a60b5c526893305d62914024819113d50ad61568065007207ec07a831281cb03940a9802711f607dc0c488ba855b0ab415a4005800a248215ac065013d0a861e583d1146103a626983cb01d1078e15983a303c5087607a802b014211441228a930171038e050802b01ea239c3a280b880c70c6c16b82d28073066c0fe803900c6258c4b282b512bd018e0fe803912ca0a8444282cf12bd00e60ff81fd057e06fc01c84d301c6018c10e82b3879611ac5528122843b07f40cc81ff057e00e40f5891703ee062448a406383fe07f415f803903d606fc0c4806281c706640ff81fd057e00e426983cb03d60e8c2288917086617142a081231291018e4a480051285012612280e2807307f40fd821d0072255403180490566255a10ec1fd03f625540fd81fd059621f206bc21d01ad0b760508451158503460f280a108a2034209fc503027d001e01d80068227006c089420f86d20224107407785ca01dc17142d988f20132169c883059221fa160c27d0bcd0afe4b38961059e019444342bd83860aaa15dc0f9056f00cc55580b8843722043b541d191be0744461413987a211aa08fc11f12bd000627e84f7000204e209fc4f7043604fa158c51d047a1402157c34912090aae155806511a10ab61ed830685570b5450742a9863a0cc2011c02305e2254a153c0590d650a9646788c509a62342150c03907f90a1e18f839482a711440508152843f08f40544183883a060a0e9c1a10581072e27c81ca832b074c0ca4139843e0582063c28714aa291c4af8a0713da0a7420f8245018d047e07a893480f301e408f842502710a7e20e81e2834f069c4d2428d85ce0b7a121c243050f0a1c52983cb14a10a1e1e183c514a9078e1e58a98839b07340e481e311a10a1614288cd0592231a142c2d70596281213fc925127207dc493427987560b7a00ac4a50029089636886c302b61ae2101c1f71175035606a822483e305841f084c703e104560a48115038101de03b820284ef070c50942758096057a0c2c4c3030909b613a844a8007074c00140b1850e02c2063c1d3018d003e28a800e82af10ec21e83a4829305140f481c0828b05241368157028a24fa0abc1d903ae25020a4c14902ae26540f2893c84db076c0ea81dd12b507160e282ee8083025402082fa84d309a4364830b0e8d09a618683090d8d099e15b88c8847308e416482cb121d001e081800684cb231c13688fc84bf1bd402b8722821f043c192425b8d560c34390425984b2078c0b4c90f02d2279a12cc1e302d705dc0b588b2847323f416b8a52844f0194113822b80ca025a113c227013d06ae029815f07c2012c17f41a986160c2435b4097835206aa04ac095012d089e1eb830683530b5416382d311f1068e28781a3035108964cb89fb03a228ca0efc0ed06a902be0b080d7015e00020b8c89f136605c44bd41cd913e073444641c7838e077c0e6849883bf283c0e489ac838f28e44fe81d1133107160e281df038e251a0e2c95b038a27fa089c11304b6044c12c40bb8176089411c40bb943e097c46a4023839a07944a24007817604040038022833f022411341258e0a1c3419c871281370e5c115402d833e00b404d8124845f237c0f3887a8327064c117426384c607740e3888c84c723440e1889e830b0614131426193ea26340e88a2084b70614016422f943a0b2c46c422b86c6131a0dcc22f045506c60d88328835706ac48282c911e906ae16b82cb149105ce0dc81ab02ea05ca12cc5f30059092e3bd83410ed909260b489ca848f11b41cf846682e705cc482423186ea0c9a0d8c1b1046108d61c2899481a702a40af805302c2034c199423186ae225a117c495133207644d641498292262a115c98f142a078c513403f8a3a00fa00bc053002d088e1f182c714b5035606a81e30392282206ac9a7039a2612061c0c301a9084e0f08aae84230e9c55341cf8a32073a062c423088a0312107c281084d08261048730841b0ec41d48410822313f427a84a8802b005408840e181c21c8420587148407010417e41f7839a0012059c23d016502be22f80ae83e30fec085415783c2078c4a940b184f602c41914125824a0cc20a3c14702ad005600a8326809f013c0b141cf897a042a0e5c4ff09d106f61d082a113c205a44d5416d837a05cc0b6896e837b22440b388a682f306f40bc899d02e623a20bcc17502f222420deca171316) (q (ReplayFast.packedGroup 6 0x81c05581a1056204a40c28387014e044c195800f153612fc0df8051012a04d401e409580ca00f40d883c9012a0314269816d11a5031612885d5113d021e04380bd873609a2043c0bd0a3a00cc01f82990012046c1b98215010d02f606a82c7038d00e603283d9007101de0068076814b129420a407786020bdc0e78076813b235416380b8811f023c04e4099851e069204ac0a5068a04ea043c11501e609e4066404b82be012c069403b8a3a00ea042c51d01dd01d603a8267119901d615c82d1141500de0998037000e2a5a039c39b0e520c2c35b406180be0c2c186870880bf1a9c18486a48047008c0e2404182d205c201dc0990961006611b80ea802304cc07684270212001e0828103020e039c239801b0076001c04a808c800f040c08080bd020a006c01d80fd00c211cc00380870101001e0828103020203f4008810701ce11cc00d803b000e017c00c8321008202fc18b828d06060202020c2fd011900660828473003100460818101020a041c07380bd08e6006c01d831d018e03f4042836b0a3a11d42388477094216b40088007094a006600d80c50119004600d801100ea01cc00c81df008213ec1968143098e032a042c01b00c309040428060818f040c082801b0076041c073809508e6023201ac11d01ad008e0638022805300d401440f3837e0522075c0eb0e56147c1c9872481e30d6c09040eb86161ae2074c6f1080a1bca072c05d0d4d038e37e830d0d4503760ed81d5004d036e36683090d9d03660bf81b481a7014c1f082fc818b0be406282fc81a307742ea88e0819f052c0b6824911a5031e0ec81d7057d02e605c806511b102e61658a1c816f074444740b184c207441678402804b009415386ee814b1c1419b870c8147110c226409f83ba0af204bc0030b79024e4a782c712a100de099803680ab0154108408b82b616bc278821681070f6c01c407b80f60124117407b911e028c43b406f8956053c24781ae80db034c0b7402980520c42024c1db009101ae13d83150161018e031814d03c20c4a002c44f0009015626f84dd021500de07582730211004e00980368093077415f403d83521ad418687288073025c183809e8067105411e80bf03d900ae0f284d303c5009e4aa82c712b1009602d805d0d45000e00180650336033a001c199037e00e40418003018d001614584810365000e1e58003004e001426982dd01b200ac0fb8189124500160fd81ff000a00e40018027010602840df8a3901b202dc29e8531031206644f480251261001600180390106066c0fd81bf000a0a8401e8049006628ac1618a2c806706fc0fd803900ca020c001800503360a8401e8049004e0c4c51683f101b200cc2f5404988a2009c05081230566037415b85990b3a133c2bc85c9025606543b5829b05a20154144806d04a500f6001819b03f628dc1678a30800b066c0fd8005033224ba019c0a1092e086c05b400583f600e4001800501b206644954005837e07ec01c80830142000c00283cb004e01940ac83f1016e13842eb876b092e17aa002c0390006020c0fd81bf033224ac024892c800700e40418065033607ec0ff81bf045200f400288ed0f121e1c15088e100de05ec001819110cd000e019829b08a20284159812301ba0adc26784cb0b32167409380f30af2172409581950ed6030427584810b22164c2c78585022e16fc10b806b0832000a037c06503f60014470803d03fe23b401c8033037e020c22880db0536066c15087870f1202840a082291172107452f80dd056e16642ce859b024e169c2bc83a50b92298c095819508d61dac060824f049a133c03780ff00da299c07d809302ae0292037c4850a9e152c2c285b907d2085a002c03d0072020c03281ff000a02e40df845109a6080c5548138800b00f401c8083014201940fd81ff03fa06fc002806f01c6064407b406f91fa242c1e682ba800b00f401c8083014201940ff81bf000a23f41e6819110ea03d415b4005807a020c0df84510796134c00285d108d5001601e80050106019401c81bf0b56064403d8869031e01bc479407b89a6114409c82b30ba6298c0c0886b00f603a41a585e310d900f60418065033600e40fd81ff122223ac47d803d117e03942ca853f0b3a297a01ec1ff033601944888039000a23ec04181fb11d606fc122821d032a21cc2be803d09c2165407880d1120201d404540e581ea0644439406f81d201bc47840e389a60f2c0418065033600e40df80e4805700ac07a8152817300e404181bf033221d407180f8810701940f5811f03fe066c0fd82a5118a02e41558039037e231c0418191053e22d208fc1eb05960b5450140e986a201ea05cc19b03d628340cd81eb140e01940cd81eb059e233a041c4d303c6218a037c41b00de29cc25d8082800b01940ff8005017203a408f819910e9047e0ff819b00ca24440fd88ed007207ac155802b14f203e60c488c081d300e401382d7055a02e40ff819b14b207ec51e81eb055600140c4819904fe29e44f840b981720b5c07c40b9817203e407482ad00ca00e40fd81eb11c2231c2698449073a17042bc8195048a062418240b981d20014032819b007207ec0f581bf146223ec5038027014202e429d8579032a09140c489ec81f300141568065033600e40fd81eb037e03e45088a3b121a028401380b90a76) (ReplayFast.packedGroup 6 0x57a016c021014e00b401281f900ca0064022816102fa0002016c021004a029c0fc804d00010096010814b014600e401180bd01ba024c0f08222804711e40004021851e00840f980ab00ca0a4c1388281062a02b403483b30756074c00c800902c60112010c28f004200e403281f508ae06ec035846302960a4400c800d005608440274021851e01940a5801f00f6012404982cb00e9007e13e80bc802702f411f802c8023027c01180410026009400c830b0dca02bc36e8097005e1b9c05c801f047e08f435480bd0d9e0a040108589002216d407886de805f00641148233017a00b613e802e804701041c68055013e004c1c6801900ca023402e8345043e00b4025815b1155007e114823f008e02f200cc39b00790036032827d0a3a065c0b7806f091200340b0401380320144033839b012e004c3a1830f0e7d004e1cd805100261bdc18786f48027019c02880570062026c11e8295051e08fc01180970736017c25080590e5a004c00f808906ee04343ad82a880bf019c02880570062026c11f823d052a0a3c01180970736147402f842100e201cc00fc0bd0e6e004c107801f04121cea009c0bd00261c62039c05100ce015c018809b00be1474210823f017a008c113830f033e1c6c0c38738806301441cd822d046602f401880718e5e0c3c396403180ce017c16c4013806202d400940678082019c1cd873c80cf0144020830f0e81017e028804100be1d041cd830f0e79017e1cd800b04fa02f4007805900ca01e437a823301390166185805187361afc18486c08083125c0004037837202f2002c4d9063e0012018c73f04de1c62012c131025e017a011c6bd0e6a0e6c1878732803300641cd8722803302443564017811a05bc17081aa800b01041a6400380e202ea000c059082a0064000805100b6008c07580510a1e016c2f8827d0582088c22982290162017c35d86b10d5a0d24240843f000a13340d140018032016416080650062105400c823b004a00041128017115d00060328031082a006402c8025061a03ac372870f025a09f416084530e8208a4001874f0182056c04288af011e01fc0004031804a03ac00c806500b2008c1c7827d05821d0437284530452000c096874f0182056c042808f00fe0b2400088a8804b01f420a806500620274113890d004a243c00c80590be20a3c11d803509a6020401b8073025a1b9c35d80670d89020602f830d0e2101ce03e8349006e03040db80df09de143c2a287430dce15b42d7815b00e500de3a8830d0da500c600c803100b1009602c8019004a00c611482c0804b01f400c81bf00ca105404e8227000608040f7890d1136220c46683cf006202840aa856109c20abc064401980ca10540128081003201f41574019804a019400c809d051e01642f880370efa0c34374403780ca00d405e826f04d602dc01180e1006e1d4a05bc0bd04de089c0328415121a135c484837104b502060128065003202741478035017a01642f880610e2209bc15186ea804b016409b851f0bca0092030c30d00bd006605e806500b2105411480190bce020402f819700c202c6186805080c3226c0ee81db121e0a1c441405b80b6017402f405180a201ca02cc06500aa01f420a80610692241402e805900e60c2435a40af80be0cec36e4091861e01ca03ec49700f9022e10381c101790156045877706161b92006c3a707620fcc1fb83fb001a015200cc0bd01220062017c00b005d029e00584148147051410580bc806f0dc401b405f81c6145c02f409f871a018204dc0650139025e1418082812b16b412a815c810f003c20a407d8816021a038c07100f9022e18683090dc5021e011807280830d7c269817102d6010203bc1cd0069009e0df80ad00ed004e0138013006901c60e18070810b14e429b85850ada022a028c05b00a1020e23a822702a20444007838681030e3c074407984be1afa01bc273006d01de13180b68077027c058400d801a00ea008c367002101d64c681e7144100ae0b7803900ea237c015889e80eb0e140424035844600d40418890806b0c4c470803511a602944768075027a231203ac31311c200d446980a511da08140198026806b0c4c06880748003089c04c800104760a5414b827507c200d203ac03911d901c603a8a0514020b144634035806a01e407e402d81b60c2c186874c8057059c4594029824a1c2c1254023880a1024075401b835a236a00ac219052a0a5c057400f851e002e00580390561002e00585e70a3a00e400780150416083400d83db01dd0056134814500460f6c1ef8146801708fc11e800f0072043c11f800f0072147414a802b041a006c19283270052030c1ed809707ba0f7c00580a7002a00b41a9811d04ba131c04d8231010100a61938325017e083403284a3044e125c00d80a300520f6c04b83dd07be002c1f880a7002a00b41a9811d04ba131c04d823100ed00a60d381a50afe01c404380291122227444681f7111500a60148154810f0afc47688fd0426227a038c55b0abe169c2e48087122223b415588c100e2240a043c76b054a091a015c065047e089c0078039092e06240c680c31226028c0438891113a227c449885f005621da043c5d504c902161be8234800f001c16d405181ca01ca007c00f09260f6c01c801b041a0212007c039010e08fc28e82990232))) (q (q (ReplayFast.packedGroup 4 0xe400380190056000404182c1003a02cc28e801703e1001e00380bc8013000c0c6819d001206fc0328029006a08ac05285d5000a019446388fb117607dc47e40098006067400780bc800700140a5802100060024011808a801309f40014007801200541678006800702f4010800500ca052c00080190076118c01c802b000603640b2402d80ca05d40bb809c8043000411f814b0042001403280bd0456029406a8077059e071a007c001000a01940a5800f0052088c0e48043119a0b34463402980b60062010c18b0296026200ac015039209da00ac00513f607544fa400980ca00d40ea809c800f001405c81d5038627f2002c009005e00cc0168009005e02ac09f8015052e02f41138021029600dc018803d062a16b400380190132095c0858065029606f418f831d000a072c1ca85e1005100f60328259003100de2448094805f0024043802e806301940a5834d003100be010802d017a01940a58062805b0024012c23f00010026010800900ca052c2f3803f0032029c0b98065029601b41764009804201940a580250bce00b400485ad0072122400c802f02e50026012802d0042179c1138065029600dc018800b082607a405680a904da002400c802906e60f2401584d3019d00c60a580370bce12bc017c06500120064022805305e6) (ReplayFast.packedGroup 2 0xe405f805b004e01ea004c0130001001e043822a8007000c44d400580221de4137871e8007089c0048007000a01940a58003007200ea001c019000e01940018009005a038c119801a801302f4011814b000e001400f808a800f001c01280bc800f0a3c0074003800a01940a58003033a0634004808b08c6)) (q (ReplayFast.packedGroup 1 0x16c0418035001208cc110839b00c20012001c0010012006403280070442025c1cd800d001605e4002805b0812000a006c00700120064032800d04e2) (ReplayFast.packedGroup 0 0xca001c0c980190006065c03280070002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14273 : (runProg 6 (evenMask 217) (s14273,get4 s14273 0) p14273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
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
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h76 h84 h86 h88 h96 h98 h104 h106 h108
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s14273 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z6436,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1330,(R Z7588 u98 98),Z1330,Z1330⟩,Z2654,(R (R Z3982 u72 72) u84 84)⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z6744,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,(R u96 (R u86 Z1540 86) 96),(R u63 Z3025 63),(R Z4614 u38 38)⟩,⟨⟨Z702,Z6861,Z702,Z702⟩,(R u40 (R u36 Z2035 36) 40),(R u127 Z3255 127),(R Z5043 u76 76)⟩,⟨⟨(R Z1046 u22 22),Z7215,(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u63 (R u15 Z2417 15) 63),Z3564,Z5910⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6540 u98 98),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1389 u95 95),(R Z7651 u98 98),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u113 Z2732 113),(R Z4070 u76 76)⟩,⟨⟨(R u1 Z414 1),Z6764,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u113 (R u65 Z1701 65) 113),Z3101,(R (R Z4737 u72 72) u76 76)⟩,⟨⟨(R u79 Z751 79),(R Z6936 u98 98),(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R u106 (R Z2183 u98 98) 106) u108 108),Z3317,(R Z5190 u120 120)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z7248 u98 98),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,(R u49 Z2515 49),Z3641,Z6104⟩⟩,⟨⟨⟨Z88,(R Z6612 u108 108),Z88,Z88⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z7738 u98 98),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R u63 Z2824 63),Z4182⟩,⟨⟨(R u15 Z518 15),Z6792,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u36 Z1826 36),(R u127 Z3163 127),(R (R (R Z4810 u72 72) u87 87) u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7052,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2252,Z3418,(R (R Z5506 u87 87) u120 120)⟩,⟨⟨Z1289,Z7321,Z1289,Z1289⟩,(R u113 Z2540 113),Z3810,Z6192⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z6715,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,(R Z1496 u95 95),(R u113 Z2958 113),(R Z4434 u38 38)⟩,⟨⟨(R u15 Z621 15),(R Z6829 u98 98),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1899,Z3221,(R (R Z4898 u72 72) u120 120)⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R Z7136 u98 98),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,Z2364,Z3495,(R Z5812 u38 38)⟩,⟨⟨Z1305,(R Z7389 u108 108),Z1305,Z1305⟩,(R u113 Z2576 113),Z3861,(R Z6276 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1339,(R Z7596 u98 98),Z1339,Z1339⟩,(R u36 Z2666 36),(R Z4002 u72 72)⟩,⟨⟨(R u86 Z293 86),Z6748,(R u86 Z293 86),(R u86 Z293 86)⟩,(R u63 (R u15 Z1569 15) 63),(R u127 Z3045 127),Z4678⟩,⟨⟨Z720,Z6878,Z720,Z720⟩,(R u40 (R u36 Z2047 36) 40),(R u63 Z3265 63),(R (R Z5051 u76 76) u120 120)⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),Z7226,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,(R u127 (R u79 Z2446 79) 127),Z3578,Z5987⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6556 u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1394,Z7686,Z1394,Z1394⟩,Z2753,(R Z4098 u76 76)⟩,⟨⟨(R u1 Z426 1),(R Z6769 u98 98),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1812 u100 100),(R Z3118 u108 108),(R (R Z4765 u72 72) u120 120)⟩,⟨⟨(R u15 Z760 15),(R Z6982 u98 98),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2189,Z3325,(R (R Z5307 u84 84) u120 120)⟩,⟨⟨(R Z1154 u24 24),Z7262,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2526 113),Z3670,Z6124⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6656 u108 108),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1455,(R (R Z7760 u98 98) u108 108),Z1455,Z1455⟩,(R u40 Z2871 40),(R Z4234 u84 84)⟩,⟨⟨(R u15 Z530 15),Z6809,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u40 (R u36 Z1830 36) 40),Z3177,(R (R Z4823 u72 72) u120 120)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7097 u98 98),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u36 Z2262 36),Z3437,Z5582⟩,⟨⟨Z1293,Z7331,Z1293,Z1293⟩,(R u49 Z2545 49),Z3823,Z6212⟩⟩,⟨⟨⟨Z194,(R Z6721 u98 98),Z194,Z194⟩,Z1506,(R Z2989 u42 42),(R Z4458 u120 120)⟩,⟨⟨(R u79 Z646 79),Z6836,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1958,Z3227,(R Z4903 u72 72)⟩,⟨⟨Z973,Z7173,Z973,Z973⟩,Z2383,Z3524,Z5855⟩,⟨⟨Z1311,Z7443,Z1311,Z1311⟩,(R u49 Z2607 49),Z3875,Z6300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6480,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1362,Z7630,Z1362,Z1362⟩,(R (R (R Z2696 u84 84) u100 100) u120 120),(R Z4030 u72 72)⟩,⟨⟨(R u15 Z309 15),Z6753,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u96 (R u88 Z1646 88) 96),(R u127 Z3056 127),(R Z4698 u120 120)⟩,⟨⟨(R u15 Z727 15),Z6883,(R u15 Z727 15),(R u15 Z727 15)⟩,Z2083,(R u63 Z3270 63),(R (R Z5055 u76 76) u120 120)⟩,⟨⟨(R u86 Z1108 86),Z7235,(R u86 Z1108 86),(R u86 Z1108 86)⟩,Z2477,Z3593,Z6000⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6572,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1404,(R Z7695 u98 98),Z1404,Z1404⟩,(R (R Z2777 u22 22) u38 38),(R (R Z4110 u76 76) u120 120)⟩,⟨⟨(R u65 Z452 65),Z6777,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1817,(R Z3122 u108 108),(R (R Z4771 u72 72) u84 84)⟩,⟨⟨(R u15 Z767 15),Z6991,(R u15 Z767 15),(R u15 Z767 15)⟩,(R Z2238 u108 108),Z3375,(R Z5450 u87 87)⟩,⟨⟨Z1248,Z7290,Z1248,Z1248⟩,(R u113 Z2530 113),Z3759,Z6140⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6676 u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1470,(R Z7766 u98 98),Z1470,Z1470⟩,(R u49 Z2921 49),(R (R Z4336 u38 38) u87 87)⟩,⟨⟨(R u79 Z555 79),Z6817,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u36 Z1834 36),Z3194,(R Z4836 u72 72)⟩,⟨⟨(R Z887 u22 22),(R Z7113 u108 108),(R Z887 u22 22),(R Z887 u22 22)⟩,Z2326,Z3458,(R Z5651 u120 120)⟩,⟨⟨Z1297,Z7340,Z1297,Z1297⟩,(R u49 Z2549 49),Z3842,Z6243⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6728,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u96 (R u86 Z1528 86) 96),(R u106 Z2994 106),Z4498⟩,⟨⟨Z671,(R Z6840 u98 98),Z671,Z671⟩,(R Z1975 u98 98),(R u63 Z3241 63),(R (R (R Z4934 u76 76) u84 84) u120 120)⟩,⟨⟨Z980,(R Z7178 u98 98),Z980,Z980⟩,(R u106 Z2387 106),Z3539,(R Z5863 u120 120)⟩,⟨⟨Z1319,Z7487,Z1319,Z1319⟩,(R u113 Z2623 113),Z3882,(R Z6332 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6504,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1369,Z7642,Z1369,Z1369⟩,(R u49 Z2701 49),(R Z4046 u72 72)⟩,⟨⟨(R u40 Z366 40),Z6760,(R u40 Z366 40),(R u40 Z366 40)⟩,(R u96 (R Z1655 u95 95) 96),Z3085,Z4718⟩,⟨⟨(R u79 Z742 79),Z6901,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u106 Z2168 106),(R u127 (R u96 Z3294 96) 127),(R Z5098 u87 87)⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),(R Z7243 u108 108),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,(R Z2504 u104 104),Z3632,Z6020⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6592,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1414,(R Z7726 u108 108),Z1414,Z1414⟩,(R Z2800 u120 120),(R Z4156 u38 38)⟩,⟨⟨(R Z484 u42 42),Z6782,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u36 Z1822 36),(R u63 Z3140 63),(R (R Z4782 u72 72) u84 84)⟩,⟨⟨Z811,Z7035,Z811,Z811⟩,Z2248,Z3394,(R (R Z5496 u87 87) u120 120)⟩,⟨⟨Z1285,Z7295,Z1285,Z1285⟩,(R u113 Z2535 113),Z3765,Z6168⟩⟩,⟨⟨⟨(R u36 Z159 36),Z6696,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1492,Z7852,Z1492,Z1492⟩,(R u113 Z2952 113),(R Z4386 u38 38)⟩,⟨⟨Z580,(R Z6824 u108 108),Z580,Z580⟩,(R u36 Z1838 36),Z3200,(R Z4879 u72 72)⟩,⟨⟨Z917,(R Z7123 u108 108),Z917,Z917⟩,Z2348,Z3465,(R Z5802 u38 38)⟩,⟨⟨Z1301,Z7349,Z1301,Z1301⟩,(R u113 Z2569 113),Z3849,(R Z6256 u98 98)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6735,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u86 Z1534 86),(R u106 Z3007 106),(R Z4604 u38 38)⟩,⟨⟨Z690,(R Z6845 u98 98),Z690,Z690⟩,(R Z2025 u104 104),(R u127 Z3250 127),(R (R Z5024 u38 38) u76 76)⟩,⟨⟨Z990,Z7186,Z990,Z990⟩,Z2394,Z3553,(R Z5870 u120 120)⟩,⟨⟨Z1324,Z7577,Z1324,Z1324⟩,(R u113 Z2634 113),Z3886,Z6416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6444,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1332,(R (R Z7592 u98 98) u108 108),Z1332,Z1332⟩,Z2656,(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z6745,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R u96 (R u86 Z1541 86) 96),(R u63 Z3031 63),(R Z4616 u38 38)⟩,⟨⟨Z708,Z6862,Z708,Z708⟩,(R u40 (R u36 Z2036 36) 40),(R u127 Z3257 127),(R Z5045 u76 76)⟩,⟨⟨(R Z1048 u22 22),Z7216,(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u63 (R u15 Z2420 15) 63),Z3572,Z5960⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6548 u98 98),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1390 u95 95),Z7657,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u113 Z2738 113),(R Z4072 u76 76)⟩,⟨⟨(R u1 Z415 1),Z6766,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u113 (R u65 Z1704 65) 113),Z3106,(R (R (R Z4742 u38 38) u72 72) u76 76)⟩,⟨⟨(R u79 Z755 79),(R Z6941 u108 108),(R u79 Z755 79),(R u79 Z755 79)⟩,(R (R u106 (R Z2184 u98 98) 106) u108 108),Z3318,(R (R Z5218 u84 84) u87 87)⟩,⟨⟨(R u86 Z1120 86),(R Z7254 u98 98),(R u86 Z1120 86),(R u86 Z1120 86)⟩,(R u49 Z2518 49),Z3661,Z6108⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6616,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1447,(R Z7739 u98 98),Z1447,Z1447⟩,(R u127 Z2846 127),(R Z4202 u84 84)⟩,⟨⟨(R u15 Z519 15),Z6806,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u36 Z1827 36),(R u127 Z3165 127),(R (R Z4811 u72 72) u87 87)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z7072 u98 98),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u36 Z2259 36),Z3420,(R (R Z5507 u87 87) u120 120)⟩,⟨⟨Z1290,Z7324,Z1290,Z1290⟩,(R u49 Z2542 49),Z3813,(R Z6196 u98 98)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z6718,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R Z1497 u95 95),Z2965,(R Z4436 u38 38)⟩,⟨⟨(R u15 Z622 15),Z6830,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1918,Z3222,(R Z4899 u72 72)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z7143,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R u106 Z2375 106),Z3496,(R Z5813 u38 38)⟩,⟨⟨Z1306,Z7392,Z1306,Z1306⟩,Z2594,Z3863,Z6280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6464,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1340,Z7602,Z1340,Z1340⟩,(R u36 Z2667 36),(R (R Z4014 u38 38) u72 72)⟩,⟨⟨(R Z295 u72 72),Z6749,(R Z295 u72 72),(R Z295 u72 72)⟩,(R u63 (R u15 Z1572 15) 63),(R u127 Z3049 127),Z4680⟩,⟨⟨Z721,Z6880,Z721,Z721⟩,(R u40 (R u36 Z2048 36) 40),(R u63 Z3266 63),(R Z5052 u76 76)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z7227,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,(R u127 (R u79 Z2447 79) 127),Z3579,(R Z5991 u98 98)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6560 u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1396,(R Z7688 u98 98),Z1396,Z1396⟩,(R Z2774 u38 38),(R Z4100 u76 76)⟩,⟨⟨(R u65 Z440 65),(R Z6774 u108 108),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1813 u100 100),Z3119,(R Z4766 u72 72)⟩,⟨⟨(R u15 Z762 15),(R Z6987 u108 108),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2191,Z3326,(R Z5308 u84 84)⟩,⟨⟨Z1235,(R Z7284 u108 108),Z1235,Z1235⟩,(R u113 Z2527 113),Z3697,Z6128⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6660,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1456,(R (R Z7761 u98 98) u108 108),Z1456,Z1456⟩,(R Z2881 u24 24),(R Z4238 u84 84)⟩,⟨⟨(R u15 Z531 15),(R Z6813 u108 108),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u40 (R u36 Z1831 36) 40),Z3182,(R Z4824 u72 72)⟩,⟨⟨Z864,Z7106,Z864,Z864⟩,Z2295,Z3451,(R Z5584 u120 120)⟩,⟨⟨Z1294,Z7332,Z1294,Z1294⟩,(R u49 Z2546 49),Z3827,(R Z6216 u108 108)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6723,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1507,(R Z2990 u42 42),Z4462⟩,⟨⟨(R u79 Z647 79),Z6837,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1959,Z3228,(R (R Z4918 u76 76) u120 120)⟩,⟨⟨Z974,Z7175,Z974,Z974⟩,Z2384,Z3525,Z5858⟩,⟨⟨Z1316,(R Z7450 u98 98),Z1316,Z1316⟩,Z2619,Z3879,(R Z6312 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6492,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1363,(R Z7633 u98 98),Z1363,Z1363⟩,(R (R Z2697 u84 84) u100 100),(R Z4034 u72 72)⟩,⟨⟨(R u15 Z317 15),(R Z6754 u98 98),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u96 (R u88 Z1647 88) 96),(R u127 Z3061 127),(R Z4710 u120 120)⟩,⟨⟨(R u15 Z731 15),Z6884,(R u15 Z731 15),(R u15 Z731 15)⟩,(R Z2107 u42 42),(R u63 Z3272 63),(R Z5056 u76 76)⟩,⟨⟨(R u86 Z1111 86),Z7236,(R u86 Z1111 86),(R u86 Z1111 86)⟩,(R (R Z2501 u104 104) u108 108),Z3595,(R Z6011 u108 108)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6580,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1408,(R Z7696 u98 98),Z1408,Z1408⟩,(R (R Z2778 u22 22) u38 38),(R Z4116 u76 76)⟩,⟨⟨Z459,Z6778,Z459,Z459⟩,(R u40 (R u36 Z1819 36) 40),(R Z3123 u108 108),(R (R (R Z4775 u38 38) u72 72) u84 84)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z6998 u98 98),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,(R Z2240 u108 108),Z3378,(R (R Z5477 u38 38) u87 87)⟩,⟨⟨Z1259,Z7291,Z1259,Z1259⟩,(R u113 Z2531 113),Z3760,Z6148⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6680 u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1471,(R Z7767 u98 98),Z1471,Z1471⟩,(R u49 Z2932 49),(R Z4354 u87 87)⟩,⟨⟨(R u79 Z556 79),Z6818,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u40 (R u36 Z1835 36) 40),Z3195,(R Z4837 u72 72)⟩,⟨⟨Z888,Z7117,Z888,Z888⟩,Z2327,Z3460,(R Z5705 u120 120)⟩,⟨⟨Z1298,Z7341,Z1298,Z1298⟩,(R u49 Z2550 49),Z3845,Z6244⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6729,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u96 Z1529 96),Z3002,(R Z4502 u120 120)⟩,⟨⟨Z676,(R Z6842 u98 98),Z676,Z676⟩,(R (R Z1976 u98 98) u104 104),(R u63 Z3247 63),(R (R Z4935 u76 76) u84 84)⟩,⟨⟨Z984,(R Z7183 u108 108),Z984,Z984⟩,Z2390,Z3540,Z5864⟩,⟨⟨Z1320,Z7567,Z1320,Z1320⟩,(R u113 Z2624 113),Z3883,Z6348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6512,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1371,(R Z7643 u98 98),Z1371,Z1371⟩,(R u49 Z2706 49),(R Z4050 u76 76)⟩,⟨⟨(R u40 Z368 40),Z6761,(R u40 Z368 40),(R u40 Z368 40)⟩,(R u49 (R u1 Z1669 1) 49),Z3086,(R Z4722 u120 120)⟩,⟨⟨(R u79 Z743 79),Z6905,(R u79 Z743 79),(R u79 Z743 79)⟩,(R u106 Z2169 106),(R u127 Z3296 127),(R (R Z5099 u87 87) u120 120)⟩,⟨⟨(R u88 (R u86 Z1115 86) 88),Z7244,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,(R (R Z2505 u104 104) u108 108),Z3635,Z6028⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1421 96),Z7730,(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u63 Z2808 63),Z4166⟩,⟨⟨(R u106 Z492 106),(R Z6783 u98 98),(R u106 Z492 106),(R u106 Z492 106)⟩,(R u40 (R u36 Z1823 36) 40),(R u127 Z3152 127),(R (R Z4783 u72 72) u84 84)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7040,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2249,Z3412,(R Z5499 u87 87)⟩,⟨⟨Z1286,Z7296,Z1286,Z1286⟩,(R u113 Z2536 113),Z3773,Z6172⟩⟩,⟨⟨⟨(R u36 Z160 36),Z6712,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1493,(R u113 Z2953 113),Z4402⟩,⟨⟨Z586,Z6826,Z586,Z586⟩,(R Z1893 u38 38),Z3201,(R (R Z4880 u72 72) u120 120)⟩,⟨⟨Z922,Z7127,Z922,Z922⟩,Z2351,Z3488,(R Z5805 u38 38)⟩,⟨⟨Z1302,Z7350,Z1302,Z1302⟩,(R u113 Z2571 113),Z3854,Z6260⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6736,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u86 Z1535 86),(R u106 Z3010 106),(R Z4606 u38 38)⟩,⟨⟨Z691,(R Z6846 u98 98),Z691,Z691⟩,(R Z2027 u104 104),(R u127 Z3251 127),(R (R Z5025 u38 38) u76 76)⟩,⟨⟨Z1023,Z7187,Z1023,Z1023⟩,Z2398,Z3557,Z5871⟩,⟨⟨Z1325,(R Z7578 u98 98),Z1325,Z1325⟩,(R u113 Z2635 113),Z3959,Z6420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6448,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1334,(R Z7594 u98 98),Z1334,Z1334⟩,(R u36 Z2664 36),(R Z3994 u72 72)⟩,⟨⟨(R u86 Z281 86),Z6746,(R u86 Z281 86),(R u86 Z281 86)⟩,(R u96 Z1542 96),(R u63 Z3036 63),(R Z4620 u38 38)⟩,⟨⟨Z714,(R Z6875 u108 108),Z714,Z714⟩,(R u40 (R u36 Z2037 36) 40),(R u127 Z3258 127),(R Z5046 u76 76)⟩,⟨⟨(R u86 Z1058 86),(R Z7217 u98 98),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u127 (R u79 Z2437 79) 127),Z3575,Z5968⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6551 u98 98) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1392 u95 95),(R Z7679 u108 108),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u113 Z2744 113),(R (R Z4086 u38 38) u76 76)⟩,⟨⟨(R u1 Z421 1),Z6767,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u113 (R u65 Z1705 65) 113),Z3112,(R (R Z4747 u72 72) u76 76)⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z6943,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,(R (R u106 (R Z2186 u98 98) 106) u108 108),Z3322,(R (R Z5283 u38 38) u84 84)⟩,⟨⟨(R u86 Z1127 86),(R Z7255 u98 98),(R u86 Z1127 86),(R u86 Z1127 86)⟩,(R u49 Z2524 49),Z3666,Z6112⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6624,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1452,(R Z7745 u98 98),Z1452,Z1452⟩,(R u127 Z2849 127),(R (R Z4218 u38 38) u84 84)⟩,⟨⟨(R u15 Z524 15),Z6807,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u36 Z1828 36),(R u127 Z3166 127),(R (R Z4812 u72 72) u87 87)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7095,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u36 Z2260 36),Z3432,(R Z5557 u38 38)⟩,⟨⟨Z1291,Z7329,Z1291,Z1291⟩,(R u49 Z2543 49),Z3816,Z6200⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),Z6719,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,(R Z1499 u95 95),(R Z2986 u42 42),Z4454⟩,⟨⟨(R u15 Z634 15),(R Z6834 u108 108),(R u15 Z634 15),(R u15 Z634 15)⟩,Z1922,Z3224,(R (R Z4901 u72 72) u120 120)⟩,⟨⟨(R Z967 u84 84),(R Z7165 u108 108),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u106 Z2379 106),Z3517,(R (R Z5814 u38 38) u120 120)⟩,⟨⟨Z1307,Z7395,Z1307,Z1307⟩,(R u49 Z2597 49),Z3866,Z6288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6472,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1341,(R Z7625 u108 108),Z1341,Z1341⟩,(R (R Z2694 u100 100) u120 120),(R (R Z4016 u38 38) u72 72)⟩,⟨⟨(R u15 Z305 15),Z6751,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u63 (R u15 Z1573 15) 63),(R u127 Z3050 127),(R Z4682 u120 120)⟩,⟨⟨Z722,Z6881,Z722,Z722⟩,(R u40 (R u36 Z2049 36) 40),(R u63 Z3267 63),(R Z5053 u76 76)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z7228 u98 98),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,Z2454,Z3589,(R Z5992 u98 98)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6564 u98 98),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1402,(R (R Z7692 u98 98) u108 108),Z1402,Z1402⟩,(R Z2775 u22 22),(R Z4106 u76 76)⟩,⟨⟨(R u65 Z441 65),Z6775,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1814 u100 100),(R Z3120 u108 108),(R (R (R Z4769 u72 72) u84 84) u87 87)⟩,⟨⟨(R u15 Z763 15),Z6989,(R u15 Z763 15),(R u15 Z763 15)⟩,(R Z2236 u108 108),Z3327,(R Z5439 u87 87)⟩,⟨⟨Z1236,(R Z7286 u108 108),Z1236,Z1236⟩,(R u113 Z2528 113),Z3703,(R Z6132 u98 98)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6668,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1464,(R Z7763 u98 98),Z1464,Z1464⟩,Z2912,(R (R Z4242 u84 84) u120 120)⟩,⟨⟨(R u79 Z550 79),Z6815,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u36 Z1832 36),Z3186,(R Z4834 u72 72)⟩,⟨⟨Z878,Z7107,Z878,Z878⟩,Z2300,Z3452,(R Z5647 u120 120)⟩,⟨⟨Z1295,(R Z7333 u98 98),Z1295,Z1295⟩,(R u49 Z2547 49),Z3828,Z6228⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6725,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1510,(R Z2991 u42 42),Z4464⟩,⟨⟨(R u79 Z648 79),Z6838,(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z1972 u98 98) u104 104),Z3229,(R (R Z4923 u76 76) u84 84)⟩,⟨⟨Z978,Z7176,Z978,Z978⟩,(R u106 Z2385 106),Z3536,Z5859⟩,⟨⟨Z1317,(R Z7451 u98 98),Z1317,Z1317⟩,(R u113 Z2621 113),Z3880,Z6316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6496 u98 98),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1364,(R Z7638 u108 108),Z1364,Z1364⟩,(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u79 Z341 79),Z6755,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u96 (R u88 Z1649 88) 96),(R u127 Z3063 127),Z4714⟩,⟨⟨(R u15 Z735 15),Z6886,(R u15 Z735 15),(R u15 Z735 15)⟩,(R Z2108 u42 42),(R u127 Z3291 127),(R (R Z5070 u84 84) u120 120)⟩,⟨⟨(R u86 Z1112 86),Z7237,(R u86 Z1112 86),(R u86 Z1112 86)⟩,(R (R Z2502 u104 104) u108 108),Z3613,(R Z6012 u108 108)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6584 u108 108),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1409,(R Z7724 u108 108),Z1409,Z1409⟩,(R (R Z2779 u22 22) u38 38),(R Z4122 u84 84)⟩,⟨⟨Z471,Z6780,Z471,Z471⟩,(R u36 Z1820 36),(R u63 Z3127 63),(R (R Z4780 u72 72) u84 84)⟩,⟨⟨(R u79 Z788 79),(R Z6999 u98 98),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2241,Z3380,(R (R (R Z5478 u38 38) u87 87) u120 120)⟩,⟨⟨Z1260,Z7292,Z1260,Z1260⟩,(R u113 Z2532 113),Z3762,Z6156⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z6684 u108 108),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1479,(R Z7768 u98 98),Z1479,Z1479⟩,(R u113 Z2946 113),(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R u79 Z557 79),(R Z6819 u98 98),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u40 (R u36 Z1836 36) 40),Z3196,(R (R Z4872 u38 38) u72 72)⟩,⟨⟨(R Z889 u22 22),(R Z7118 u98 98),(R Z889 u22 22),(R Z889 u22 22)⟩,Z2343,Z3462,(R Z5792 u38 38)⟩,⟨⟨Z1299,Z7342,Z1299,Z1299⟩,(R u49 Z2551 49),Z3847,Z6248⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6730,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1530 96),(R u106 Z3003 106),(R Z4592 u38 38)⟩,⟨⟨Z688,(R (R Z6843 u98 98) u108 108),Z688,Z688⟩,(R u40 Z1978 40),(R u127 Z3248 127),(R (R Z4962 u76 76) u87 87)⟩,⟨⟨Z985,Z7184,Z985,Z985⟩,(R u106 Z2391 106),Z3542,(R Z5867 u120 120)⟩,⟨⟨Z1321,(R Z7568 u98 98),Z1321,Z1321⟩,(R u113 Z2632 113),Z3884,Z6408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6520,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1375,(R (R Z7647 u98 98) u108 108),Z1375,Z1375⟩,(R u49 Z2707 49),(R (R Z4054 u76 76) u84 84)⟩,⟨⟨(R Z374 u24 24),Z6762,(R Z374 u24 24),(R Z374 u24 24)⟩,(R u49 (R u1 Z1678 1) 49),Z3094,(R Z4726 u120 120)⟩,⟨⟨(R u79 Z747 79),Z6920,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u106 Z2172 106),(R u127 (R u96 Z3297 96) 127),(R Z5161 u38 38)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),Z7245,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,(R u49 Z2510 49),Z3637,Z6040⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6600,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1427 96),Z7731,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u63 Z2811 63),Z4174⟩,⟨⟨(R u106 Z504 106),Z6790,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u40 (R u36 Z1824 36) 40),(R u127 Z3153 127),(R (R (R Z4804 u38 38) u72 72) u87 87)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7041,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u36 Z2250 36),Z3415,(R Z5504 u87 87)⟩,⟨⟨Z1287,Z7304,Z1287,Z1287⟩,(R u113 Z2537 113),Z3774,Z6176⟩⟩,⟨⟨⟨(R u36 Z161 36),Z6713,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1494 u95 95),(R u113 Z2955 113),Z4406⟩,⟨⟨Z588,Z6827,Z588,Z588⟩,(R Z1894 u38 38),Z3210,(R (R Z4891 u72 72) u120 120)⟩,⟨⟨Z937,(R Z7134 u98 98),Z937,Z937⟩,Z2352,Z3491,(R Z5807 u38 38)⟩,⟨⟨Z1303,Z7351,Z1303,Z1303⟩,(R u113 Z2572 113),Z3858,Z6264⟩⟩,⟨⟨⟨Z244,Z6737,Z244,Z244⟩,(R u96 (R u86 Z1537 86) 96),Z3013,(R Z4608 u38 38)⟩,⟨⟨Z694,(R Z6847 u98 98),Z694,Z694⟩,(R Z2028 u104 104),(R u127 Z3253 127),(R (R (R Z5026 u38 38) u76 76) u120 120)⟩,⟨⟨Z1037,Z7191,Z1037,Z1037⟩,Z2401,Z3560,(R Z5872 u120 120)⟩,⟨⟨Z1328,(R Z7583 u108 108),Z1328,Z1328⟩,(R u113 Z2636 113),(R (R Z3974 u72 72) u76 76),Z6428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6452,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1336,(R Z7595 u98 98),Z1336,Z1336⟩,Z2665,(R Z3998 u72 72)⟩,⟨⟨Z282,Z6747,Z282,Z282⟩,(R u86 Z1544 86),(R u63 Z3037 63),Z4674⟩,⟨⟨Z715,(R Z6876 u108 108),Z715,Z715⟩,(R u40 Z2040 40),(R u127 (R Z3263 u95 95) 127),(R Z5049 u76 76)⟩,⟨⟨(R Z1075 u87 87),(R Z7222 u108 108),(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R u127 (R u79 Z2443 79) 127),Z3577,Z5985⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6552 u98 98) u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1393 u95 95),(R Z7681 u108 108),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u113 Z2745 113),(R (R Z4088 u38 38) u76 76)⟩,⟨⟨(R u1 Z424 1),Z6768,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1737 u38 38) u42 42),Z3115,(R (R (R Z4748 u72 72) u76 76) u120 120)⟩,⟨⟨(R u15 Z759 15),Z6968,(R u15 Z759 15),(R u15 Z759 15)⟩,(R (R u106 (R Z2188 u98 98) 106) u108 108),Z3324,(R Z5299 u84 84)⟩,⟨⟨(R Z1151 u24 24),(R Z7256 u98 98),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u113 Z2525 113),Z3668,Z6120⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6628,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1454,(R Z7746 u98 98),Z1454,Z1454⟩,(R (R Z2855 u87 87) u120 120),(R Z4230 u84 84)⟩,⟨⟨(R u15 Z529 15),(R Z6808 u98 98),(R u15 Z529 15),(R u15 Z529 15)⟩,(R u40 (R u36 Z1829 36) 40),Z3175,(R Z4822 u72 72)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7096,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2261,Z3434,(R Z5581 u120 120)⟩,⟨⟨Z1292,Z7330,Z1292,Z1292⟩,(R u49 Z2544 49),Z3817,Z6204⟩⟩,⟨⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),Z6720,(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,Z1500,(R Z2988 u42 42),Z4456⟩,⟨⟨(R u79 Z645 79),Z6835,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1923,Z3225,(R (R Z4902 u72 72) u120 120)⟩,⟨⟨Z972,(R Z7166 u108 108),Z972,Z972⟩,(R u106 Z2381 106),Z3521,(R Z5832 u120 120)⟩,⟨⟨Z1308,Z7396,Z1308,Z1308⟩,(R u49 Z2598 49),Z3874,Z6292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6476 u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1357,(R Z7626 u108 108),Z1357,Z1357⟩,(R (R Z2695 u84 84) u120 120),(R Z4026 u72 72)⟩,⟨⟨(R u15 Z308 15),Z6752,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u96 (R u88 Z1643 88) 96),(R u127 Z3051 127),Z4688⟩,⟨⟨Z723,Z6882,Z723,Z723⟩,(R u40 Z2050 40),(R u63 Z3269 63),(R (R Z5054 u76 76) u120 120)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z7233 u108 108),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,(R u40 Z2465 40),Z3591,Z5996⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6568 u98 98),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1403,(R Z7694 u98 98),Z1403,Z1403⟩,(R (R Z2776 u22 22) u38 38),(R Z4108 u76 76)⟩,⟨⟨(R u65 Z449 65),Z6776,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1815 u100 100),(R Z3121 u108 108),(R (R Z4770 u72 72) u84 84)⟩,⟨⟨(R u15 Z765 15),Z6990,(R u15 Z765 15),(R u15 Z765 15)⟩,(R Z2237 u108 108),Z3372,(R (R Z5440 u87 87) u120 120)⟩,⟨⟨Z1247,Z7287,Z1247,Z1247⟩,(R u113 Z2529 113),Z3756,Z6136⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1465,(R Z7764 u98 98),Z1465,Z1465⟩,(R u49 Z2920 49),(R Z4246 u84 84)⟩,⟨⟨(R u79 Z551 79),Z6816,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u36 Z1833 36),Z3188,(R (R Z4835 u72 72) u120 120)⟩,⟨⟨Z879,(R Z7108 u98 98),Z879,Z879⟩,Z2313,Z3454,(R Z5650 u120 120)⟩,⟨⟨Z1296,(R Z7338 u108 108),Z1296,Z1296⟩,(R u49 Z2548 49),Z3830,Z6232⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6727,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1519,Z2992,(R Z4478 u38 38)⟩,⟨⟨(R u79 Z660 79),(R Z6839 u98 98),(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R Z1973 u98 98) u104 104),(R u63 Z3234 63),(R (R (R Z4928 u38 38) u76 76) u84 84)⟩,⟨⟨Z979,Z7177,Z979,Z979⟩,(R u106 Z2386 106),Z3538,Z5862⟩,⟨⟨Z1318,Z7486,Z1318,Z1318⟩,(R u113 Z2622 113),Z3881,Z6320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1366,Z7640,Z1366,Z1366⟩,(R (R (R Z2699 u84 84) u100 100) u120 120),(R Z4042 u72 72)⟩,⟨⟨(R u79 Z344 79),(R Z6759 u108 108),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u96 (R u88 Z1650 88) 96),Z3071,Z4716⟩,⟨⟨(R u15 Z741 15),Z6888,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2135,(R u127 Z3293 127),(R Z5071 u84 84)⟩,⟨⟨(R u88 (R u86 Z1113 86) 88),(R Z7238 u98 98),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,(R Z2503 u108 108),Z3620,Z6016⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6588,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1410,(R Z7725 u108 108),Z1410,Z1410⟩,(R u86 Z2799 86),Z4138⟩,⟨⟨(R Z483 u42 42),Z6781,(R Z483 u42 42),(R Z483 u42 42)⟩,(R u36 Z1821 36),(R u63 Z3128 63),(R (R (R Z4781 u72 72) u84 84) u120 120)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z7000 u98 98),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,(R u36 Z2247 36),Z3392,(R Z5495 u87 87)⟩,⟨⟨Z1282,Z7294,Z1282,Z1282⟩,(R u113 Z2533 113),Z3763,Z6164⟩⟩,⟨⟨⟨Z158,(R Z6688 u108 108),Z158,Z158⟩,⟨Z1491,(R Z7788 u108 108),Z1491,Z1491⟩,(R u113 Z2947 113),Z4370⟩,⟨⟨(R Z562 u76 76),Z6820,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u40 (R u36 Z1837 36) 40),Z3197,(R (R (R Z4873 u38 38) u72 72) u120 120)⟩,⟨⟨(R Z914 u84 84),Z7119,(R Z914 u84 84),(R Z914 u84 84)⟩,Z2347,Z3463,(R (R Z5793 u38 38) u120 120)⟩,⟨⟨Z1300,(R Z7343 u98 98),Z1300,Z1300⟩,(R u113 Z2568 113),Z3848,Z6252⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6731,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u86 Z1531 86),(R u106 Z3005 106),(R Z4600 u38 38)⟩,⟨⟨Z689,(R Z6844 u98 98),Z689,Z689⟩,(R Z2024 u104 104),(R u127 Z3249 127),(R (R (R Z4963 u76 76) u87 87) u120 120)⟩,⟨⟨Z986,Z7185,Z986,Z986⟩,(R u106 Z2392 106),Z3543,(R Z5869 u120 120)⟩,⟨⟨Z1323,(R Z7573 u108 108),Z1323,Z1323⟩,(R u113 Z2633 113),Z3885,(R Z6412 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6536 u98 98),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1376,(R Z7649 u98 98),Z1376,Z1376⟩,(R u49 Z2719 49),(R Z4066 u76 76)⟩,⟨⟨Z406,Z6763,Z406,Z406⟩,(R u49 (R u1 Z1679 1) 49),Z3096,Z4731⟩,⟨⟨(R u79 Z750 79),Z6921,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u106 Z2181 106),(R u127 (R u96 Z3300 96) 127),(R Z5187 u120 120)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z7247,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,(R u49 Z2511 49),Z3639,Z6068⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6608,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1433 96),(R (R Z7736 u98 98) u108 108),(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u63 Z2815 63),(R Z4178 u120 120)⟩,⟨⟨(R Z506 u76 76),Z6791,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u40 (R u36 Z1825 36) 40),(R u127 Z3154 127),(R (R Z4809 u72 72) u87 87)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7042,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u36 Z2251 36),Z3417,(R Z5505 u87 87)⟩,⟨⟨Z1288,Z7320,Z1288,Z1288⟩,(R u113 Z2538 113),Z3792,Z6184⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z6714,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,(R Z1495 u95 95),(R u113 Z2956 113),(R Z4410 u120 120)⟩,⟨⟨Z590,Z6828,Z590,Z590⟩,(R Z1896 u38 38),Z3216,(R (R Z4895 u72 72) u120 120)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z7135 u98 98),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,Z2358,Z3493,(R (R Z5811 u38 38) u120 120)⟩,⟨⟨Z1304,(R Z7360 u98 98),Z1304,Z1304⟩,(R u113 Z2574 113),Z3860,Z6272⟩⟩,⟨⟨⟨Z247,(R Z6738 u98 98),Z247,Z247⟩,(R u96 Z1538 96),(R u63 Z3024 63),(R (R Z4612 u38 38) u120 120)⟩,⟨⟨Z695,(R Z6851 u108 108),Z695,Z695⟩,Z2029,(R u127 Z3254 127),(R (R Z5027 u38 38) u76 76)⟩,⟨⟨Z1038,Z7199,Z1038,Z1038⟩,(R u63 (R u15 Z2411 15) 63),Z3561,Z5886⟩,⟨⟨Z1329,Z7587,Z1329,Z1329⟩,Z2647,(R Z3978 u72 72),(R Z6432 u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14273 ok14273)
