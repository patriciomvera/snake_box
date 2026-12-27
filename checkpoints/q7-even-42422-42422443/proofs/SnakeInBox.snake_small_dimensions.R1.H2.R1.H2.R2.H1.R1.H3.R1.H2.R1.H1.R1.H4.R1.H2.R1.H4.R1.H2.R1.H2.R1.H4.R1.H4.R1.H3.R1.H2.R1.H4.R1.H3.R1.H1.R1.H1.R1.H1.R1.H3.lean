import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s26391 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 12953444497) (lf 1008892086491807772) (lf 12953444497) (lf 12953444497)) (node (lf 120960373522580) (lf 14967079004) (lf 120960373522580) (lf 120960373522580)) (node (lf 7986798647) (lf 1098976173398392882) (lf 7986798647) (lf 7986798647))) (node (node (lf 1138699) (lf 85771570872336) (lf 1138699) (lf 1138699)) (node (lf 1515577) (lf 9298086856935755857978) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726917660) (lf 882780301003620360) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2105595) (lf 16375513148) (lf 2105595) (lf 2105595))) (node (node (lf 1243022086335799300) (lf 98967723868206) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1663171) (lf 1004393985495842824) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 909834881834975244) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 120953527566424) (lf 3178773) (lf 3178773))) (node (node (lf 1826977) (lf 123159127523406) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 122610311200810) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 828753594659717158) (lf 7584211051) (lf 7584211051)) (lf 3293509))) (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 133602945179827) (lf 1008911876090232872) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804116164759) (lf 134155384815724) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445950943288) (lf 1044932977333436466) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9887797112474035109892) (lf 6641530507245635469328) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12886417590) (lf 7896134310629814681664) (lf 12886417590) (lf 12886417590)) (node (lf 14832738461) (lf 8560280116893024223240) (lf 14832738461) (lf 14832738461)) (node (lf 2105473) (lf 909834884116725828) (lf 2105473) (lf 2105473))) (node (node (lf 14429905047) (lf 113261777895476) (lf 14429905047) (lf 14429905047)) (node (lf 47834057990151) (lf 122605478772748) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 14764703756) (lf 15638257863) (lf 15638257863)) (lf 3309863)) (node (node (lf 6509830161) (lf 810733698323644444) (lf 6509830161) (lf 6509830161)) (node (lf 59929625468997) (lf 1004411580903374904) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129856946281) (lf 9002893904764476096550) (lf 62129856946281) (lf 62129856946281)) (lf 3408207))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 33538930286613) (lf 8265042160611307880494) (lf 33538930286613) (lf 33538930286613)) (node (lf 67626206978123) (lf 8559955857719852957704) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 9002902921859335503928) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706439) (lf 8265042144118633463824) (lf 13892706439) (lf 13892706439)) (node (lf 68723570860085) (lf 927851482454802504) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450695256) (lf 1044926379994693644) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17248821441) (lf 1098986069003436100) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698373275) (lf 109963645616186) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964805) (lf 122605479100436) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751488355205487820872) (lf 9932455956) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162419)) (node (node (lf 30239724216359) (lf 7527091322972686172188) (lf 30239724216359) (lf 30239724216359)) (node (lf 43435743043599) (lf 14965997628) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 101159096746026) (lf 16577896691) (lf 16577896691)) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 13087801408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1499191) (lf 837769594302578742) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 101164197019656) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 1098979471933669432) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570453523) (lf 10469965852) (lf 5570453523) (lf 5570453523)) (node (lf 1564847) (lf 981896877006602316) (lf 1564847) (lf 1564847)) (node (lf 942115) (lf 882806686598234124) (lf 942115) (lf 942115)) (node (lf 3178761) (lf 1098989367538319434) (lf 3178761) (lf 3178761))) (node (node (lf 120957017759898) (lf 112163608428616) (lf 120957017759898) (lf 120957017759898)) (node (lf 1044945627757707400) (lf 1004413778718703654) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8255266859) (lf 7453367392674450538516) (lf 8255266859) (lf 8255266859)) (lf 3391803)) (node (node (lf 1333096278779019272) (lf 7896107269240841109532) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 16309215443) (lf 1004418178912763974) (lf 16309215443) (lf 16309215443)) (node (lf 13724918087124272316468) (lf 884778) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3195235)))) (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (node (lf 131954281660560) (lf 1134992876326813724) (lf 131954281660560) (lf 131954281660560)) (node (lf 134155184144532) (lf 1826924) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577781975) (lf 882803390747803698) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033517067) (lf 100065222246416) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558569) (lf 9298167921729048674362) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103322218715) (lf 111059801817096) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105535) (lf 134148203937852) (lf 2105535) (lf 2105535))) (node (node (lf 99516339626117) (lf 112161863598126) (lf 99516339626117) (lf 99516339626117)) (node (lf 11953832472922519257092) (lf 105012487749640) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638241477) (lf 1044942872669356044) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 1099005860212736104) (lf 3326229) (lf 3326229))) (node (node (lf 1826971) (lf 131955757547606) (lf 1826971) (lf 1826971)) (node (lf 8634058124478226456770) (lf 122607492366386) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449927727) (lf 828753594928267302) (lf 7449927727) (lf 7449927727)) (lf 3227975))) (node (node (node (lf 873778601320824964) (lf 3187075) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 837769598330101906) (lf 918844280247222312) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1108007568553951382) (lf 828737101985054728) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955257345633878072) (lf 945857082320977976) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1140973575) (lf 9297861653864642740240) (lf 1140973575) (lf 1140973575)) (node (lf 94905178124558541550665770) (lf 9298122889031309770816) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 1098953083654602760) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 120959433146436) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 131953475846196) (lf 6107144219) (lf 6107144219)) (node (lf 118211393167559) (lf 14965768204) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 115454627168268) (lf 16577781959) (lf 16577781959)) (lf 3457321)) (node (node (lf 15100813469) (lf 918820090991149084) (lf 15100813469) (lf 15100813469)) (node (lf 12249124504285601153092) (lf 1004418177973239864) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1657386792662171752) (lf 909818391442309158) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3162451))) (node (node (node (lf 2617319431) (lf 900799095143686160) (lf 2617319431) (lf 2617319431)) (node (lf 11363716799950966136882) (lf 1008901982096457774) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 104576584825608357357895706) (lf 828737101985300488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 115461069619256) (lf 16846119099) (lf 16846119099))) (node (node (lf 1224988445433233416) (lf 95667980976156) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 68723839311901) (lf 8265123239698251857992) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450662432) (lf 101158828195852) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3195139) (lf 13288439878) (lf 3195139) (lf 3195139))) (node (node (lf 51129237020685) (lf 123157785346106) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166964745) (lf 9932890132) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404873) (lf 801722103438393364) (lf 132506789404873) (lf 132506789404873)) (lf 3309875)) (node (node (lf 88859811120682653817520134) (lf 8855274910680699322396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 999912930287337614) (lf 1004413780731969604) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 1044936275599491114) (lf 16577880275) (lf 16577880275)) (lf 3244381))) (node (node (node (lf 40133315338245) (lf 13690830915) (lf 40133315338245) (lf 40133315338245)) (node (lf 101717107957927) (lf 1135007169977974838) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817037) (lf 882780298319200264) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224719069) (lf 1044942872669356092) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161191059) (lf 12214255656) (lf 14161191059) (lf 14161191059)) (node (lf 96718788228421268288241696) (lf 1135019264605880396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990885) (lf 990893079265738764) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 14093746258) (lf 3293449) (lf 3293449))) (node (node (lf 270359) (lf 123158724870216) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 122606687289382) (lf 1663051) (lf 1663051)) (node (lf 137454927306954) (lf 909808495837659156) (lf 137454927306954) (lf 137454927306954)) (lf 3350935)) (node (node (lf 10994520702000933650442) (lf 900805695434719260) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8929206034056095482002) (lf 1099000917913403462) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576181) (lf 120953527566378) (lf 139104664576181) (lf 139104664576181)) (lf 3342691)))) (node (node (node (node (lf 286739) (lf 3178869) (lf 286739) (lf 286739)) (node (lf 32439150206995) (lf 837769590141796392) (lf 32439150206995) (lf 32439150206995)) (node (lf 65426915254343) (lf 1004423677276291154) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440393785) (lf 115460666966066) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15944059559947) (lf 112159850332176) (lf 15944059559947) (lf 15944059559947)) (node (lf 66524816023605) (lf 8855337980866691924032) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103053766861) (lf 120955406614536) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056383) (lf 127550597431356) (lf 2056383) (lf 2056383))) (node (node (lf 810733704834072708) (lf 123156980039726) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 13758963909) (lf 9127583752) (lf 13758963909) (lf 13758963909)) (node (lf 1876165) (lf 108858899480588) (lf 1876165) (lf 1876165)) (lf 3359007)) (node (node (lf 1564815) (lf 14630715482) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 1004418177570586674) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 828753598149492774) (lf 16175194319) (lf 16175194319)) (lf 3162443))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 1089973376620322962) (lf 927853678659469352) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 66526963769431) (lf 9126903816) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 1098979471933276216) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301723143) (lf 7084387473004291375120) (lf 5301723143) (lf 5301723143)) (node (lf 104466155454618) (lf 8855446067257749012544) (lf 104466155454618) (lf 104466155454618)) (node (lf 778319) (lf 9932275724) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 990899676335767620) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361555) (lf 105565330604086) (lf 10537361555) (lf 10537361555)) (node (lf 118210990497927) (lf 1826828) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 1044956066809085964) (lf 1908841) (lf 1908841)) (lf 3195179)) (node (node (lf 1008911880453062800) (lf 7527055294175667142684) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 120960038027460) (lf 105015709368376) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194345) (lf 127554489745446) (lf 16175194345) (lf 16175194345)) (lf 3293523))) (node (node (node (lf 10134560903) (lf 11677319203) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025331) (lf 7527136372163099492404) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733439131) (lf 74774038790152) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084797) (lf 12348915768) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 9731956873) (lf 105563585773596) (lf 9731956873) (lf 9731956873)) (node (lf 11658900736126696718364) (lf 9298167929425630068808) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1153045214564941984) (lf 7248101388) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3285391) (lf 127556905664586) (lf 3285391) (lf 3285391))) (node (node (lf 85837127537679366701088780) (lf 112163071557696) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729259970569) (lf 1004423673115541524) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461640) (lf 8117396136133673811988) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359031)) (node (node (lf 100067236438150) (lf 7527136358968959959068) (lf 100067236438150) (lf 100067236438150)) (node (lf 1728595) (lf 1004418178778546244) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 120952453562410) (lf 16309182643) (lf 16309182643)) (lf 3375457))) (node (node (node (lf 9740205152082650513412) (lf 14631329882) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 100617327796375) (lf 8855301948771138011194) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398229021) (lf 74772696760328) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105000128732) (lf 990900775847247932) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14161240211) (lf 13690830888) (lf 14161240211) (lf 14161240211)) (node (lf 17248559289) (lf 981902374564741206) (lf 17248559289) (lf 17248559289)) (node (lf 1892547) (lf 107756703416332) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 16375513176) (lf 3244301) (lf 3244301))) (node (node (lf 188431) (lf 113263388508236) (lf 188431) (lf 188431)) (node (lf 99740291179273090748661770) (lf 122607492284458) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722662989) (lf 9932996628) (lf 62129722662989) (lf 62129722662989)) (lf 3473729)) (node (node (lf 1433647) (lf 8265060165114212745244) (lf 1433647) (lf 1433647)) (node (lf 16443400389) (lf 1004423676739420234) (lf 16443400389) (lf 16443400389)) (node (lf 16980549813) (lf 828760191998033970) (lf 16980549813) (lf 16980549813)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3309941) (lf 1204357) (lf 1204357)) (node (lf 92487031301390908245950482) (lf 102262634922024) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103366625961301253300994070) (lf 14966161496) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528306077753) (lf 11946262578) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887580933094851559428) (lf 123154966773776) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11511308769138242388008) (lf 8265060184905422045248) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 15101304989) (lf 945830695786921992) (lf 15101304989) (lf 15101304989)) (node (lf 1958111) (lf 891820484265033796) (lf 1958111) (lf 1958111))) (node (node (lf 12282159251) (lf 100067638165556) (lf 12282159251) (lf 12282159251)) (node (lf 13758931077) (lf 1004423672310235144) (lf 13758931077) (lf 13758931077)) (node (lf 7047274535) (lf 111057922768908) (lf 7047274535) (lf 7047274535)) (lf 3522847)) (node (node (lf 2214830097) (lf 138553498501216) (lf 2214830097) (lf 2214830097)) (node (lf 42336231399437) (lf 1099000916571226162) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 1098969576328626214) (lf 16040911023) (lf 16040911023)) (lf 3375437))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 64325255864371) (lf 7527109347266800336942) (lf 64325255864371) (lf 64325255864371)) (node (lf 1549291054346977352) (lf 1098953083653816328) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16980599027) (lf 8560172056890246201400) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892722831) (lf 7527136352371890192400) (lf 13892722831) (lf 13892722831)) (node (lf 35738222026805) (lf 1135012667536113728) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827023) (lf 882796790993436684) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 8560280149878373056580) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627475) (lf 131953610063926) (lf 12550627475) (lf 12550627475)) (node (lf 8486430125394151096454) (lf 1004393986301149204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 134148204101644) (lf 66528037642313) (lf 66528037642313)) (lf 3326251)) (node (node (lf 1482885) (lf 8043591149838238384156) (lf 1482885) (lf 1482885)) (node (lf 120960038027460) (lf 122608834625596) (lf 120960038027460) (lf 120960038027460)) (node (lf 7852679251) (lf 1044926379995103270) (lf 7852679251) (lf 7852679251)) (lf 3211609))) (node (node (node (lf 13355835527) (lf 13087719478) (lf 13355835527) (lf 13355835527)) (node (lf 12416622741) (lf 9298077846437966217268) (lf 12416622741) (lf 12416622741)) (node (lf 120410684874907) (lf 8560090965708674318344) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 1098979471933505592) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (node (lf 516143) (lf 8043744298613848326220) (lf 516143) (lf 516143)) (node (lf 942181) (lf 97862440861708) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 111057922883658) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682645) (lf 123158187999296) (lf 121506840682645) (lf 121506840682645)) (node (lf 128106595147913) (lf 1004403883113906214) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 81369766526996) (lf 1925227) (lf 1925227)) (lf 3178809)) (node (node (lf 31338833174537) (lf 8265006121918684200988) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470404365078690807826) (lf 1099000917779185732) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727597867061) (lf 108858899480618) (lf 68727597867061) (lf 68727597867061)) (lf 3490145))) (node (node (node (lf 900799099506311300) (lf 900825483422728227) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076653869361651925158) (lf 9298059835337991585850) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 1098953083654209544) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 720956) (lf 1007735) (lf 1007735))) (node (node (lf 1243008891726479364) (lf 15033172008) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 614467) (lf 122609640030271) (lf 614467) (lf 614467)) (node (lf 1089999768121016514) (lf 120952453562380) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3375377) (lf 15570141288) (lf 3375377) (lf 3375377))) (node (node (lf 1319067) (lf 131955086458956) (lf 1319067) (lf 1319067)) (node (lf 113813212455051) (lf 122609103093802) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429788193594314408012) (lf 81371108933652) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3178821)) (node (node (lf 1071961176664227982) (lf 8043744272225569259548) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832672917) (lf 720959) (lf 14832672917) (lf 14832672917)) (node (lf 8121147507) (lf 11945869362) (lf 8121147507) (lf 8121147507)) (lf 3244397))))) (node (node (node (node (node (lf 90117) (lf 3375473) (lf 90117) (lf 90117)) (node (lf 1581201) (lf 9298167905236374257692) (lf 1581201) (lf 1581201)) (node (lf 134155184259220) (lf 15570108511) (lf 134155184259220) (lf 134155184259220)) (node (lf 7986667575) (lf 107764085456946) (lf 7986667575) (lf 7986667575))) (node (node (lf 2885787659) (lf 9664004112) (lf 2885787659) (lf 2885787659)) (node (lf 35737953558581) (lf 981886981401952314) (lf 35737953558581) (lf 35737953558581)) (node (lf 12839492374438441746460) (lf 108860778528776) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 2105591) (lf 115455969345596) (lf 2105591) (lf 2105591))) (node (node (lf 99516339626131) (lf 100067235512366) (lf 99516339626131) (lf 99516339626131)) (node (lf 1728707) (lf 1004400582565707784) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 13153894412) (lf 7315693637) (lf 7315693637)) (node (lf 3195157) (lf 134148204101720) (lf 3195157) (lf 3195157))) (node (node (lf 1269911) (lf 13825409102) (lf 1269911) (lf 1269911)) (node (lf 120410416439435) (lf 14966161450) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211047) (lf 11140415526) (lf 7584211047) (lf 7584211047)) (lf 3342661))) (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 102816485367955) (lf 1080969471201902632) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116066455) (lf 666607512983797768) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950812216) (lf 882806686598266936) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9887797112474236461060) (lf 6862891436130552741904) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12886417588) (lf 9298086860234290741312) (lf 12886417588) (lf 12886417588)) (node (lf 16980353181) (lf 990866692060708872) (lf 16980353181) (lf 16980353181)) (node (lf 8658067577) (lf 9002920942854914785348) (lf 8658067577) (lf 8658067577))) (node (node (lf 963870385950048390) (lf 117659824472116) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98531217821735768226848834) (lf 122606686879756) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257831) (lf 15570108428) (lf 15638257831) (lf 15638257831)) (lf 3326247)) (node (node (lf 6510092321) (lf 837755296490520604) (lf 6510092321) (lf 6510092321)) (node (lf 51132458639373) (lf 12819300408) (lf 51132458639373) (lf 51132458639373)) (node (lf 70926084186217) (lf 108862791794726) (lf 70926084186217) (lf 70926084186217)) (lf 3440975))) (node (node (node (lf 1613957) (lf 9663963152) (lf 1613957) (lf 1613957)) (node (lf 64325524332597) (lf 918829989548884014) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398212635) (lf 747672308961034248) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 111063023042616) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892968591) (lf 9298059812248247402512) (lf 13892968591) (lf 13892968591)) (node (lf 68723570860061) (lf 8043744296414825070664) (lf 68723570860061) (lf 68723570860061)) (node (lf 12986944728738600517664) (lf 91266713174028) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1157563658807279808) (lf 13288276038) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 8043618171440365453450) (lf 112162668904506) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259987013) (lf 1004410478975811604) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 6789203541226405904404) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195187)) (node (node (lf 56628003282983) (lf 819740902141902876) (lf 56628003282983) (lf 56628003282983)) (node (lf 12322920488879339945998) (lf 14966161468) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846332147) (lf 882806686598234154) (lf 16846332147) (lf 16846332147)) (lf 3473755))) (node (node (node (lf 1122313) (lf 13422362659) (lf 1122313) (lf 1122313)) (node (lf 31339772796967) (lf 8265006136212335362102) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 828737104132898824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 909834881834975292) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10134659219) (lf 138548935098396) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 9298140910026889052236) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 909828284765110284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 14093582418) (lf 3211529) (lf 3211529))) (node (node (lf 120956816408724) (lf 113263120072776) (lf 120956816408724) (lf 120956816408724)) (node (lf 1044945627757707400) (lf 12819152934) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7181262891) (lf 107762072190996) (lf 7181262891) (lf 7181262891)) (lf 3178813)) (node (node (lf 1333122668064743462) (lf 8043681221830785957916) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 14430134419) (lf 122608834773062) (lf 14430134419) (lf 14430134419)) (node (lf 13724936101522781798452) (lf 16375513130) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3228003)))) (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 1466419) (lf 900815587817930792) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 16375513183) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 108863597101106) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624270987) (lf 102264245534736) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023607) (lf 9298239979323086733370) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853197) (lf 909801898767892488) (lf 14832853197) (lf 14832853197)) (node (lf 2056439) (lf 1044956066809086012) (lf 2056439) (lf 2056439))) (node (node (lf 10537312389) (lf 113261375242286) (lf 10537312389) (lf 10537312389)) (node (lf 97926681079912863791333380) (lf 122604673794056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908965) (lf 107759387836428) (lf 1908965) (lf 1908965)) (lf 3391773)) (node (node (lf 1237135) (lf 14362280022) (lf 1237135) (lf 1237135)) (node (lf 8043708269824413548682) (lf 1004410480989077554) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 7231952430489609371686) (lf 7449731119) (lf 7449731119)) (lf 3260743))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 1089973376620331187) (lf 1080973869248479272) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1108007568553853078) (lf 74770817318920) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 101160975827000) (lf 2056315) (lf 2056315))) (node (node (lf 3154255887) (lf 900799095143464976) (lf 3154255887) (lf 3154255887)) (node (lf 94905178124558541550665754) (lf 8265123235300205346880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 828743699054886924) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 127556503011396) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644179) (lf 12080578612) (lf 3959644179) (lf 3959644179)) (node (lf 127007486189767) (lf 122608700391436) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781927) (lf 1044950569250865164) (lf 16577781927) (lf 16577781927)) (lf 3506473)) (node (node (lf 12953329809) (lf 1080949679992406044) (lf 12953329809) (lf 12953329809)) (node (lf 12249052438445024641036) (lf 105015709204536) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657395039200723052) (lf 115459861659686) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3195219))) (node (node (node (lf 4764803079) (lf 13087506460) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593337364) (lf 8043600170231632674868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825607806998102042) (lf 74770817564680) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9298289549712696230074) (lf 12348751928) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1224996691971784716) (lf 98966515908636) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 68723570810909) (lf 981894677983346760) (lf 68723570810909) (lf 68723570810909)) (node (lf 140752589668572) (lf 4026875916) (lf 140752589668572) (lf 140752589668572)) (node (lf 3219847) (lf 1044943972181147718) (lf 3219847) (lf 3219847))) (node (node (lf 51131384569877) (lf 12483231802) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259986953) (lf 14966489108) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 828743699323617300) (lf 132506789388489) (lf 132506789388489)) (lf 3326259)) (node (node (lf 100617059360903) (lf 837755300651417628) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998050958) (lf 13154902084) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 1098979471933243434) (lf 16577880243) (lf 16577880243)) (lf 3277149))) (node (node (node (lf 40134926016521) (lf 13691805772) (lf 40134926016521) (lf 40134926016521)) (node (lf 101717107957911) (lf 7379562422871689527354) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 891787497708158984) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975708) (lf 107759387836476) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12013723795) (lf 12482723880) (lf 12013723795) (lf 12013723795)) (node (lf 11806492703664705601568) (lf 963883578008715342) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876163) (lf 1044936275599491084) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 14764703832) (lf 3326217) (lf 3326217))) (node (node (lf 270351) (lf 131954818023496) (lf 270351) (lf 270351)) (node (lf 50033081294923) (lf 1004423674323501094) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930667) (lf 9932832788) (lf 68727060930667) (lf 68727060930667)) (lf 3375425)) (node (node (lf 10994736874783047434250) (lf 9298059818845317169180) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14832787653) (lf 13556768842) (lf 14832787653) (lf 14832787653)) (node (lf 16443662517) (lf 127550597431338) (lf 16443662517) (lf 16443662517)) (lf 3178857)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195253) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 63225878437907) (lf 864793387331960872) (lf 63225878437907) (lf 63225878437907)) (node (lf 48934106488855) (lf 122609640243282) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440295513) (lf 11946098738) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 15944059559941) (lf 113259361976336) (lf 15944059559941) (lf 15944059559941)) (node (lf 66524279119913) (lf 900825486644019264) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733389981) (lf 127552476479496) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023663) (lf 1099005860212703292) (lf 2023663) (lf 2023663))) (node (node (lf 1237015) (lf 131953073193006) (lf 1237015) (lf 1237015)) (node (lf 112713432342661) (lf 14966390792) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 1098987168514752524) (lf 1892455) (lf 1892455)) (lf 3408159)) (node (node (lf 1826959) (lf 138553095848026) (lf 1826959) (lf 1826959)) (node (lf 1679437) (lf 122607492595762) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 11140562982) (lf 16040943823) (lf 16040943823)) (lf 3260747))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 1482805) (lf 1080976068271767592) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 990866690986311688) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615675) (lf 7453367412465659838520) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301985295) (lf 7379535378184181071888) (lf 5301985295) (lf 5301985295)) (node (lf 137451705688242) (lf 9298167925027583557696) (lf 137451705688242) (lf 137451705688242)) (node (lf 1843423) (lf 81369766199308) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 1044942872669519940) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361547) (lf 109963377180726) (lf 10537361547) (lf 10537361547)) (node (lf 127008023109831) (lf 122609640030220) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 120953527566348) (lf 66528037642343) (lf 66528037642343)) (lf 3244331)) (node (node (lf 319523) (lf 7379508363183486566428) (lf 319523) (lf 319523)) (node (lf 120960038027460) (lf 122607895412792) (lf 120960038027460) (lf 120960038027460)) (node (lf 17248952553) (lf 11140956198) (lf 17248952553) (lf 17248952553)) (lf 3342675))) (node (node (node (lf 11208302727) (lf 11677491246) (lf 11208302727) (lf 11208302727)) (node (lf 12148170901) (lf 9298059832039456702516) (lf 12148170901) (lf 12148170901)) (node (lf 138003542139083) (lf 1098953083654062088) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732019293) (lf 134152767569976) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10805715081) (lf 109961632350236) (lf 10805715081) (lf 10805715081)) (node (lf 532543) (lf 1135017065582624840) (lf 532543) (lf 532543)) (node (lf 140752589668512) (lf 134148203560972) (lf 140752589668512) (lf 140752589668512)) (node (lf 3293443) (lf 13556875338) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280084) (lf 113262583201856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57730333745161) (lf 122605479493652) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108541542600) (lf 828743702544842772) (lf 128108541542600) (lf 128108541542600)) (lf 3408183)) (node (node (lf 126456052433063) (lf 7600923335263932383260) (lf 126456052433063) (lf 126456052433063)) (node (lf 50033618214931) (lf 122608700555332) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 13153894442) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3408225))) (node (node (node (lf 110510650499207) (lf 15033983072) (lf 110510650499207) (lf 110510650499207)) (node (lf 135801968418983) (lf 864793391090106426) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 990866690986704904) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754468896988) (lf 111056580591676) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 14161436819) (lf 13825065000) (lf 14161436819) (lf 14161436819)) (node (lf 1153027620231119008) (lf 1008926171352268890) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990891) (lf 111055640952844) (lf 1990891) (lf 1990891)) (node (lf 3260685) (lf 127558113624156) (lf 3260685) (lf 3260685))) (node (node (lf 516111) (lf 117661435084876) (lf 516111) (lf 516111)) (node (lf 99740291233316286277107722) (lf 105015708942378) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930637) (lf 134150351650836) (lf 68727060930637) (lf 68727060930637)) (lf 3506497)) (node (node (lf 11142328850567594852366) (lf 8855355975473992138780) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14161584277) (lf 1099000918181838922) (lf 14161584277) (lf 14161584277)) (node (lf 16443547829) (lf 101167015591986) (lf 16443547829) (lf 16443547829)) (lf 3342697)))) (node (node (node (node (lf 1597573) (lf 3342709) (lf 1597573) (lf 1597573)) (node (lf 92487031319405306755432466) (lf 1135009369000722472) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215151126) (lf 134155384815704) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305946681) (lf 134152364916786) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 81000833945388945089052676) (lf 131951059927056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106115288719541) (lf 8855355995265201438784) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709890863261) (lf 1044909887320686600) (lf 123709890863261) (lf 123709890863261)) (node (lf 1958079) (lf 891820485607211076) (lf 1958079) (lf 1958079))) (node (node (lf 14429642899) (lf 105565196386356) (lf 14429642899) (lf 14429642899)) (node (lf 8412634141899923931268) (lf 105012488142856) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 1098989367538040844) (lf 6912794663) (lf 6912794663)) (lf 3162407)) (node (node (lf 4362346525) (lf 16107110512) (lf 4362346525) (lf 4362346525)) (node (lf 59929625469003) (lf 105015708975160) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040714415) (lf 7453367402570055188518) (lf 16040714415) (lf 16040714415)) (lf 3391821))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 33538661834773) (lf 7896071250339426730030) (lf 33538661834773) (lf 33538661834773)) (node (lf 1549304248486510664) (lf 666607515668217864) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16980599019) (lf 882806689282687032) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222795) (lf 8265006115321614434320) (lf 11745222795) (lf 11745222795)) (node (lf 35738222026781) (lf 8855355999663247949896) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 909818389160312844) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 990899677409542212) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698111123) (lf 12214796342) (lf 14698111123) (lf 14698111123)) (node (lf 8486466154191170060422) (lf 122605478952980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 91269397528596) (lf 66528037642281) (lf 66528037642281)) (lf 3359023)) (node (node (lf 1876149) (lf 8264952078723155656732) (lf 1876149) (lf 1876149)) (node (lf 14765629636) (lf 122609103093820) (lf 14765629636) (lf 14765629636)) (node (lf 7852679219) (lf 91266713583654) (lf 7852679219) (lf 7852679219)) (lf 3277145))) (node (node (node (lf 11208417415) (lf 13087752250) (lf 11208417415) (lf 11208417415)) (node (lf 16443187381) (lf 8265123228703135580212) (lf 16443187381) (lf 16443187381)) (node (lf 138003407790235) (lf 801715507710803976) (lf 138003407790235) (lf 138003407790235)) (node (lf 68726792364093) (lf 990893080339775544) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422724115) (lf 119857237147676) (lf 3422724115) (lf 3422724115)) (node (lf 1581247) (lf 8265105227498765598796) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 97863783038988) (lf 876647) (lf 876647)) (node (lf 3416479) (lf 1098989367538155594) (lf 3416479) (lf 3416479))) (node (node (lf 87971467575444) (lf 131954281152576) (lf 87971467575444) (lf 87971467575444)) (node (lf 128106595131529) (lf 122606687060006) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742795) (lf 990873288056471572) (lf 7315742795) (lf 7315742795)) (lf 3211577)) (node (node (lf 57728185999399) (lf 8855301932278463594524) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512451469747699730) (lf 1004413780866187334) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250681444) (lf 720938) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3514795))) (node (node (node (lf 109960357789828) (lf 1008923977362178134) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925142) (lf 8265060181606887161914) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718491165) (lf 7453367386077380771848) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007727) (lf 14764703804) (lf 1007727) (lf 1007727))) (node (node (lf 1243022086335799314) (lf 16107044904) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 680003) (lf 14965997631) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 127550328635404) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 134155988795496) (lf 3457297) (lf 3457297))) (node (node (lf 1319063) (lf 13691191372) (lf 1319063) (lf 1319063)) (node (lf 129207314784459) (lf 1826858) (lf 129207314784459) (lf 129207314784459)) (node (lf 13429788191944845590604) (lf 1098959680724205588) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3195205)) (node (node (lf 1581231) (lf 8265105201110486532124) (lf 1581231) (lf 1581231)) (node (lf 16443482261) (lf 778328) (lf 16443482261) (lf 16443482261)) (node (lf 8121147479) (lf 97862440943666) (lf 8121147479) (lf 8121147479)) (lf 3260781))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 1974465) (lf 1080949680529866780) (lf 1974465) (lf 1974465)) (node (lf 134154513055892) (lf 15571083368) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577880279) (lf 7748515314347014651954) (lf 16577880279) (lf 16577880279))) (node (node (lf 5033271307) (lf 95667175669776) (lf 5033271307) (lf 5033271307)) (node (lf 31339772813353) (lf 9298140900131284402234) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305051) (lf 891787498916200456) (lf 15101305051) (lf 15101305051)) (node (lf 2105583) (lf 120952453791804) (lf 2105583) (lf 2105583))) (node (node (lf 10537312403) (lf 105564793733166) (lf 10537312403) (lf 10537312403)) (node (lf 1613893) (lf 860288693024784392) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 107758045659148) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 1044956067077619804) (lf 3277077) (lf 3277077))) (node (node (lf 1269903) (lf 119861129461846) (lf 1269903) (lf 1269903)) (node (lf 129206509461643) (lf 134155384815658) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211023) (lf 1098969576328478758) (lf 7584211023) (lf 7584211023)) (lf 3162439))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 133603213615283) (lf 105561169854504) (lf 133603213615283) (lf 133603213615283)) (node (lf 1108007568553951430) (lf 747672307484426248) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643491687329514818043960) (lf 891813885987225656) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1171471) (lf 7084252365015470014480) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 8043744292016778559552) (lf 1531963) (lf 1531963)) (node (lf 139103053652125) (lf 1044909887589253128) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658067569) (lf 115461874925636) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 119858847760436) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 122607492284428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 884748) (lf 16040911047) (lf 16040911047)) (lf 3375401)) (node (node (lf 10805813393) (lf 864776894657396764) (lf 10805813393) (lf 10805813393)) (node (lf 59928551661581) (lf 12348809272) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132323242088) (lf 111061815083046) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3457359))) (node (node (node (lf 1105927) (lf 9664225296) (lf 1105927) (lf 1105927)) (node (lf 64325255864341) (lf 9298077843139431333934) (lf 64325255864341) (lf 64325255864341)) (node (lf 104575551798932480008470554) (lf 91268592222216) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 909828285704781880) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187857) (lf 8855355968876922372112) (lf 1187857) (lf 1187857)) (node (lf 35738221977629) (lf 8265105225299742343240) (lf 35738221977629) (lf 35738221977629)) (node (lf 106390194929471084095537184) (lf 1098969576328445964) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3162371) (lf 120959567364166) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 117660227125306) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 1004411578487455764) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 801722101559345172) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227955)) (node (node (lf 56628540137479) (lf 7379535384781250838556) (lf 56628540137479) (lf 56628540137479)) (node (lf 12322920488879339913230) (lf 134155384815676) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662547) (lf 12348489770) (lf 16443662547) (lf 16443662547)) (lf 3490139))) (node (node (node (lf 22541129293831) (lf 13423370312) (lf 22541129293831) (lf 22541129293831)) (node (lf 93696104730989123407855638) (lf 9298023804341949300790) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 8560117987306438590472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 13153894460) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10403094675) (lf 11677319208) (lf 10403094675) (lf 10403094675)) (node (lf 11806208975238779568160) (lf 1008918474770874444) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892581) (lf 12348489740) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 120960372670546) (lf 3227913) (lf 3227913))) (node (node (lf 120957017759892) (lf 117661166649416) (lf 120957017759892) (lf 120957017759892)) (node (lf 127556839325832) (lf 14966636582) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943819) (lf 882786898073387028) (lf 16040943819) (lf 16040943819)) (lf 3277117)) (node (node (lf 10920940896786378440712) (lf 8265042150715703230492) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16309248211) (lf 1004423676470984774) (lf 16309248211) (lf 16309248211)) (node (lf 13724936103172250566708) (lf 115455969345578) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3260771)))) (node (node (node (node (lf 155655) (lf 3506545) (lf 155655) (lf 155655)) (node (lf 32439284441139) (lf 864790088797028392) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587207) (lf 16376389748) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 111062620389426) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624369291) (lf 105562780467216) (lf 13624369291) (lf 13624369291)) (node (lf 66524279136297) (lf 1135009369001230394) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353243) (lf 115457848393736) (lf 16980353243) (lf 16980353243)) (node (lf 2056431) (lf 120953527566396) (lf 2056431) (lf 2056431))) (node (node (lf 12147990677) (lf 117659421818926) (lf 12147990677) (lf 12147990677)) (node (lf 11953940559313576148996) (lf 1004410478170505224) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 1098986069003108364) (lf 16443547845) (lf 16443547845)) (lf 3490077)) (node (node (lf 1564823) (lf 138552827412566) (lf 1564823) (lf 1564823)) (node (lf 8634004080183119200394) (lf 1004411580500721714) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194347) (lf 101166210285606) (lf 16175194347) (lf 16175194347)) (lf 3293511))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 1089971177462849682) (lf 109959216431144) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9076798001593970114710) (lf 882780298318807048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 990893079265771576) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301739535) (lf 918813493921382416) (lf 5301739535) (lf 5301739535)) (node (lf 94905178124558541550600218) (lf 981890279936835648) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 882786895388639244) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 13154222148) (lf 8658034785) (lf 8658034785))) (node (node (lf 3959644171) (lf 138550545711156) (lf 3959644171) (lf 3959644171)) (node (lf 113812943986823) (lf 122608834625548) (lf 113812943986823) (lf 113812943986823)) (node (lf 15503777959) (lf 120952453791756) (lf 15503777959) (lf 15503777959)) (lf 3522857)) (node (node (lf 15100813457) (lf 85769960357916) (lf 15100813457) (lf 15100813457)) (node (lf 12249124496039062568972) (lf 122607895248952) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657395039200723048) (lf 11140792358) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3227987))) (node (node (node (lf 4765048839) (lf 327715) (lf 4765048839) (lf 4765048839)) (node (lf 12416622771) (lf 7379535397975390371892) (lf 12416622771) (lf 12416622771)) (node (lf 121510733439179) (lf 9127149576) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 120958627840056) (lf 2072701) (lf 2072701))) (node (node (lf 1224996691971784712) (lf 100066027552796) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11658900736126696767540) (lf 9298140907827865796680) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 123709958095008) (lf 107756703268876) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227907) (lf 108858899628102) (lf 3227907) (lf 3227907))) (node (node (lf 51131384569869) (lf 138550948364346) (lf 51131384569869) (lf 51131384569869)) (node (lf 57730333745221) (lf 1004418175557320724) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461640) (lf 7231952420594004721684) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375413)) (node (node (lf 127005875364007) (lf 9297996768450533867548) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998018190) (lf 13154115652) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 111055640952874) (lf 16846315731) (lf 16846315731)) (lf 3293533))) (node (node (node (lf 9740205138888510980100) (lf 13826023502) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135802102669491) (lf 7600923351756606799930) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 9127297032) (lf 53332555816989) (lf 53332555816989)) (node (lf 140754468946164) (lf 909835981346619452) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14161207443) (lf 12885426216) (lf 14161207443) (lf 14161207443)) (node (lf 11806492703664705568800) (lf 1008919574282502222) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925351) (lf 101162317971468) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 15570108504) (lf 3178765) (lf 3178765))) (node (node (lf 221207) (lf 13422755912) (lf 221207) (lf 221207)) (node (lf 58829979639883) (lf 122606687453222) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722712141) (lf 120956211920916) (lf 62129722712141) (lf 62129722712141)) (lf 3408193)) (node (node (lf 10994736881380117200906) (lf 7896125283639350624284) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16443482323) (lf 14966931530) (lf 16443482323) (lf 16443482323)) (node (lf 16980549861) (lf 1099005860212703274) (lf 16980549861) (lf 16980549861)) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3228021) (lf 1106053) (lf 1106053)) (node (lf 92484965266054652776169490) (lf 900822184887795752) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 47834326425623) (lf 1099000918718709842) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926621122617) (lf 120958225186866) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 42332338626565) (lf 117657408552976) (lf 42332338626565) (lf 42332338626565)) (node (lf 66524816023593) (lf 9298059838636526469184) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305037) (lf 9127690248) (lf 15101305037) (lf 15101305037)) (node (lf 2023647) (lf 134148204101692) (lf 2023647) (lf 2023647))) (node (node (lf 3691175955) (lf 11677925422) (lf 3691175955) (lf 3691175955)) (node (lf 15369576645) (lf 1004418174752014344) (lf 15369576645) (lf 15369576645)) (node (lf 7986815079) (lf 13556596748) (lf 7986815079) (lf 7986815079)) (lf 3473695)) (node (node (lf 8191210140627507527822) (lf 131956428636256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458688581) (lf 1004423675128807474) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943791) (lf 91265371176998) (lf 16040943791) (lf 16040943791)) (lf 3293515))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 33538930286643) (lf 112158239719464) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769417) (lf 1044909887320064008) (lf 66526963769417) (lf 66526963769417)) (node (lf 8255332411) (lf 107764488110136) (lf 8255332411) (lf 8255332411))) (node (node (lf 9731956875) (lf 9297996761853464100880) (lf 9731956875) (lf 9731956875)) (node (lf 1126004372998078618) (lf 1080969471739166784) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827035) (lf 81371108376588) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 107759388000324) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550643867) (lf 112162400469046) (lf 12550643867) (lf 12550643867)) (node (lf 8486466157489772093634) (lf 14965997580) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129454243881) (lf 127550597431308) (lf 62129454243881) (lf 62129454243881)) (lf 3260715)) (node (node (lf 352291) (lf 7527082315773431414812) (lf 352291) (lf 352291)) (node (lf 13758972100) (lf 1099000916973879352) (lf 13758972100) (lf 13758972100)) (node (lf 140753663541480) (lf 134151559610406) (lf 140753663541480) (lf 140753663541480)) (lf 3424599))) (node (node (node (lf 13355786375) (lf 13087653934) (lf 13355786375) (lf 13355786375)) (node (lf 16443154611) (lf 8043699249423435006004) (lf 16443154611) (lf 16443154611)) (node (lf 121510733373595) (lf 801715504489578504) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366109) (lf 1044936275599753272) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87970662170760) (lf 112160655638556) (lf 87970662170760) (lf 87970662170760)) (node (lf 516155) (lf 8855365009061525962828) (lf 516155) (lf 516155)) (node (lf 843877) (lf 882803388063301644) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 134153975529546) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280076) (lf 117660629778496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128106595147973) (lf 1099000914557960212) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957033582792) (lf 9002839851673342902292) (lf 131957033582792) (lf 131957033582792)) (lf 3424567)) (node (node (lf 126455515504774) (lf 7896071240443822080028) (lf 126455515504774) (lf 126455515504774)) (node (lf 63227757748243) (lf 1004423676336767044) (lf 63227757748243) (lf 63227757748243)) (node (lf 2007157) (lf 107758045659178) (lf 2007157) (lf 2007157)) (lf 3440993))) (node (node (node (lf 110510650499205) (lf 1597560) (lf 110510650499205) (lf 110510650499205)) (node (lf 135801968418967) (lf 8043681238323460374586) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057741) (lf 1044909887320457224) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056887) (lf 111057922768956) (lf 1056887) (lf 1056887))) (node (node (lf 7748434236364146507923) (lf 14362001448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 565315) (lf 1135030259722158176) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 491532) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 14764834908) (lf 3293453) (lf 3293453))) (node (node (lf 778255) (lf 119860458373196) (lf 778255) (lf 778255)) (node (lf 120410416455883) (lf 14965768234) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788193594314408036) (lf 990873288056700948) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522881)) (node (node (lf 11142328850567594819598) (lf 918820093944234012) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443400341) (lf 14093639762) (lf 16443400341) (lf 16443400341)) (node (lf 1135041812513980596) (lf 828760193877082162) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3178861)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 102816619602099) (lf 900825483422728232) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215052822) (lf 122610311331932) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66527500640313) (lf 97863783350322) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9887797105876965343236) (lf 9664659472) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105565532897460) (lf 918839885153534016) (lf 105565532897460) (lf 105565532897460)) (node (lf 139103322218653) (lf 74774039166984) (lf 139103322218653) (lf 139103322218653)) (node (lf 1827007) (lf 111063828348996) (lf 1827007) (lf 1827007))) (node (node (lf 12282159239) (lf 109963242962996) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 1098983321566609416) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 14093533196) (lf 16040927463) (lf 16040927463)) (lf 3211559)) (node (node (lf 6509830173) (lf 138554572243056) (lf 6509830173) (lf 6509830173)) (node (lf 51132458688525) (lf 122607895019576) (lf 51132458688525) (lf 51132458688525)) (node (lf 8855513644349823500462) (lf 107763280150566) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457357))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 64325524299827) (lf 8265006131814288850990) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 81372987424776) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 9002893914660080746552) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706443) (lf 864770301345923088) (lf 13892706443) (lf 13892706443)) (node (lf 68723839311931) (lf 918844283200045128) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313305) (lf 11140382732) (lf 70925010313305) (lf 70925010313305)) (node (lf 17248952545) (lf 1044942872938086468) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550627467) (lf 138550679928886) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 1004400583371014164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129453998121) (lf 747678907909849108) (lf 62129453998121) (lf 62129453998121)) (lf 3506479)) (node (node (lf 15302295684) (lf 8855247889082935050268) (lf 15302295684) (lf 15302295684)) (node (lf 1695823) (lf 778300) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 1098969576328855590) (lf 7986896947) (lf 7986896947)) (lf 3293529))) (node (node (node (lf 13355901063) (lf 12885426211) (lf 13355901063) (lf 13355901063)) (node (lf 16443154581) (lf 9298167918430513791028) (lf 16443154581) (lf 16443154581)) (node (lf 9224371956933029675210) (lf 828737102253850632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 9003002001051137835064) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5570207763) (lf 123155772080156) (lf 5570207763) (lf 5570207763)) (node (lf 1564859) (lf 963882478497087564) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 1098976173398310924) (lf 942183) (lf 942183)) (node (lf 3482023) (lf 990902975944425546) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084564) (lf 12885884992) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127556839325892) (lf 1004410480183771174) (lf 127556839325892) (lf 127556839325892)) (node (lf 7315742763) (lf 81371108704276) (lf 7315742763) (lf 7315742763)) (lf 3326265)) (node (node (lf 57727112241161) (lf 864776898415689756) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470512453668770955282) (lf 13288333382) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 112434676557187077582389300) (lf 14764703786) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3539297))) (node (node (node (lf 109960827576454) (lf 123158389522528) (lf 109960827576454) (lf 109960827576454)) (node (lf 9076653869361651826838) (lf 8855355991966666555450) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441861196) (lf 107761266884616) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 974959) (lf 15570108476) (lf 974959) (lf 974959))) (node (node (lf 1243022085866012676) (lf 983080) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1614019) (lf 122604673400840) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 7248248844) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 16375513196) (lf 3490065) (lf 3490065))) (node (node (lf 1319055) (lf 138552156323916) (lf 1319055) (lf 1319055)) (node (lf 120410282221707) (lf 122609640030250) (lf 120410282221707) (lf 120410282221707)) (node (lf 13429788193594314358860) (lf 990873289130475540) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3227973)) (node (node (lf 1433745) (lf 981870488727535644) (lf 1433745) (lf 1433745)) (node (lf 16443285653) (lf 1826904) (lf 16443285653) (lf 16443285653)) (node (lf 8121147447) (lf 990889780730888242) (lf 8121147447) (lf 8121147447)) (lf 3309933))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (node (lf 1974417) (lf 9298239962830412316700) (lf 1974417) (lf 1974417)) (node (lf 1098999269451923604) (lf 884831) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577880247) (lf 882803389405626418) (lf 16577880247) (lf 16577880247))) (node (node (lf 2885902347) (lf 98965710602256) (lf 2885902347) (lf 2885902347)) (node (lf 66524279136309) (lf 1008908579166224442) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890977997) (lf 891787500258377736) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105567) (lf 7248478268) (lf 2105567) (lf 2105567))) (node (node (lf 12147925139) (lf 109962840309806) (lf 12147925139) (lf 12147925139)) (node (lf 11953940561512800755778) (lf 1004403881100640264) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443580645) (lf 990899676335603724) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 1098999263142969436) (lf 3293461) (lf 3293461))) (node (node (lf 1564827) (lf 123159664394326) (lf 1564827) (lf 1564827)) (node (lf 129207314768011) (lf 1004403883919212594) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584210991) (lf 97867675353126) (lf 7584210991) (lf 7584210991)) (lf 3211591))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 133603213598867) (lf 1135012667535654952) (lf 133603213598867) (lf 133603213598867)) (node (lf 999917328870719638) (lf 74769609359368) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445145505848) (lf 12348522552) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1140973579) (lf 7379400270195359711248) (lf 1140973579) (lf 1140973579)) (node (lf 33539064487979) (lf 8265105220901695832128) (lf 33539064487979) (lf 33539064487979)) (node (lf 9298167940976811278492) (lf 9003056017858387312648) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658067553) (lf 13154058308) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959660571) (lf 123157382692916) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821732469624815622) (lf 105015708942348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 16375513100) (lf 16040911015) (lf 16040911015)) (lf 3424553)) (node (node (lf 12953329821) (lf 900805692213231644) (lf 12953329821) (lf 12953329821)) (node (lf 59929625468941) (lf 14966784056) (lf 59929625468941) (lf 59929625468941)) (node (lf 13577380161132323242088) (lf 909818390100131878) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490127))) (node (node (node (lf 1543577607) (lf 900799095143424016) (lf 1543577607) (lf 1543577607)) (node (lf 64325524299797) (lf 927837188803641390) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961242) (lf 747672310840082440) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 909828287046959160) (lf 16846250171) (lf 16846250171))) (node (node (lf 9346855575561) (lf 10469310492) (lf 9346855575561) (lf 9346855575561)) (node (lf 68723839311925) (lf 963880279473832008) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976450695200) (lf 97859890659340) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3187075) (lf 127556637229126) (lf 3187075) (lf 3187075))) (node (node (lf 33537050976269) (lf 119859250413626) (lf 33537050976269) (lf 33537050976269)) (node (lf 57730333745223) (lf 1004413777510744084) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205353373736) (lf 97866467393556) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3277107)) (node (node (lf 88859811084653856798556166) (lf 8264979100320919928860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998051014) (lf 1004411581708681284) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 101160975794218) (lf 16443662515) (lf 16443662515)) (lf 3178845))) (node (node (node (lf 22541129293829) (lf 13690830883) (lf 22541129293829) (lf 22541129293829)) (node (lf 93696104730989123407757334) (lf 918834387595395126) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 828737105475076104) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 107758045659196) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013707411) (lf 12080021544) (lf 12013707411) (lf 12013707411)) (node (lf 11806492703664705601592) (lf 1080976068808933452) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925349) (lf 101160975794188) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 127557442535506) (lf 3260681) (lf 3260681))) (node (node (lf 270363) (lf 119860189937736) (lf 270363) (lf 270363)) (node (lf 127556839309448) (lf 1004418176765280294) (lf 127556839309448) (lf 127556839309448)) (node (lf 16846250187) (lf 909808494495481876) (lf 16846250187) (lf 16846250187)) (lf 3309885)) (node (node (lf 1333122668064743432) (lf 8855337961075482624028) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 16309182611) (lf 122608834936902) (lf 16309182611) (lf 16309182611)) (node (lf 16980549875) (lf 7248478250) (lf 16980549875) (lf 16980549875)) (lf 3309923)))) (node (node (node (node (lf 155659) (lf 3539313) (lf 155659) (lf 155659)) (node (lf 30240126951443) (lf 918833285130780712) (lf 30240126951443) (lf 30240126951443)) (node (lf 48934106587159) (lf 122609640079442) (lf 48934106587159) (lf 48934106587159)) (node (lf 1112522164304265398) (lf 909824987169898546) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 111061010333835) (lf 109960827043856) (lf 111061010333835) (lf 111061010333835)) (node (lf 35737953542185) (lf 8265042170506912530496) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832853149) (lf 9127526408) (lf 14832853149) (lf 14832853149)) (node (lf 2056415) (lf 1098999263142838332) (lf 2056415) (lf 2056415))) (node (node (lf 12147925125) (lf 119858445107246) (lf 12147925125) (lf 12147925125)) (node (lf 11953940561512599404548) (lf 1004411577682149384) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 2007269) (lf 13288128524) (lf 2007269) (lf 2007269)) (lf 3522845)) (node (node (lf 1826967) (lf 123159932829786) (lf 1826967) (lf 1826967)) (node (lf 8634058123378647646346) (lf 14966734898) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194343) (lf 828753596807315494) (lf 16175194343) (lf 16175194343)) (lf 3342663))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 1089973376486105234) (lf 1135017065582231592) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 53332287348809) (lf 909801896485683208) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389615723) (lf 101162318004280) (lf 8389615723) (lf 8389615723))) (node (node (lf 5301723147) (lf 7379481334988652527632) (lf 5301723147) (lf 5301723147)) (node (lf 138001260109979) (lf 9298140903429819285568) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 909808493555515404) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 134153572876356) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107389979) (lf 102266795671606) (lf 6107389979) (lf 6107389979)) (node (lf 127008023060679) (lf 778252) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266164902) (lf 7248478220) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162411)) (node (node (lf 15101075617) (lf 1134992876326158364) (lf 15101075617) (lf 15101075617)) (node (lf 121509793849541) (lf 1004423675531460664) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657395039200706664) (lf 120957419880486) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3277139))) (node (node (node (lf 9597689991) (lf 548904) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740181) (lf 7379562419573154644020) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003542139091) (lf 1044909887320309768) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084845) (lf 127555697705016) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1224996691971768328) (lf 102265050841116) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11658900734477227950108) (lf 1008916275747618888) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1153045214564941984) (lf 344076) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3252619) (lf 13556711498) (lf 3252619) (lf 3252619))) (node (node (lf 85835946946058649289785356) (lf 109964048269376) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 48933166948361) (lf 122605479329812) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033582820) (lf 101165002326036) (lf 131957033582820) (lf 131957033582820)) (lf 3391797)) (node (node (lf 127005338427527) (lf 7379562406379015110684) (lf 127005338427527) (lf 127005338427527)) (node (lf 8781650092016033906830) (lf 14966882372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 491562) (lf 16846315699) (lf 16846315699)) (lf 3318163))) (node (node (node (lf 79791760605864921497911300) (lf 14362894422) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802102669463) (lf 8265006138411358617658) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718605901) (lf 945830694041911304) (lf 68725718605901) (lf 68725718605901)) (node (lf 140754468946140) (lf 13288128572) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12013756563) (lf 13422362664) (lf 12013756563) (lf 12013756563)) (node (lf 12953526433) (lf 8265123247394833252438) (lf 12953526433) (lf 12953526433)) (node (lf 1990887) (lf 1098979471933243404) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 884824) (lf 3195149) (lf 3195149))) (node (node (lf 221199) (lf 138551887888456) (lf 221199) (lf 221199)) (node (lf 50033081278475) (lf 1099000915765919782) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930661) (lf 127553281785876) (lf 68727060930661) (lf 68727060930661)) (lf 3440961)) (node (node (lf 90068884532267569981440010) (lf 8043699236229295472668) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832787605) (lf 1004418179181199434) (lf 14832787605) (lf 14832787605)) (node (lf 139104664461493) (lf 134148204101674) (lf 139104664461493) (lf 139104664461493)) (lf 3260777)))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 1138821) (lf 1138821)) (node (lf 92487031319406406334308386) (lf 918836583665713192) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 65426781003799) (lf 122610311200856) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528306077785) (lf 127555295051826) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 42333143965709) (lf 119856431841296) (lf 42333143965709) (lf 42333143965709)) (node (lf 11511308765289750364200) (lf 7600977398250670227520) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16980386013) (lf 134149546344456) (lf 16980386013) (lf 16980386013)) (node (lf 2023615) (lf 108864805060676) (lf 2023615) (lf 2023615))) (node (node (lf 5838921751) (lf 138550143057966) (lf 5838921751) (lf 5838921751)) (node (lf 13490495621) (lf 122604674023432) (lf 13490495621) (lf 13490495621)) (node (lf 7047274567) (lf 990902974870536204) (lf 7047274567) (lf 7047274567)) (lf 3490079)) (node (node (lf 1318945) (lf 15033368672) (lf 1318945) (lf 1318945)) (node (lf 59928551710789) (lf 122607492759602) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 990883183661121574) (lf 16040911055) (lf 16040911055)) (lf 3342667))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579221) (lf 1135019264605519912) (lf 31339638579221) (lf 31339638579221)) (node (lf 12691900407449987498056) (lf 74774038544392) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8255135803) (lf 882806687940509752) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956871) (lf 7379562399781945344016) (lf 9731956871) (lf 9731956871)) (node (lf 137451705688218) (lf 9298239982621621616704) (lf 137451705688218) (lf 137451705688218)) (node (lf 1827031) (lf 828753594659684364) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 1098986069003272260) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698127515) (lf 123157516910646) (lf 14698127515) (lf 14698127515)) (node (lf 7896134315035445444742) (lf 134155384815628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642341) (lf 1099005860212703244) (lf 66528037642341) (lf 66528037642341)) (lf 3309867)) (node (node (lf 417827) (lf 7600869292068403839004) (lf 417827) (lf 417827)) (node (lf 14765629642) (lf 122608700391484) (lf 14765629642) (lf 14765629642)) (node (lf 1990771) (lf 945847187119161382) (lf 1990771) (lf 1990771)) (lf 3178841))) (node (node (node (lf 11208351879) (lf 13087703092) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573461) (lf 8265060178308352278580) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407855819) (lf 97865662087176) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 101162318233656) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1204243) (lf 113260167282716) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 927853681478058060) (lf 516151) (lf 516151)) (node (lf 876645) (lf 11945787404) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 945866978328461386) (lf 3326211) (lf 3326211))) (node (node (lf 121506572230805) (lf 119859653066816) (lf 121506572230805) (lf 121506572230805)) (node (lf 110514274869385) (lf 1004400584578973734) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957033566408) (lf 9932603412) (lf 131957033566408) (lf 131957033566408)) (lf 3506487)) (node (node (lf 126456052375686) (lf 8043645193033766928412) (lf 126456052375686) (lf 126456052375686)) (node (lf 12470512453668972421186) (lf 122608700719172) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867123) (lf 107759387836458) (lf 68727597867123) (lf 68727597867123)) (lf 3473761))) (node (node (node (lf 79174032212100) (lf 16913031292) (lf 79174032212100) (lf 79174032212100)) (node (lf 7010591510958326464662) (lf 8265042167208377647162) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555702301) (lf 74774038937608) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056879) (lf 14093533244) (lf 1056879) (lf 1056879))) (node (node (lf 1220629) (lf 14630469672) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 122608700391487) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 5906071564) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 134155183489116) (lf 3326221) (lf 3326221))) (node (node (lf 86441664369572614215221262) (lf 123158993305676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129206509478091) (lf 122608700391466) (lf 129206509478091) (lf 129206509478091)) (node (lf 13429734148749317144652) (lf 1044916484390453268) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3547567)) (node (node (lf 11745419407) (lf 9298077833243826683932) (lf 11745419407) (lf 11745419407)) (node (lf 16443482309) (lf 14966997074) (lf 16443482309) (lf 16443482309)) (node (lf 2023543) (lf 9002839868166017318962) (lf 2023543) (lf 2023543)) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 100617462112403) (lf 918839882200645672) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116164807) (lf 1099000919389798492) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943320) (lf 1098976173398622258) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 9887797112474236461066) (lf 138548129792016) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12416630964) (lf 9298077853035035983936) (lf 12416630964) (lf 12416630964)) (node (lf 16980353229) (lf 1098953083654438920) (lf 16980353229) (lf 16980353229)) (node (lf 9445859000902036996286) (lf 8117477227315245695044) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642887) (lf 112162266251316) (lf 14429642887) (lf 14429642887)) (node (lf 47834058006599) (lf 1099000913752653832) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 720908) (lf 16577798375) (lf 16577798375)) (lf 3227943)) (node (node (lf 4362346513) (lf 16912449656) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710733) (lf 1004410481391730744) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974385) (lf 882796793678037030) (lf 1974385) (lf 1974385)) (lf 3359055))) (node (node (node (lf 1220741) (lf 3506559) (lf 1220741) (lf 1220741)) (node (lf 64324987412501) (lf 9298023799943902789678) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 8117233999950018412552) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 108863999754296) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222791) (lf 9298023783451228373008) (lf 11745222791) (lf 11745222791)) (node (lf 33539064504349) (lf 8265069196502723313736) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555800609) (lf 91265370996748) (lf 53332555800609) (lf 53332555800609)) (node (lf 17248952513) (lf 9003056050843736145988) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111115) (lf 105565599039546) (lf 14698111115) (lf 14698111115)) (node (lf 1646665) (lf 1004403881905946644) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 828743699055067156) (lf 66527500509225) (lf 66527500509225)) (lf 3522863)) (node (node (lf 1368103) (lf 9297969746852769595420) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 122609640030268) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 11945787434) (lf 7718199347) (lf 7718199347)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 12885450816) (lf 13356032135) (lf 13356032135)) (node (lf 1098979476296319124) (lf 7527109351664846848054) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8191345281055680184474) (lf 7231952413996934955016) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419772) (lf 1044936275868319800) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3422773267) (lf 131951865233436) (lf 3422773267) (lf 3422773267)) (node (lf 1564855) (lf 8265123241897275113548) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 101159096745996) (lf 942187) (lf 942187)) (node (lf 3383707) (lf 1044946171472969802) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489084564) (lf 138551351017536) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 110514207752328) (lf 1004411579695415334) (lf 110514207752328) (lf 110514207752328)) (node (lf 7449960491) (lf 1098959680723976212) (lf 7449960491) (lf 7449960491)) (lf 3359035)) (node (node (lf 57728185999369) (lf 9298023790048298139676) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698602707) (lf 14966898758) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250681396) (lf 15570108458) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3162467))) (node (node (node (lf 109960827576452) (lf 138546787582019) (lf 109960827576452) (lf 109960827576452)) (node (lf 9076653868811560468630) (lf 918836586618650682) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839366271999406604316) (lf 882780299661443080) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 115457138689183988937637950) (lf 884796) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182836931262867980292) (lf 16912449576) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1630403) (lf 1004384089891045384) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 134148203708428) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 115455969394770) (lf 3522833) (lf 3522833))) (node (node (lf 1564833) (lf 117661569302606) (lf 1564833) (lf 1564833)) (node (lf 129206375243915) (lf 14965997610) (lf 129206375243915) (lf 129206375243915)) (node (lf 1957999) (lf 1044916484659019796) (lf 1957999) (lf 1957999)) (lf 3260741)) (node (node (lf 1974447) (lf 9298140883638609985564) (lf 1974447) (lf 1974447)) (node (lf 134155184259268) (lf 14764728412) (lf 134155184259268) (lf 134155184259268)) (node (lf 7986896951) (lf 97863783120946) (lf 7986896951) (lf 7986896951)) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p26391 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfa2132c2d704c93d56018830b00da3d4e371877a99bb0b4c66e4f5180620c2a7a7c1b5036e36fa7a6cea7074a347a7a5c13702660e2a67fc2d30d6233fc7988f498ed63d1e41d873a832305fc0c880d482a312ac26381510fa63d16418870a84cf17f41334f438b5a1b2c3cf46398c7618e427c4f379e863ab479b8e9c9e873d0c1cc83971a493d0e76983a51a293d062b383890c8213e279fc2db05e53cf6283854e9e7705bc0654f398252112279bc39f072e340a79ac5870b593cc62c381c103e90f2e25c80c307953cb632083e508c13c8e63e8c95074a30c2754cea91d5a0e8c6924ea987420e9c6814d299a423bd41d28ea89a2712ac0d18cdd098e34463b987d98fb61f6267fc2d7051233760d182ec84cf0b5c0e0858703ea05c41334cd58c6e04bc1554cd385ba191c665c58d0d3d331e2598499099d05960de8043007e10220b1c16302f205923c3c4e30f0e15ea515c23f0ff3036c07f47ed8a36013419346e390561b8a3dfc63f0d3d1ebe35b866a8f3b19541d3857a860f0bd418347918cae15ea3c6c4e30f0f1fd441487de8f0b19542f1475d85ea0c3a3adc55d0aed1d16185872f8af61c8e3be8721903a1fe238ec6570bc51c6e306812104f51c4e2828037061d1c1606e80fe8dbf183409084288dbb200438246db82ee1f04418871280ff18f4230407d80fe005403e457d8966134a2bcc57d09ae15e20b9c0e30221053e32382b281cb001c00286da81c70394071819480d3019c03480ab029e05ca2afc741105220420b9c6dd0abe00b40178cb519fa0ff469c817319a11b76018802d1a150f2e2cd83ca8ce712e42cd83ce8ce319c434086728db716ec10c46d989720f2a36ac6d90e4507be3e7878c829f02ac0a781ee8da31c8439746cf8cfe16b441c86cb9076200a363c8290f2107be016802f03de1b1c69383fd19611b1e018802d005e00ac6568d0d04ba158628781bc83df019c01581ef0a221584463810d03791586016802f1961151e363878483df1404018802d199a33c40f786570e5e1b1c40887eb0e3a157a175c007000a08f436a429990161e7210ac8290e5d07be00380030aba07aa0f4c6d90eb905d636887ae829f00b40178cb10dba02ac2b0851100ce00b4015814f19a2332c27d81bd0466097412c825319a6332466386570c3216ec36f85dc829f05d436e80ab0ac214440348067015a00b40158009000e00140018001029e05cc14c81bd046609741298cdd054e3cb40f781e90d961ccc3c386cf064a1d14689821500be14b413081d685330ff466241738a2200ac27e81bd04660964129817319b61d6c676417389fa001c001855d0cae07ac39786c70fd620441f9871b0bc6185c2dc8d28829f1b7405585610a2201a4033817302de05ac016802f0056001c001814f19fa1c2c27d855d0db607ac0de876d0e5e08cc12e82590d8e33fc66f87590fd6186414c85470d660baa36fc007000a1b7a3adc619054e3cb40f785450e8f1b2c3f64561806200b4017802b000e00140018cad199a33c4685855d03d61cbc39986c70d9e1fac40887450e8e06f41198cd504ba0a9c2b08d0c8e8f13ec01680310a1e343432b871d805a00c403480670e36185c682471b8a8a13742ed46df9022204c36386cb0e821d6c10d82bb05311b76055855e8dab0a9c2b0c5bb0435157e0168ccf005600b40188f23037a08cc0178007000a000c6588d2519ea0974129855d1a4e335c0f585bb054e1cd410d844b8da21d1a1d6c02d0062340a0e3c6cb0f0d05d60ba802d199d05d6055806900ce05d40b9816f02d600c4016802f000e000c00086d50a32071c38d871d0d8e1b2c3e387eb0e621eac0f581e909ae137c2ae855f0ac2158c2a185450d5616ac401880510121b7c36d86dd0f7e20e4385879b0fae19fc0a78151075a17ec30982c308951c8641487f48dab02b403380ab145601a4018802d005e00ac0048007000600047918f3703d6136c2ae81c70e421b543c683251e6a3cc42908d109e6f00b40188f23005e00ac00380010e621b2c38e81c70a26146c79a8f31837a3cc466accad04a6335279ac02d1a453cce415871c945702ac0348067015a05bc0b5802d005e0024003800300023ccc0e3871d0e421b2c36a87310f1a07ac0f483250aba157c153814f0e161b6c40285a9054e00c4055806900ce00b46788cfb1e4a282c0ff8a2a9e67001c00184db09ba144c28d81eb0e661b3c3a28031005a00ac00380051e660a9c10d82331e4606f2799cf2319f633c4798cf250aa207fc5054f2586aa343a225cf250992112c23e47958daa1e523a1c71d10561cc20f7c7430e62001c00280030436137c0f74f2f90521c6a796c4dd09b6001c0028003043607bc795c7451e5320743994f278a321512792c009000a0f6a791c50b0a223422790c0cf1e3f1f5c78ec80b0df53c6e08d811f00513c6608e811900513c5e02f81d69e2b0b4c175424f849e039c116428385063c5414389309e2b2574141c291050624ea789c5c70459391e0998137071d38ce7898e47074a38ca789c39f073238ea731c3a51cc53c467888f131be608f47294f13848608d470d4f119bf2389c11c8e809e1f3c3c67e83a31d193c3e1d283a119f132161a18351069a3212786c6890d020ada184c2f506113c067868d2f07463c02786c3a5074234b2785c1a305d1) (q (ReplayFast.packedGroup 6 0xa34133483f805e03f23c2c5010f091e76280879c907b0b4c689483b9d5234a2267c4b3099d20e625a8fa690630e7c75d482f874a3dda415c0311a3118ee31d8cca90530b647c04821987e3e4a40ec2d31ed50c3e17a830e90170bd47a847db895a3ce23e7c3011e811f1601b8a2a85db0b4c17641f385b207ca0f6c1b503d907ae0da81ea898f12ac263432385ee0c8a193c2f7064d07260d981c883eb0b640fa437185f20dc2154c2d50551086e0db821a842f06dc10b477785a63c2a174c2d305d10b9e16982e685cb0b4c172430b85ea0c2a1edc2fb07b50c9617b832487af0bec1eb43d985f60f62222c4ad088911262568448878712c41e147118eee1c423bac7770ee91cfe3bb873e8e5b1ddc39646ff8eee1bfa0bbc7db02ed1c363ed870c8f4f1f6c3d347698fb61f1237ec7db0df9004e3b480128def1da437b46eb8ed21baa3a5c7690e951b4e3e786d28f9b1f3c3e647bd8f9e1ef237ac7cf0de91ec63e787b09013202c40447a590161e92394c80b0e511ed641087b4902f20c441747c190621f023cdc8310f351d8641887608e9f20c43a747e590761f9236bc83b0dad1e7e41d879e8ebf20ec3af475190761d42400c801102d1f2e40087ca8f7720043dd476590021d923e4c81d0f911bc640e86f08f7320ac3dc47df90521f7a362c8290d891ea641487a88cff210433f47e9907e19fa3f3c83d0cfd1f9641c867e89c71f9427147e18fc2138a3efc7df09c51c663f484e28e2f1f9c27141778e2e05da38ac71502ed1c4638c81768daf1c440bb40138dae004a369c6d300251b3636680128d931b2400946c58d8a004a385c19d0956131c3e988310e16049c0a9882f0c6619843e8883b0ebe08fc155c2d505550ab616a82ac888f12b4223441b895e106a20cc4af08311076257841c878b12c41e2437385f20dca1eec2fb07b9131625584c4898312ac26044c38956130a7d6c1a31f593e8e16e8fa280ff12d403f44d38966134a179c2db05e53e2616e8f889ee706847b44cdd8d6a33720e7c5631ee502fe05f81ce9e970c047a54f578ba23d5a389c2f50e253f2e0d48cc699ab0b5466a47ed85ee1fb2796c4b51e59053e16e814e83f30b840fc43cf89720f3a18dc2fd0635117625a845c87230c041c8438b86020e2a1c4c30107110f2625c83c8878f12e41e343cd89720f3213cc2df04f109f616f827c84ff0b7c13f42b385ba0aca158c2dd05610fa618183e886770bfc19d442d896e10b2215c4b7085510a625b842884ef0b7c13b427b85be09ea19ec2ff06790ce617f8338866b0bfc19a433785fe0cda1c6c30107190e3e180838e884b12dc2124427896e109a232c4b508c9118625a846088bf12d422f4463896a118a723c3011c8d133625984cc899712cc26544d1896613427d7c2ff1f5d3d9e2878f668dbf12dc36f471b85be1c6a7e4c5070be93f1e07f8fc58e660c327e1c0dd1f393f06283854f09de17d2393c8210e4d1d5641087549f7f157c10c4fbd826a056a7ddc0371f7317847dbc30d1f6b1e0440c4fb381b63e727d8c70710313ebe02f852d067902ee05f80bb00510c3617a830c9f5b12ac35a84c4899f125c2674f0d827a3c327d5c19b05763ea609381529f4f04fc05a81948e1f1ddc3874fa38c7e0aca264c4ab0991163e29185528b1b163c2c684f898831f5440fc821103d30fe61f88ed051623a261fc28d052a24c2619cc75186a051c6204c239f4630cc0a5814d184530ce61f814718653e96291854e9f4730ec615814918e53e8601c80769a370e5c1d28d1a9f3f1a0c345866a9f3b0bd401b80fd0e660c327cdc13302b53e6635b866c9f2f12dc304832f08550ad616e82b49f2b00ec02980768e731da439c4f93927623f4144895c9f23006c01080769f1f007c03b4f8d80a6075a7c5c52b0a4e1a7a10cc1b704313e2631f82b494ff2a744fa82bb14fd3e1e2ae81b50f0d332e35b8cca85e71aec1794f8580e21fc4374c7cf0dd13e0e6d0803519891cee29181d28d971b2c39d4f81815607d215bc2dd056d3b2e16e863f056d3ace09a81609d331a8c2ec86609a67020c2ae80991a2f3dfc68345998b32165427c443b881a10ea683c1b5010607b2269c6bd09a534066808eb306963a62680c351068a3b2a1cacd01072a341c1cb8d32872b340468b83951a1534661a884ff0619345e1cd8d019a32345c1d08d009eff08543764f7d850624ac48c828b12353dee01f81109ef31a943304ebb873a0e6475d4f77806a0c3a7bac2dd0b86171c1594f73836a02240f6430f8a060c3a3c0c7cf0f013dc62888f6f808606f278bc50f0be91c1e3e787068fc716cc2d8869e8e671e0c384c7690e111c7e27684ef0c951a462968f16839f1a4434681cf03f11bee16d86c1035e0bca2ffc6bb0cdd04560d086b10956161c16c80ab054a1f443eb883b10161c4439d88390df620247b681f5019603342d585ad0a320124041802d0aba13ec0f687370e661f3c40e86d30fc61c7c00984e3039204542ff81770cfe049431582b69edb161c16c80ab03e52016417883110093dae35482e89ed312ac35884c69ecf09747ae47918a021e427b2c5bb01b603f410c8f638e821c027b0c2ff097212dc19e4f5b8d823d6a3a0c8290e813d7e12c8f5d807e06f27adc4b3035e134a7accf591d5a141477e4f598a02140c7574f5781e6) (ReplayFast.packedGroup 6 0x82267fc0b319fd44ee7a9830ca27300c41868f5300dd07be0f78716a26f1de4186513583be00c43c186eb00e144ce16f82db104144c60258070a25f020c04e512d8aba1f7a895d12912e5445688a8b62a25325ec2188976a24f445c892cfb1107d445e27e823f222d448e19384dd07b5448619383db223f05d43c5511d932211a44cb511b85be0b6c1504177896202cc0bb511991120a2c44651178b76444a88ac2df05c21cea889c6170bc1444607985d10461443e1ad910d807a0c6a885c003000a07b4795821a8e7f1cfc33f51099f6203f2883c0fd1f621782882c0830141440e15391018aba341a87fc34f061943f630b892aa1f716fc07083daa1f32494235892ca1ef00640de50f58b76178214ec2df05b60a72879c03b0ac143c616f82e121df014c0e850ed8b0e16aa875c2d50c661f9281bc19f206d173e4d98a53058629322e5c5cf0b9543a63198662a14714c485183629aef051c6bb506581664192271c17509c5439e3ec8769098e059c22450e5809200c40388f530611438e0a0864908c1438605a80b70051401680282eca1bf049c86ec633055541c60d79070a1b7182c13f50d98d4e11ac26350d78d6a43560d084c88b4b1f543eb881f1012189c33e85a4a1a73c64014821f04f5431e21a8431084a25924c3c99712d210cc4c34edd9dba431a868c43511c1433e0a5814d1965433629d8feca197048421650c988d6238a863c965218b10c44b64edd886a10bc4c546238bf6188a098c13102b53a7e1ca88311d3e0e9476e40ed81e203b40ca50c3886223624ffc47508ee11a44ff50c187be109285fd0bf08ea11e446a50bf92fa11dc4714f01821a056a758cf011d6142f616e81350329420e0608591210542ee09a82b6a173166c06183cc8ec31d843b650038346400a85bc1351f11155e1ba83b08aab155427285569e77066437e870d1e753c7e78f80caa16b045c30181770eae099238ac715019542ce1ef8428a16301240e45059833a4162857d0af140211ec57250af88f211d44fa50ad823209da855c12108553f663538fd8a14f429c1ef868b08c1117e181830108bd42a609a815ea14f0f7c22f842906fa3c6a824c01f02211e8e82487a2a14b04ec0ca50a380c60332541c6330c622a0a694c7d70cf634a2385c4790e151e561e283c30a2e1e541b950a18e0e1cda84fc3df0dbd427609582aaa13700d41859099813a425e37b8782a12b1b4c39b50938e8e1dea848c0391f0200a2847cf8100ed06b60d684d2a11b1ae4265508b8d7a132a844c375099a132c0bc868108c5103e3b481290c6205dc2078446a10f0cb41e4500f835e1b048074fef8d723fba842c7b50fa9420e19683cc894b12940b1867107fa0eea840c7c10fa5331e0d486bd198d41fe78a815520fb1c343b9507b893e0eea24ec6b9093941560939054a0f3161c79886cb0b5504ce0988133005141561619054a0ef04dc0b050758a7a01ac2d486ff019d41ce0ca827103f11c5678e87148f431f043d050718d821342837c53d00d63f82836c6830d1619ba835c57b0fff1bdc3ff50698c0a1a7a833c36b20cb162c1e145cb8b961a7a0f9c58b03e5418e0d38eb2a0c31dcc3ec84c88f2b1e5438b505f806a0282267c1af0d72133a814c2c9205116260cc90590586162282ec0ab0195416e34981f8a0b311e435384c6a0af1f5c4048f1d0fa23d1c05585871e6a20a40ee80cc8c030b2430050558c660ab2829c6a920a33c54827c663209b205c3b6504b86220d9a824c7b508391bbe05085450e8e1bba823c1a31fa51fde3a387f6a08b0da41e1504382de40da820c20b055540fe7a386f8a07b18dc1b58448a0773c6413e503981660f12818c20b04f118060cd90308b1318cc09382d508f21a9c0ce84ab0fa21f4c3af8f45102e0ab4155815302aa198c3308d13010615742dd80db012e15dc3fa82150e821f7c0f582190c0216243f24ffd8b0a3ff281bcf15200a032a113c6430272089c15a50358b0e402c40785aaa0671c3c41b503188f23f4a817c311076940b602981d49fb33f642634f3b9e760552815c52303a940a63548f14893b06a424e84d0a04f1af480650258b0a0f0a811c52d0675408624d81a90999407e0c280d4a03b125480dc1ad099940660948473202f18c42245015835212642665013893e3fda808c3750795403e24a84d0a01b125426545af8d2610aa2d4c5af0cee16a2805c19b20131acc78a5007835a15f2802c6fd0ee5400e35a8f14a00300ec0de4fff8fb21cf27e9c6b51fa53ff605683c29ff7141c2a94ff9901216b27fbc3110775203e3ba880e9feb1b143bc4ff3835a13427f8c03b1f253fbe0d684ce9fdb16142d64feb898e3fa63ec880c9fcf080c03e4fe58a7a3cd27f1c58b03e93e362918f8c9fc3033437f85ac9fbf05d43bf4fdd8c62111a7edc0ff001e02827ecc663102e1f4a7ebcf731fab3c7c0664fd19fa20ba27e9cf151fa31dcc3ec84c69f9f1e0438b4fcd86ce3e9e01f8f938a1606f27c0c04f00a206527bbc6d30e2d3c867908f729ed705dc3f446ff8dfe203a7b2c59107993d5600e80769ea314147dc4f419002138a79cc46708113c2e2c885b49d770ca42154ea9815a0332694c8090b55346607985d1045d344e33085010cc5045616e81148e8b0bd43a24ccb836e3d920a8c19d02a128ae17a8f549083))) (q (q (ReplayFast.packedGroup 6 0x16e43c38657176d12f65f38faf16d911061a89134887f46d45f6420f83461ad41768d111f59011684b830a800306040c4804500022d445a3815d041e10221cec4b70972146428b8b391f5e2d12107c39d16aa30142598b4f0c2e12fc21f820f062227d42368ae4887f0d4c1a38aff236e2d12107c9e908da2b3a000c001041e2fb425e839d180a2ff41f984bf087e1514220831112f515161a98347162a46dc5f044bf896612dc25a8af315c22bc4188842f088112f60008045041e2fb41ce83f3180a2dac25984b7096a306c60a843f097a2bbc8d98ade897b12dc25a8431086a2b0c1888ad88887110c30c86171759110e60d861d1769110625984b7159e431456343c1896e12e428c851716c23ebc5ed43bf89be136c8bb4373896e12e428c851706db2d747d78bc6841f00040228c0506e62f245ec8bd30c2e083c2208b5d077e14640d9861709fa0be421f8bd115ba0db42db84e9078111065ec8bd30c2e13f417c84b7096a12e47d78bc70a2e0efc21f8bd106063d5c56e8b8b06da16dc27481b707831f7c40885e1046640021dfc4b51321083e6028bd917a6185c04282f915ee12cc25b84a9096a12e4586802d06a6083c5ae8faf178e0d8c5608acf15962b1c1e083bf097e12f42218441082610447b5420f97a60d4c5ec861709fa12dc25a81b30a32077402485450fd61fbc79786c5100245ac1ff83031eae2b745c585b7041e17821b9c0450002301458c837316d7185c5fe43738e720dca5b4c4b709722da47d78be29633301458c85190a2e1b1a58ccc0518360dcc30e8bb507fe2b742748f5e95d7014c03d473989fe137428c85170d8e00d425b84b923461dfc40085db0cb22d6c7d78bb88d8f12dc25c8b6f1f5e2fa21b9c03509fe0bd425b84b50e722fcc8d187790d8e0dcc1ff83031eae2e640db87df0ab630821b6c4b709720db48d58aea95bb12dc25a918e86e712dc25a84df0b6e0dcc8c78c148e7300d427f91a30efe20041ff84ff096e12d407483e90b6e13a42f082331eb900060228c05096e12d45f88c1f09fa000439c8bd515ba30441818f5701d22e5460b83e90b760d3430b84e91f7208cc0b24add97e201146028c1f00021ce41e883fe8e73301460f84fd07e6304460b86170e720d4c1a38b19236e2f9239cc563096e12e439c840d17ca3ebc8db8b6b163201240ee8f850a891ce625b84b509722bc45638aeb06220dac56e40018ac600040028035005a2f5458c83f3236e304460b8be50b7210341a391208ac712dc25c85190a2e2dac7d78be4808b2d2c60283fd07ea471c04181b50e72305c6088bf117aa0bec2b184ff006a0e643ae87790f0608543d491c904ae2e5407085bf07b6004c3ef840d008a144c7b08be48e7330141fe83f5238e2fb42b191cb17a210fc1b987970f261ce40ba91551716472412b51cb8ac60e7427f80350eba1de410a86c706e6472412b8b91177e0a9c0e742578b8e039c12b822ea3930a9468351c78d1e06245bb8b7916fa2e0427f8035087e46d43bc87a922aa2dc42e380e704ae471615b822ea3871e0c37b80a0a383441484b830e8647151c3d483db07b213741b58322a37f3cfc8c651bd8d5a13148ddcc410c4d46e602a8f60a36f12dc25c91b694ab295c4da846d14a946de02a8357066d46d61cc875ca3670c442198ac8a36313cc1f451afa2ce1e0a8d6c5c7045d46ae25984b9235502c633b84c6815f02bc05886c4a35726042188982a35312dc25a918aa34f12dc25a84b9066a0cdc276801d072146962878f5ea3470e8c3ae51a181fa43267d885e282bf06040c484b5132211b40af88e0931f43248d0898f08f2264a8d0c46d08e626620afc10d02bd07ce05981f2a33f06748ced191098d466e39980f8a3331ee43bd519781ba16e47bb51958d6616140cf8ff99ff20bb28c9c6b11ee646467f485ac8d9b1bc43664ff99ff21dc2826d04d0cc1463e07483e89ef7039c7bd518d84f620828aec5bb01b60c343bc87830efe1d04384915ca3170c0c7ab4b2d84060a8a591cb2d1f5e2c8a83fc055066d410e23d809703321a94164904320fd05063248141056d462616482c3127d0396282881110321d043c080e506194146354863120a1451e2819146a047017c81150c991b6432446e47bf8d6e1efa8c3c0db0b7608fc07e8f639ec6086a849d0930a8546161a684ff0c3a076c2a2501f82f2407a8c1c4fd2225460638380fc86e702141ce8372a2ff086c7959100a2fb148419c517b81fe1bce36e86f28f631ec43a451798d2616d28bbc3db001a0c9a382c247028e1c128bac5db0ae615028b9c085073e02721b8c0850ab60dc28b8c2470e3a051c40c87070e0945be13481d6a2db18fc336516b8a3242c21b8c39f06e145a6134822ca2cf1c2407e51658682458e1d2830a8bdf17bc3365161811a0ada865c60d2195457e09e82b0a2bb20048adc21b0f8a0b0c2f15159a0521b5c3b55157833641fa8aac0e10b7e0f72542c00f043527363ba88268e972a14544846d13991c6610d874b0e31454e3a08762a2a31abc17646d58daa1e0a8a7c6c50e01453640885dca2970d447ce514989de13a42a951478eba1c8c2bb471d8b721c728a2c33f0aa5450e30c85e0a28315743ce4373887e0dca89fc34b226144f688191158e6e1bd48824b63a22a1a6c34485b516c643c417082db0322) (ReplayFast.packedGroup 6 0x143c12d81bc89c7138c1ed46c781b616ec7df91168ac73cfc4104545805e44c21b6c4b709720db229acbdf096e12e47d78b6487eb037407e439d84b643ca0afc5310a26146428b839d10fe46e42a085190a2e0e7443f815f0466144c80090f309d21b1c122823f0e961e1c1fa439d82be08cc28b85190a2614c4031854506a60e7429a8f710ac63d845af836303aa07fc4b545638a8203dc7b884b7096a005400f81bd09d2143c26ac3e908090e760af85170a320e741fa84d5159608ec5ad44d58a8a0d4c0af82330a6212e425b8faf00c63dc41b188ee873b15141a9806302be08cc28b85190a2612cc25b84b5097214c426a874b073a18744b686c70b8e1ce47d78363062225ec1fb911d0ac51ce60c7869516be09f47b0801f045913562a285170a321354363861711f9135656585190a2e171c26a80f70302062439c815b028e231a26ac5190a2e057c1198513096e12e426a878796be09a6134822d003e45ba26acfaf16b50fd625b84b9159d0e760af8531048a15020afc5170a32057c5b4437384b63dc20afc5170a3214c41ce86c702be0dcc1fa854082bf145c28c839d0d8e185c3c384d516960fe40af44d58a2e14641ce86c70c2e1e1c26a83eb02bf12cc4cb815f0ac5135628b8519073a1b1c30b84d509ba178440c8707158e037407e80330e712b2e298854087eb185c26a84dd069a3eea1cec5170a32135425b84b515962b1c1fa83f10b8a0e741b983e9069a035c7ce4acb95962b842868f6e95e31b8c3814acb84b62b2a570c4d506e60d3457083fb1f860e72570c3d10a62100456fc0f70a812b2e29885410a32145c3a58b690c3a12dc25a84b910ea2b2c06e80db158e3d5c567cb8d1f5e2d5a565c5170a322da43a5861d0966265c25b898b085e25b425a899109aa13747ce8373062244a4234856307ee1ce436380332212444a563c4b709722d9c7d78be09583143c491c255200121fe25b84b9161e3ebc58047878a2e146487e8b688e9712dc25c8ba11f5e2d6239cc4b709722c8a38cc4b7097241fa387c4b3096e19fe49385a38862248a2d0c34706862f4a2a0c001166114560d08f20897f06d427d912c877f039c129822f09d206f212bc0e10b7e1c62000cb4b04ae0efc5e7800116f512f62b585408003301412b84fb006a0e9400083bf097a1ce41a6830b0efa1c843c186f70ef2085417a874b08ce12a425a81b50106157425f9101013a1d1488285770fbe0b541528a83024e0b0c0cc85a10b4614540a9870f0cfd1d2e39c83ef09f616dc3a58035074a0d341858779042a2fdc2dc85bf07f62e645c280e704a64404152822e8e730fbc39c8c0f0b720fec60d474b87de2f442dc83fb17b11ce65e98b7f05ea13ec0da855d105e1de43ef85458a32145c5b444bd877e30142a2873916fe2ddc01a8b81074e13ec1a6830b0efe200425e874b1ece2e123a5c6550bb512f62db8add16fa3d9c2dc84bc8e730efc60287390b6e2b743a58f67097b306c25e8c1e8e7315141df8c0509f61a3c3438f670cd61e1c56087390ac51e1e2ae81b509f60dcc5ea8bd9074e195443f878695830bd42ae81b5158d1d2e2ae81b509f62b0417a874b0ac630442dc8ac79f9e20ba560c55d036a13ec5e8837315822f522a2c3bf0a892b0617d83a70caa16e43c34545980a151430b8b7f17a6305c3a5c2f522821c8c4174545980a15145bf8bd3183600d41d2825d0e960cfc1a191a717c51d2e2ae84fb0e8a12fc32685b71e2d1516602861d0a8a307c8d28bae8a8b30147b384bc897f15740da84fb05ea0c2c3bc877d0fbe1c842998576897b0e9c27d8bd9170a00d41a6855d0e8a196c5e243bf87fa30345bd868f0d0e0ff41fc866b07e630141df8f70888714447af43bf8aba06d427d868f03020624119825304b23c0415b8443077e0bec2dc85e1102220543ef87210f3a158a1dfc4b3096a2efc6088b910cae0a9c3a54257980a2d4c12b84ff09fa2b045eb4257980a00045a9854518262e0c25f84bd096a12e41df83890ab22b1c5eb8035226e06d412b4ac787f22b1a1dfc00116a60efc01a8aca877f0e4c602800116a612fc1df830b15972f5c1d78ac7983a2e0c3478687096606040c484b51ece3dc4610866b04a60adc5e18161172e0a9c32c874a95830ff461043bf8efe20045a9854518262b041df8f67184216e42f043bf958e30841df861904b22eca563c50f183218747af8bb295832d4c11983bf1ece30821dfc7790a8a304c17d8b83036a12fc25e84b5097216e43ef8559072200743bc87a90a8e00fc0de84e51ec22f9c1df840d1831151601f84bf07e62b745eb83f5183216dc27484ff006a308430b8fb9046606f225ec4b70972146428b84bc84af0bec10a87df1a0e16fc2dc82a5172e095c61044bf867e469c5f38347183110fe3c186f7225d0f068e1875c80130fec5a5400786a2202a000c0011696301460484fb07de0fe400483a5000e2fbc1e084be800f00045a58c090ab602141f783f900120e940038c0509f612cc25a843f0f061df437b8721014215ec0a2864d0a89002660284fb17920dcc5e882f9073e3d9c00447ef854e45fa004cbd90b722edc0048b768a8b0ed425344bf85f63d9c5f98bbb16f216e4004c6571f0d001e01a800707f22f22003c03518120e7c2ad8009000e301427d83ef07f20dcc5e88f6717b2)) (q (ReplayFast.packedGroup 6 0x20c41d383a31d4146ae4e68624839301340e448b1821a058a452c10d20cd228e45188a5058622c2874c57321d11fce38487f2a2a71abc8a948a3857a0b2445151a79c9e185c72951a59c96468e77886191dd9275e23589d69edf205c32e45ef8d6a3dba2f4c68d0bd217bc2c640a38d5a17ec21880a2a31f12243355185910e2234148889c9eaf3d5c2be5119a23222724a3c6310c66251a8bfc1a1199545f634686850cd945de24584d4a07b1a4c81e8aca81d303a41ff5171858227128b5c17b04f9174e1f985d2a2cb040c0ad4bbb85ae2eea8aac861051621628a9c6a31565453e15f8a6aa29708748af51439cbe33ac1d28e38a28346b489bcd19080944d6246895694df276453782c315652a0615d8a80932b0af44e24989933626542188988a25b0e646b24fd98ae63f62558c6ad0d5e2ac2642c6af190932ce016802f196544866478ec306963bb288ec1a3033a2342734ce69069a0d4c6344e699cd20d3c63a5113991e3a9c1a28ec29dbb323c75383511dd937de591898694e308ec6fb49db956e276c1618a70955f38c46a5823f1be1277e4ef846d155d261e76e89868bd317a47cc4629a06618a27bacf751e2d0f9e346869309ee174c1f38028a21f15941c64bbb824e2eea884c5c71e2d43f61058cd4a1bf0ffc0748110a0530484814827ea18f122c22e50c582f609ea60bcc170c492bde2478af6a16b17c433650aba2a60b3a852c27b04f204740ea43e187c210a203fc18300fd095e0db8256a1270c44204508986521092833c4a102c5417628e854e8a9b14742a6503d86523f4a565c597159539d611282b497e339d45f88e6a95ef0f9457b50359cae38dc1d28ce6a0670c0c17f8424a0530c0c2e884f88ceb088413d46299e3610aa312c6290cea18927e9c3e1084934163538d049edf068c1628f6e9a0b11d42604b6f874e3412301ceed1d4e0d0c761412f825e1e845b741178166045c3014fd18c6204a4330903302a50aa631982a88f4712841dd4603863e180c3d14fcf9c9e38fc1a18e348d9b1b340504fbf9bbe0d446e94fbb824209fa7dccd230c32349a7d6cc311a460d446814f8782f211823d1c7a307891b2637186c89edf11dc7e84d018d62132263fcd0118fd38ce194859c99c738cc6768ce1072e338a72ec65b0cae39727b0c12104f93d5e0bd842a9dbf0d247634e9b9dbe34d41cc8ebc903b066c164881c8f831f043b64c879d363274643834119013a6e7ab8e9b06923ad27abc345069e3b322f7c68d0d0a17ba385c6a70e15016e02d81d69ea7346413f4ccb8d5a332a798c05f03a9321617489cd0c4d31fe64d8c8518fd3c8624583df07fd3b8600b801d00f5341e029805104fd33ce1f784248eef068c35a90610eed332e21a80a3a376132204fc0a30006027a037c03100dd307e1ac805522f901be0378f531015307662084c8982f207c4034c1199e60e5c6784bf1873233f25f7d14f01fd2fb67608ee1073234e25f3c1a502b52f962dd80db04352f86077822c97b7424c1854bd5849a0ad212bc2fb04ad2f2627f914a977712bc85a47458a061d125d7c4fd22852e5601a91648e3b091c38e4b838a0245c25c0c6b320691c2e160870a96fb08fc66549fb834227ea363c23f0d8d1efe16e87be96f714648c2470580661c125bcc035234505de16c817696df02cc833412f825e40f25b6c19f20b92dae0d08fd296d30b647984b6783ba45aa5b0c2c321bd2d7e24a84cc96bb066c814482f85ea20ba415c2f510551dde35a877696b3145c28c8da2800f13fc0034b57810615740f54b518a0a43fa5a3c44d071d2ce61bc80bd07912c8e30690aa9633147428f869e960314248874af9891e2be257dc5fd04c92be61ef8af7826e1182577c6930d1a174c2c64ae180ba0cda56dc18302f6057202cc05903292b662e5822e90df21bc27c4acf8336067c44046238862188a3d6c7c90f59092e106824a9597164c27c4ac3890e42224fdc0ab1e3e3dca41ec6b5107927e60568585078927b60468455071d2786342868d0cd5258e25a90a490ff18fc10e82b5030609da431c1a71e7d1c562c291928c471ab431145c58b760862057cbfd015e171436dc3f71801171629a8347015e12cc25b8181031212d423385c5081a1b6c1fe815d0e2a218c56d847115dd218e25b84b508ee11b456c4715896612dc25a89ed13f211a44fd46db881a119c25b818103121c5436d83fd02b91c5620684b3096e12d41888ac308da2b1236dc31113c1171605783f117ed12a6235897c815f14c40578540888b1ea41ed4415881a43ea057cbcf0a6a168418e853109520d7405791a909fe00dc186877f0f7614d418e841508762fda20ad1a909661a5422240af8a6a02bc5e785a109fe171406b8413082912a60578bcf09fe14d42d084a91726036c2e2cf9d046643ca254cac1015d11168638968882b037406d8b90882712dc25a836f8b8a0fa2190c40d17ed02be29a831d0a620d8c5e785a109fe00dc18687830dd61c243bc84b3096e12d425c896512ce258c4b4886310fe2b2c05780dd218a303a057c32105ee12a407c80af0d8a0674094836f08262bec58b8c0f00da10540488714882712a4209840d15f21b6c2224acb896625a425b896507da431460b487f81ee12dc25a846708da100407c85c501ae0fa23c3c5c70be91d2e2e391c48e73) (ReplayFast.packedGroup 6 0x5ae0fb81d4819f108c19e40c9819205ac06752178d561dbc3b8881f1012485c313527983060ad293bc6a9025211cc8ab527588d20dac22452738c0e09f413f8221054511262639081089139d63218e74a4e318fc2ff50e98d4a43a289cc04909fe0d4489c4fe99fd23dca0b6c2c102d949be14a8cdca07f07040558587105240fc066526d85363d8234cc68d0d321a1458c8f3ca4d7161c8c8c6b123224872934d2691a4d21ae43580288433038410c52699d5e0e9477e52679d560e9477c50978d2647cc13e409ba12e026a932c50309fe14147845263852a256a930ceef1d9e0e7c68f525f89da139c2a7525d89e213ac2a7525b96463cc47b05259843e09da92bc5090a420d542a952558266056a929c0430a220c6a928c033028e0282927c19f1131045e2c58116a49b15742bd524b8ffe4412924c1010811491e0da80830d89491657880708de71bcc07e524381fa2b761198f708e9b2b741ff43dda132202a124c5b907b905b6143820d0c6617640b6874d049105b63a8875f02d9490679880c300bd48fe0bd84d2827f148419a413b827e04ea3e4c7c908fd19263248af888c7095415a43818c8213e41c08462a47b0a6c37d523b906e1dd478a5239939a188275dc6850d063aea09dc13b005148de1ef8fd32182109c345860903063c6c27c838708c9431e1bd90c6a46b16442a6504f884e10940c5869307990ba682782e8a0fb41f4174521f8d72487a2cbc32b0b2e0f32320c6410c8a13e2919c50516f148c605c83cca45f01543d646058a3e181427c522d8a42154a842c17507ad3f7e02a835700f5381601e835700f11eb601d807a87af16e425684af07ad11f625684af0b7211f43d683d688fb12b4255847c87b312b425785b907b20c3a23ec65508f90f667ef83d6825712b425780dd07b1021e10a808703da04ac36242198b7e0862220c049088110766809085083915d632b85010ae914b60598e0486734004272902c80bf017c2968338a45701ac44352298c1210aa913c4ed09ce154a2e4c5cd0b921a7a216c6050d3e1734216522583322242911c5c30b821a7a3d8c5bb01c217143d883da9fc7040c08480ba975b02cc7f14bab975a2eac0ca52218b16070441451c78d6a068c8e35005833e40127f0c19f015a1acc2c28fe0a43f125c2654ebb86523aec0c583cca00b4014066521d8d62435290dc32921711b2e29d86ab01563cd43658b68a4331aac86a87d50fae207c404861f242f19f42d651c1874a4702837c587015641ba90ac5290d3d484e0cf9008982f14e460b91cea0b7416c13f436f88120dbc20052118b0e473a907c19f1e29473e35591ce9c0b162c8328e0503e91cfe25882d90b161cfc0fa520da00a032a03cc05500f146ae14a91aaa2cb05f40c28be722ca0424870520b8ace0e22904c4a30ce147462a4854b0c71467e35591d09ea7048459186df1e623d4a8c0c5f10ce1418635781a319ba10d48304e058f4e1cf2080c0af180903ee080800501f52ade29083590aa12ace358919e94df05bc1e14a6d81ba036c70249a3857a268a50aca15134e0aec50e49d393a629b41618aa2944f269451382c31425281e15e8a06938f271c5374aab8d621a9c55b49d993b22acc2398aaaa2a72b4454782c913c943fe01790fe972b140c5ca471d8a021c725c1c03317054426356915287c318141f050a784aa4422558c6ab15613dee1298f7a8ceb181c33a4fd38c0a3f4a81cc58b20712d460188b5095ef190457b4f618c1a3d82798c52d1e61103e256840ea0f303748c0445f88be429a839c2d920f10b861709072a3ab475468052079e6e4816478897b052a2542901ce51240333941d28e34a3ff1c8c183443f887e0c2a8fec019003e01ea54dc43110dd29f62288142942f1c9c3b749a9942e26a24f9ca9b14fa0aec4f94a17942e0aec50f5029a0521b7a8fcd1f91d2e0d1c75551fb854e461a8fcc341069a3b1a8fbcd1f1d9e0e6475351f586522c8a8f9c05323c911860c18460a3e311f43e4c7c90ef91166046845902853ede28280371f6e17928f7d1d911dd47b614a89969f47066c7d150b58d1a1a1485a45278a4e074a2cec1fd0b393fae3588feb0b5547ae0a3913ca39323f421888f49f4747248e64c35843a3e8a612cc3503b630928f4c50b20b940268e49008a3cf14fc29e899aa393203c8e441ab83560bca8f2c52703a9478e2dc8f50a3c300347ce51df8b72178a8d5c53b2355474e15d91d2a33b1ac48ce4db1a3be077c0ec8db0a3bf393c0ee8d8ca3bb393c6c681dd18c1476e6c78e5503ba318a8ecc8f9086a23f28ebc53f0a7a2b9a7dfcfbf1899447601b8f50a0d71574041906b0139368e02580491b452a26544911ca3ab1ac48c851d3824e455a53ac129024e29d288ed11d12b146ae35791ab05d932162fd8c84a3a3340429c9190a39f14e42d65155a2aa21d28e6c6b305d9472e1458934a3931acc2d54fe99fd216a28e3d06119b934460d186b50992344480151c58d66169c8e1c80f201146ee0bd818b01a946d617f82fd06bd2a2688e819b11b9271e54482bd0592271a544ca890576280a8d9c0f308093a86318812908e6111a74fc19b11c12a363cd87d293972a3415e82c913952a3650482bb151938ce2928e3297c30adc5f082b2917f228c45f416d95f605b41554831891a19aa1cac3951d3e)))) (q (q (ReplayFast.packedGroup 6 0x7e23d0c53b0f4103962dd80e50bc11e860d18585079d1d5656889e508e62b223a7c0370e9d1d4e01b80dd0e9f466c186458b8d52413417344f7a226162c27b834119051d1616389f68d93127c338462f99220d24762458b98fa13de1a4834f1d2d13d632b855d09e300c43a2445d99ea39ec0a48d56881f06740cd819911750f3e3598ff887871414186430385a604a48ac43018c5e18b43f042ff97da346c751839f1a190bf63648070849714fc146917e841b062c1e741d783423f520d6c7a70ed20dac537901682230b0c7d44027824a1122010cf6f0fa5006e0eb802705fa006c181802107fe100407b81110606008417e8401021a1e840d682ff0606432c01084f7004e0bf411683ff216e175410682810f323df2106c875081e0bfc18181ad084e008481986930602062c1e7886d09621a2c22e81130bee432c356885910e2215c42d82d70c6e083457d87530eaa1d3c3f3824b0b160ae41e18854881f008418181ad05fe109c0bd90330d06134443941ad804213c40d6887b09ea008401382fd00360c0c1ff84010223097408841ad881e21d42198865035a497227ac49d0f4113c6437843110e913ae164927682ef16fc795402189ee13ac27a84f1004205dc54d887488cb0b24823417785fe40cc34983010606109c0c583cf21961a0c0bd8da70d16060c232802110ea21c443686ad10d63c044258e45033a05dc094820b24ea0ad431b885a90d721d417f8303219640cc341842702f6369c0c1868b1c1e008427b8027045a215c15a885b041a05b40bb88770946212a3abc53b0d9d00860108872881f103c43e40258d6616b2010c0270042009417e801b0602125479b886a835b0bf417f81ad0ead391617f903306020c0c21381830d1611940a28e731c8a129c17e8301076939160138021004a006c7224e73804e0084012801b093e21aa437c4f709d613d4278886e9c8b1254435440f886221ca132c2d3081e09924fdc09713f51d5e7c8835e84cb1dcc5ae417785fe0c0c213818b060240cc34983cf10da060c345846510e217dc0898e0f04ca1d443b58757033a04a40bb885522a20f0a707c2ff0606432c42c4da7850245520a9c19b0252054a330c6310d5219826b3c76116c12b760c4869e83af4a24180928d1ce60c0494691b515ba3b6c1ce8e4506063b5c68f8035004213ac278801b037a3d9c11982551ace383c06e814701fe1c043a0821904c2098c0eb8da695bb0c0468f80350a0a3b6456e875c9db31414946830306023b5c68f84eb0f061dfc38488010e0a359c7af8e450486477c32b8ed89e57038410dc2a704363cac0e7528da51a140c777528d9a3e46d4010928d067e1eb2946c399010a00d418587830dee02740628f90a2ab3cfc8aa528ba0ae0452944c2fd1d4d46d617e82ff222646d293cc21d04f209dc3459278a36b46d4432451b8a0615dc391880a8393146c0e452878d1619b2942c3451a1d4a0e234812ea503119c1dd527d81563c7e0d080ca90c3068478f84c68f4313dc27582fd0606100493e83fe8f33069c17943c383f6218214cd0250f421f6a058c79905321e7c3eb80b1078549f608685f4a33f10d48cf4515812e145292ec2fd05fe49741ae527b8b220f1a339c0c30ce53fae2b98feaa4cf0a544af45c5824e17123bbc43505221dda814c21d05452a2e09e808e940f02341c8440788ae101a22fc48b08bd276e197860d205127264ed8a0713920b245454a078576281a921d1750c2e49a2402c0bd100947268e488f8a2db1aec8b65175a4ce348a84cc82f006a426288ac33d09da0e427e2c147013d3eee253844d0809384601b830a9c1b00ec03b4e0b817202d41c64dbf806a13fc28c8bda95bb3b3c1cc8d1e950b0a9c54281ec900b0e1436c47eb833a11b426345c58c6e17123c5c65d100a169a2edcfc501f5138e3068fba89c3445488044dd865248c225ec25b04aa1c6a124c04904910c9e2858f5e8493076403841c7874a0924701401188a6482a006c40d0a2e0bdc30b85b91c1a004400683270f16151c0e388010fd61f8425e85da84930e9c1248e1507f2351a124c3930492005c27084dd09c60c6c2848e1689c7385c1aa8e0a89bb13ec1d384dd006638541fb8e1b15ba384a26ec4dd1c2113861c984e107d6138c9298dbf1c220cfc06e8e131c1b16e428b8501081a185c1ed87ab0f521d1c40891749b7f0e4c7088e130026385c5808c5689c713841fb8e1a89c30e9c70a4249874e092426ec3eb1c29004e06e82fb0066012c1a4840d09c6138426e83270f1e1c24375801301f2024403644e381ba00cc025840d07b649f43d94249849200cc1d383931c2a38441fb80dd1c36384c6df8f4f0a0216e4041925309c6382c1aa8e1715bb185c56e44e385f6012c20680130f660f6a124c24909ce15641d383931c2a0fdc1f58c571c26384470d8b01221a0d5c17d80dd0a0216e470b8e0b1e9e103428b84e284930e7c1d3839324f60e9c70a83f701ba00cc1cf83931c1a386c1c7843d04921ecc384924295bb2b74211527f8726494a93ec7090dd603e404b806ca4f738547068b471c21199616585d90cc9402e15d900a8da315ec36881ce8b8b06742368f692102111a0e2c741036616ec06d87df0d8a07142e250458ee61e9c2c280ad208a0eda834c4b720d1441e2048b470809108e2dc80dd220d) (q (ReplayFast.packedGroup 6 0x44541d941c98ac604046028b7f173e076c56f8467096e12d45e381c904c642dc5c546c58ac611040808c0516fe0d0c56f85411246052423381890302057418f8b9f03b61a540c781bf04fa00cc20987011e5e1c643738bc70d8a2e2a18fcae3096612dc25c8311236e261c46988d911ae0c7c5f1492395c612cc25b892313ef0c4483f492386862caa220c923223e110459b85630a82301427e8619048a179432c8b289247447c22085630a822b7c6028467096606040c484b50292057460684fd0c3209144fe8a0108d617923cbc7090f2d11065bf8c0d174e206438385630a82091407d814902962ca21a1c343006e158c2a043438882158c182846715be49242b18adf060a119c0df840916fe1a540c7827d0ac6150460284ff15c60e4c3ae87830e120c140c9841302961b9c5c480db13ee03f41a18237160e1c645d046e78ac62b7c23384b7096a42da209c0f901f6035c06d80dd0466104c7898b908883158c60284ff15c60e4c3ae877b0e8e0c1419f8adf08821b9c4fb892316f6119c20091a91725248e287819316fe2c1c4918b8693ef158c2a08c0509fe2dfc06d8f9d046e08ec5ce46e795c6119c84946dd847e3eca362c263039111062b18adf15c6119c08090928327158c2a0819301ee1b1422091a90ac630145bf8ae3067e0c4436e8b9f170e13fc06d874f02962e7236ecae306220cfc07b86c5088246a401780630ac630141c989f70dce1bac36e87832122036c11b80fc93ef077c01780710a8a27da0c9c0f70d8a11048d48181031e2dfc0178563180a064c25984b70312261c5c98bab01b608dc07e8bc90e0e2f4c40c83f1183616ec5d7444196fe158c5718393096612dc8658ba908822f441888987181d1b168aa8563180a03dc5bf83d1219604040ee8ae307260cfc18886c521ca2e7a362c563180a03dc1e890cb0202012401781dd067e01c437081b301ba0bec3628ae306220e4c2208b7701062caa802d00508f211ac4dc517fa2fe00dc0188afea2ff2d0c0178b0c8433098c10c51778a0a098c07250e1896e12e4889456395c643842b1511f96fe2e9a889c521067943ee2069113223e43ea2b1cb7f0ac62e9a3a6c555040e01f22b1cb7f0d2a063c3a6827d0d0e06042b1474da2ee119c2c791490a121d328bbc1bf0202141c2c75165864e2b7a09fc4b7097204fa8accb0b068a2ee2589cbcf068a2c4a8aac4b3096e41fe4c38bfc8b43168425b84b917a62f1c1a9907f1619176e01b85daa22b2b8c1888467096e12d425c836706de01540119114a24700dc07f87330611444e20687eca1c30c4494050d38bc6137c3c850cb88ce100a85bd18b080126b629c853d135926564ca89eaa1232c0c0038b8a9fe71c4c01b91ae96ff3fcc1938b7f064e142c23384b7096a3dc40de801906dd3fce56f8ff316ff08cc12d824d15c6119c25984b72126261c60d8bc11726306481e8b7e9fe72b7c23384b7096a3dc4204836f0a1e43da220cc05020211040034ae39fe62ff425984b722551d5e2fd86ab0ead27de0248534895312a44ba49ef95c627dc23589ee95c711b423c8ae28e9b1d34204504d8092012c29a4439809610e27f9cc09074e2cc2203c453080d12262448ff2932b26544e748cfa312233c15e88d09eab005c7aa49819e622c8a4bfc9810f6f260c218897e8873103406e84390f6e151c3d49122a07b16ec28086570aba178c408903b842a1d045425033848a108a3c3c5070f0d40164dd847314b5032e3b888090d4a161c30090ed019616b27fcc475208d3fde31884730b153fae24a90929fc71ac42d649fb81560c9240ec47310391bbe0be857c8c2711dc4fd40cb8ade161c0d08f4901561ac425582d90ee61dac3ec86fd1e8e487426380cd01963db40fa8653005a0d4c0ee80830a321f9430986ee9faf1a047e5405980ba016279dc0971e753f5623a8f689fa306fc7c5852302013ea6060802880ff0f7c859848d00fd20760948fdd0f8220727c8c129033a1122192c1a11fad07be0f7832480c3148c290806100513dbe24284d102f642ca7a4c4751fd5149601780708703149490a401b80360e02320c01b0c813cae00d92368c0b006c302413b803604ea78dc01b24a904ce00d81329e33006c8b24f0180363f8a76dc01b20753b6600d91d08bd3006c2f44ed7803640f2565c01b15952bbe00d8aee9d8b006c8704ea38036434a2ccc01b0b3139ce00d90908b1b006c2c64639803618e233fc01b1e3113e600d8f1a8053006c014446f803613e20d6c46f0b0a15cc3528631035a20d432e45cd8cfe24aa227c5cd089e0fa2722c4df0f39383e1f884249b370e7c1d28d9a9457140c5154da789423fda68dc03506112b760c38adc97db067c17647a1852a1e82012c5870049092e2fe824a8d331a6c34c48318c7a20c208bc42f022d033e29480ce95f7068c9274aab8232496254dc6b5155520162c988048177006c05d4a6fa2ee102245dc4731fa119de0cf86f91e3a3d1c3b888290cee0bb243ec205054121ee8018f4903e91f6e23687da90ef1dc41764875873200d48824873834e41da438c53b0b5921be24f918087730c441dc486d815a4012435c19f2399219614a853b079d216e0c581f885330dac14c485989420434849485788ee411a42ac6c11f95212e13c82770fcf1a0c0bd8f3e8fc308142a745958b2a) (ReplayFast.packedGroup 6 0xe745f48617222e24ac1268b8c846b02bc25c8c1f17bd063e09f831d060a12cc25b898706ba02bc0c7850b1f2a081c7d2418f827e0d045b287ed18122cc42a3877917290626029902a827f2f3c5fe8189027e2fda0c4c18f179e30342dc819318022cc405791b717be10341fc8b4b01ba00cc0c483da8393076c8e4418f83922f3a0c4c0dd0012459c3d9418186be14842a7415f89d2153a09fc19307d63002080c5050db902be0808ba717fa04fc057861b181904fe5fe813f11fa076425b84b3130e12e44c5819318022d947d7835f17be0fac190413f8202063c34381810d2a2c5c8df8afd001202bc58f861b125606040c4825315fe056c585814711c102be08080af160e08d458b40af815e30140c98c0107ee04fc1fd83ed020200240af8ba9173e2cfc06e8f9d0a062eca0afc0af180a064c60083f7027e0fec8bf810103020fb4004868f0d0e06240af8b4d17a2303c19b8249158e15145998f3f177e056c0a388cb11a217c4231829513950cde0c98c0107da1bac3c190ff0a06304a0afc101032630041fd83f722fe02bc602813f02be08d40048b4f01ba3e742818c18846b002425984b70b9a06040c786870d2a09548df415f832630041fb83fb00122d0c0af83f50e021c0c3d486e30f7209241b6843b082a1c3c12a8b8a815f064c60083ed0202002429880af0a822b7c19b83f702be2e7c8bf8b0d17a208d41fa81db209a491219bc0af032630041f68337209a0d4441581dd0f061bac2924337806e00245838b15162e2dec3f983f4850716e425f4101831e0d0c34781890d2a0a0c12d81010e720a7c0df80190e9609fa141c18122ca06240ad86db22fe0d0c2a0819318021a3c34384b3096e12d433684a707260cdc53784ef05050cde60284b3096e035c00f83370e3247244c38363063a14d40ee8b0b0dce2c3219bcc05096e12e419f8235066e31fa141c68f03121b6c8b28193180212d40c0815b09661a1c33684052352129c1c9917f068615046028281096e12e42208a6f0b6e0a0c362833f046a0cd463f46c58d8a036c0048b8b1726185c88e4441872612cc25b84b901ae007c19e83670882261c38ccbc10dce2f4a36dd1650d1e1a1c1b9866d0302064c60084b3096e062425a815b13ee129a1a1c34304b61b6c8b2819318021a3c34384b3096e06040c484b50cda056c253831107d6261c60d8bc1166a30645a78b83181d1b6e1a1824d04b6142c8b2819318021a3c34384b3096e06040c484b502b61b6c33684a70e3229bc27787e08e33064c60084b509660d0c0c091650312056c343868f04b619b42538393027e45fc12682810012035c14186c516822cf45a9903d16751b1636286e717162cac5eb91eb16ed1b9e004830922461e0c0a38709107e2bf2362c0091fe62eda141cbc50d8a0a0a36dc18f096e1a5425c82a104fe3ebc1af858e827f0cfc09f84408687142c8b2868f03123dc40de801500320adc1a146c59732308459b91eb17090d0e1a1869da05616860ff8fa48687063c25b8695096a0d0c14f827f0ac7462c2024343831e1a548d6834288832c4c5f1833f046a301409f8b0f069e2f1a11ac33f069a16820e4c1930db5057e0c98c0107ee2f4a004c009032630040af81c907da46a45cc41c982be0724004823517322e241ce8b03039245940048b3d005e08cc7b88b8b164a051c5b891c1172d08d60af81c922ca08cc3478189096a12e422082b7046a3fc42858f71037a45fc00a80170032438411791ad17d213cc5aa8c15166e2e1458f8bd905ee012c1c880dd028e491c5f986ed10e908d63478189056e11040af82330ac63dc42a08033028e1a746028235182a2e1458f8bd905f603740da8083209a3fd4415469d839208cc1ce8f71170a2f648e08c208ac71a3c0c482b702be2cdc11ac2330a1e08d2220c15f178a143c119868f03120adc11a415f8392459425b84b50ac6462c2208541048e2ca425a84b7039245942b1918b088215041238bbf0b720bec60284fd02be08cc5ba81b50d3a1f7c3bc8f71176e20bc5e1469d8aba2f0a2b1c0091712091c59e44418466142c0e481bd002a43847f891651ee245fc2208247177e2c2c5db8b291772456417d80dd0a0a012c1868779248e2dd2220c2330a1607240de801521c23fc48b28f7122fe2d0457f8b4316422d142828345061a1df43908b530a0a195c1d2924d167507260e48ba6846b43dc8d64009839208d411e823b00120a0e5aa828315bd00260c98009180108d60e482330326300411a823f173a2f141ce8b0b005e1104602810103ba01245e0835300e21bac3c1882b07ee2eda220c50f037a00548708bb90a1e06f400a839d1616064c60083ed177e1a7434786871782104c1518b5b03f63f440ea4413869243ea1d9c899112a10c444e434384fe0a7a18fc01520910a0e1938bb4846b07245ce8b41064e15020e4c2831ece072411b82351681072611981c90a1606f400c82830d1e062415b91ad1ece2e241208b3c850708cc0e48283048a090c7d38b40850707241198fa716aa09045e241c98a82091412081c902022f120e4c2810d2a063c0df827d0d0e060479f82828327064c571834303922c3418884b3096e261c58b41c98ac6150456f834316fe2b8c233818f0302062434a8441020206fc13e8923029200cc0ae84130e023cbc18f86c50392))) (q (q (ReplayFast.packedGroup 6 0x44c23c3c46d1f211a5611e903c8607066c181451b874a146a006c3470019172601b85c88c8b00d48e043bf807e0efa321c64314311226322869484a31ae424440cf84a21e1a02ec05d019d08d60df823484cb11cc132478b8d4a1e2a1eec03107b90c0e25683028b4b1aac2d2451b8aba146a006c4fd0019021e0da8086948b1aac86649db93b62c8a332c6a30cc928e63068f52936329144d882c3147130361508f5500763e545c68b9c98133d347774c059b8238bc2ae8ada9803395c72c8e2b1bea40f46e34bfd9cce375475b8eb5207a381a5fbcbe909e629ba5f9c4050812123c1f44b87970e0ed25f4c3b507222f8e24583ba94cb341c5324b5b9dea377470a903d1ded2cc65ad88f8951b0ea454684c6941f2cc42a94291941e2f8c1488bc114692f8e50f82931539283e5078bc114a12f7e1c4838b09da00740ea4bdb852a245254cc295130529ee54c89f114f62eac5724a2f92ae24fc4ac89052506254a513ce511c6a0e8472644b9897210a20b6c16d12f5286e077818e9433089415949ef93de06f2509c9a7145e0b2450e49af98be0e9463349a3935e268a508ca1314220a2c50c49af944e0b2415d8a1a934726bc4d189a48447088c1584bd983360ba635482e897af1a8c2ec862097a70aec53c4b3b8b1a2cea59fcb3f129d2f46418814294a7294c6178397186d294e1d283991915113e22784088d4f26cc52782c914a500863538021098d2c1e5838192979f1adc3374bc9811a0e2a5e3c54b08dd2f1632b8c969787066c1764bc1851e0a544954bbf8c7a064a5dcc68d0cdd2ede73f8bb599ea0e947324b1f8d162c7a5bac48507112d8e6368e79069239ba56dc50323fe15da11acb630469260656d810b1545101e0c984b9080e2dd2271c98109c52ece340868d0b692b364a7829512d91d566c581dd18bd1b9e3aa86e713d611b45664baf82c2058c01c81329547060c047867e813700d404d8d1a94cb0b7c33f8029031e03bc13f473f81661cfa08bca95154629945548117147d27f619b89fc97571abc8e9442d885a48a42374ba997520a3c149895c97532ea44954b37807a3f7a08dc11b166d2ea614a891a974f0b740c74ba1918e23fc47684eb11ed2e7e3419178973b09f413f824d05452e660148b9781c603b42024b9384a610125c8c27d205209fa5c7c2b302852e3633f82a097172c8c5bf4b89862248125c3c39108aa0eea5c2c02f20652dfe188912a96f73b642594b77866200a25bac5670c952dc64c38b210aa52d9616f846f15c611048524b5ba3da25625a9cb5318212d56306812104fa09342714b4f969e3a525a9c39f1cc52d3e7358d5d020237fa5a6d25b130d2d2e47388ed168b0a4447e4af38f060c32227c44f08092bb628f860e9493233c471412f95e62bb4543812f149105b64be894302da24d25a1c96f129e234c2758966968325ec8e58950967f10d44ae4b3d95c609fa59dc56908dd2cde1f18426966b0f942534b33896a3cf2598c58f21b52cae35586269653141c25b85f4964b12dc25c8404964314849144b0b85ba064c0cac1951615063634b818d08552c7e2b486049633041c0144b1798c20d3c71a4b158d162c524ebc47913ad2c562b48ae2856b04e40c780eb05692b6600e8ad896270de436c4b0f896e3c5a0aec1a502b92c3657181929617190c2374b07a0d21824237464788f226d2113c227056a191c2374b039dfa186477c4affa25a35a257eccad196a0e5c657434b98c2393c1a58e3e95c7182c303846e95bf159c0c94ad98046048a563d0c901fd174e12985d2942f3ee467242f985ee0be47364a018d6e3b6433649ff848624aa4fec123031d27de27f8bda93df00643d949e39a2e44ba335c6390cd52616046818e888b00cc38386f51fb50fd606e83f5081a111438049238cb6196477e48759a9e0ff472947f389f2109a3f1d12f248e1bb23f0c2070aa91efe06e8147006645ec04f47b3888208b23bdc1b3036a360a3a5c35b0aaa081c3a547598ace0e423a5c35b00f91b462ae86d082ef3b8c7098ddb1cf205dc76747339b66364c32d8dae8e333934713865b1ca1079614481c103c91bce01986f322e51c3e09d837d011d1c0e16d86bf09691b9e23c846b13c504f609e86dd827200a2301d1f90c051b6e08c80f483cb079450b8cdc8d8b1814314469f8862261234ac3df218d194635186790ca21882347c599017702ec0fc421984720862343c1851e96391c2c983cc8c7713f479345cd8e821d622e5d0db02320fa22e4c7c50e660f0a0b9c03902e515060d38fbc80b302b40d08f1d1012428c7f140018002016229ac001211d0e060008380885b000421644bf80022b6225cc0010b9112de0009222896b000458c44b380021f8a231c0010f7d110600085ca86db000485e40ed800203b21a1c0011ce50b8600082e0866f00047c04321800218ea11ac0011f1506560008cd282e700040b940e38002038a0c9c0010d3d063e0008194827f066c15d907d1f5502be4ff89ee8013186c7a8400197fa00040c7840d17ee000409f8341032630041f683ef235230345c78101169500065988235180a14d409f84ff069a02bc01a8001061a1dfc3bd88010e8e2dec00491b909ca2e9c800839d049a303488b8b8e8013301429a813f069a13fc01a830d0ef61d1c5bd8ba10efe200400080af0012) (ReplayFast.packedGroup 6 0x40d46318d8f1caa339c71b81dd1b7d030e06181f88237420c08d880514fa2ab6555802890ef21dc54dcc2503be07646604a8d883e1592543c7551c711f9e21287e7084d29f60c983810c1d000600e801f14fa0002540cae304f129ee852873a94e700c40364a2989fe140c72f49d192d6272629d896c9353372462481dd1b0121de6758c2903ba32da3dfc18503f11afe798835e8bcb0a3449b45df8bca13642ef428795e203ea087c10f1631046e841859106520f3408d835f017a0c5c01441d391fa0a1c474405b8dbe1a4421284270a56016a08fd25b03a23cc40e9811f2451171600c83e88b6f1afc43143e581d608ba1bccb3f12b10a161498284841f334c1ce803b15b6081c06881fd05420a8c12c81bb041e1d2c2aa925f02be0d646088abb15462e3c1508adb03fa0a8c0dd8207041e304412c824d0232057c3a584e3073a29ba107c2a115b607f4151824d09c606ec12c80d301a20e7401d820f1dc247f43d68aeb171a015419b8d0724e61a2c3498ae3162a2aec1bc925308a10de61bd8a9a841f0a8456d82a3049a096413080d3040e0e7401d828100e6303478d8379041e401c7f786a10d0a16dc9188b3707ca018c4d183e722ea079c52489510e52066c43b45b795b6083c80386a11fde00ec06982a304b201cc78d82a1049a30341308207073a0a041f280631392268c1f381e70e4e201c7f689d087cf268c4e48caf0a762772137c1471a2d083e1bc803b15b6034c151825900e63c6c150824d181a09840688207073a0a04107830504de04ec0c78aa306d20f941f38671138e42fc54643e788ce1234546426f86f20a0401d839d15b60a84151824d04b2083c59b80d300e63c6c60681fd09c606ec11980d104de48c455d91f3216a0f9c253808116b633e468d912b1cf109be1bc803b073a2b6c15082a3049a096406980731e363034119826107ca2d6c137867087cb39e473e8d571d021b1c6fc426f95b60a8c1bc803b01a609640398f1b094e42d4140839d0542093410783eb08ce2a2460681fd09c606ec11980d1040e0f941378aa314521a8465a8b8b2392262451782ed107a1dc4488812f101214ec01243e59512034c06882070076018c0c78a81162a2e740df83e5239226240f0872b0e521f643b88f69239a25621f2d2610f7d083e01d80d300e63c6c606833f03fa138c0dd823301a2081c1ae831d1e6232b41958b97080a1024227802907a2119c4028ae308de2e742db8b3507ca044c33686a1041e39e4895924324d2399488e8d56841f2a24107912b2486262447089a912b22ab42e28a7293530bb415d8773150e1f647b4420f9512302410789a914f635dc4f84cad867a13b486d8aa3171f0e24532c405089a10221bccadb05460964150824d03760e74188803b01a601cc0fe84e301a20d741da8f31182a2e74532811906f20cf42778a6e95370e7454d8f71049a22945c74a9b970e139c2798f5f08a12a3654489c9138e2a6c656883d14a22a3268dce7f074e33d267cce8f1bfa16ec67c4b5b894e271c0578b5a99f339c47468d971ba23a3c6fe8d5b19f23a2c17b8517009a14040d9855d01b600cc7bb4ab99cca373c73f864519e927764ee8a7305862ae2606d14b0dba0ac23dfc207018a1efa5eccbd9152a0b2c4e74adb873a00ec7ca807700a2013c15082a3181a49cc5aa824d04b206ec3498b1520b6082456d874b173d2b6e53f8f550455172656d8e1d1e0617246bc4d17806644f2669c2df054108ae537822a82e71e8c0b94a91952614ec5484bd9858e0b144f54a6393ca2b2440e8ad0947b0b245ec4a2194c628f40e08a20995f268c4e4853b13950c7e7d08caf063d32d665a8eee997f36f46db8dbb1a7a2e0c65f45e98bd216d265acd1f1ad63bc45c18ee2995f00e40ac81570a692a7e5cb8a6e950304ec5e44a518ae6257a522cf47100629124e9c10d1e351efe4d48ee71a461efc6b749d193a629241648a80936b35046b1864519611d163a28a51136a0b2452c47458e8a2a7c16589d08e8b0b143a24cad907a2542607c495077527764e589dc8d3f2554218895c88331a7c4c8420f841e13143ea87b5083225525dfc183181d114620484510809089e09c8226974f0b7c07590ac95ff1a4c58a45af925616bc4734afd8166409250dc0371f8d03ae0758a1a944b23e457e88c6944728945114afd91ce23ac38588fe94672bf457f839f074a3582514c565071108ae2028409220e11348d840ef81de03ac5d3822a927728a48eb8a330a7228d2228c45107d10a16142893a95bf1aec5df45658aca2b7a565cacb2461278e2ae89e2991706947de4b4b97522d2a55ac0e7236516be1468918885b16bc2164a258a7e289455a4a23944a288a63fc67b20a530be0c68b06961b0b7c5864c219cf634840a38d6c983f34b40a38d74983723ec931899a983313b42738550982b182c3068ae306ee0cf2609cd6b1a3e051c73c4445828e1112608d25f03122b8c5ce4a5fa4be0e420afc4ef02bd281647582bd11fd27061648a6a935b297c15d89c0935726b4502853f13552af6888825e95772b2c1e64a2994522af429d8aba959b2b344774a258a7a14e45124a9d95c63b6a4facae9153a0b244fa4a7f80323e3a4f9c409080a12141f449a994fe27cc29d89a897172cdc6fb83571715168e2d1892a981f05ec0ad4a198692)) (q (ReplayFast.packedGroup 6 0x17435e84cb243e15f40bc8fcb040a167c41080af07f20fec901825318020ac458b894c815f08144108e4b0a16081402e88210d7a132c24a857d02fa05ec0bc81971f9616c4103810724ae0fac1fb9253079a109c12f8549015e082c1bb8971112202b44a18973126a2eec46a41078a16081402e88210d7a132c24a921f0afa05fc2d89203162e25842a4835f0662272c12f840510ee4442057ce75161649e4307408783a616ba02ec1ff040a01740439253015d036655d838c815f02bc7258c09240902be4c3925b1042142c9018553166a2582043c08700ba0814057850907fa0fcc92b85530b1e147c21289871ee2094c119827910423002057c08700ba08142cf850b0aa6147c29084f7159a13dc52483bb19e6261a043c0870a1201742a9851f0b1e489c2d885b3040a0c64057882116962c3413e82791db6062c08e821d0e1e21bc38f40af810e3dc404380af075e017418c92570a1208140b1886f1c96154c28f8b7106f2261c0c1845f084a0f4406c898f0c5d036653186e7107902be02e92570b6214241db83eb023602564c38e4a810f017410281ff2292021c4108acd24b613dc290833b0aa6007c2838a6e810f0eec83d84a10a1601742a9852109ee0eec2338393040a167c52489dd06f220f48a9405d840a07fc02e80af1662208492d80952392021c058c31102ca4812043c207040a220c0d081ff0b6616c42a4854b10422d942ac84ab06aa0cfc23383f9191e2fe47618d1f1bb635ac2618cb3018e0bdc02585450fa21b84923808701b21b5a04ac1ff040a02bc410925b00ba025408380b102cb3bbc68f83a71dd5041e02e80af03fe0814410925b012a16cc2d885490a962d9416f8b4b020e15941fc83f707d6097c139859b197e0764647410780ba02bc0ff82051042496c04a926100ba02bc058c205171102560ff85b30b621524103854b040a20845b284f316962cc41aa8b7f07660c5c04a80b106d2041c3db9083070a40ac556410783421f3c6488ea908ea1be43cf906523022f6c51f40b1840a2cc41c98b4b0a92152c2d885b303fe0f1c4bf8b3b10ee22c48c08641217e041c6484095840a2cc45bf820707660c5c5a5823303fe16cc2d885490a9620845b28355060a119c1fc83f707d605941b4825f043e02543db9083070a00a204ac1a1015a02c41d580950f9e325c6468c83187a16e41fa47cf83b214b420ccbdb120905961028b3103fe16cc2d885490a9620845b284f3078e25fc59d88770c82041c6448c31073e3252083c1d9083228bc1b5852d17b502be725854b020e059402e8355015e1cb45bf40af862e3cac7b89181116202bc396ce511c9a19be1d38ce4815f25dc0578e4c883f390c728839b1c99059602e83f906aa0fac0b28b7f06ef318471f8e491a9e004c672416580ba0fac1fb8317020e0fe41aa854b1e56109c3f9817b14023e6c253411b963e1092083c31100bb15242a585b10b6608140ff835f1e620ddc0838821240a2d2c92d8b6509e60b7c1af85b10b6606e479b85650ace046c889805d003a09dc1c5825504a62992083c107144e0ddc1af85490a960cfc2d885b3040a167c4128a4922560ca40b287cf096619bc20f833107fd05960838a2706ee167c19f8205149244ac41285490a9616c42d98877163e12cc76c859f13ba0cc42048165021a233a198c59f096e27bc237410786ee0cfc102859f240629240838ed91f32128c2f889dd11aa247c1628950820f07fc1af8377240644ac2cf833f040a20942d9854b0b62152439683290f9e2c1c198925b13de272c01f8f5d020e04340148387094d27be4ee90a7029e25f44a182bd12a11cb62cf833f06be0ddc41292030a9616c4725912b0e5a2c7c5bd472d8b6616c42a5854910ee480c0ff912b24b60cc458f84b30c82129c3968a2113de3c4448f4a21821a2af4202472d961e3d9c1f681b9085205ec78d4377877607fc1af8f310a92152c2d885b3040a1cb44108b4b05be496c5b28aab076a15941bb837f00ba09dc10e8255077e2fda396c49f0e5a07fc1af8f31067e16c42d982050b3e20945104a499c6e318c72b8ce70a36371a510c3b5072615242a5833f0b3e369c5f189dd13462c2c34582b3056e3dec8538183080a272c20f918b04ed21de16e8b0b0d162cec22082b28e5b127c0ff835f1e6215242a585b10b660ed439682df24b62d94279856506ee0dec60a805d002a007c13b83e9214e2e4c7c9472d8b3e16cc2d8833f06be119c102872d104a0ed41c985490a960cfc2cf8da7139600fc7ae810710ee11bc321894d93ba233e4678a4912be0aec4a649dd980a388a43bc4f306fe2ddc43b49cb964a101443b8a8d08dd1cb61da833f0b6216cc2cf90a7104a2ca44528be30e5920965e58b2716e62ec428d8b048e5b081454485d50a92152c2d885b303fe14c425b846f0aca053c2fb872d1049209e4e589dc904b267c4ae88cf1506162a396d1090c42209441387d90e5a1dd40f182ed098e28824d7c39f1c850cd6146893480bf017c19a487788de2bb42b24755a28621dc3aa89af074a07746c84b358a4213da58cd08120312bc61e680c120552bae25a846e95c314247d2452995c609f219acf61066a2b84294827c95b7476c5758adb188d166e63881d91b29030e2cd80c295d7076c0ec8c9a95b7077c0ec8db894fb318c72a8e3706a2) (ReplayFast.packedGroup 6 0x20c68548db91b6373c2ae8e7e95732ae47018b891d591e7e57f879e97131a546e948db9cca236c73f4b7f9cf63bdc77a8e150d2a37724e5cc8118f60e7c616444f85be064c227811913952dee27f83068f670684446422984521eca574c49f08112b3e636814718610cb600a801f0659282656788d0937742bc5048ae88d4726e44dd465d8d46197236ec2b122be1b725bbc8dd21862382504d0af141211dc57a4b7188ea11ec4dd4b6d891e22c25adc32b1575022e0458aba969b13e42134b3f916a468a582c1db16092cd63588fe496530304843432f8c120cba56fc2db15bd01662c28058963f1ac494541c5847e07124c0c18b13011d5e257875683df0bdc0f745d387fa174a072c50501c92c765bf8986951b0cb45464b1b8b3614a242dc22115c609f42cc885a865b0cb44e244f98306062c27c4b1795c62c2a58acb0f029a052c6554b13810644147bf81ea820b042c082802888bb11746104b0f9a9638b40a48cde9617166c13d4b09865219ca583c03523c52c1630c863a95db13bc30390a4932711a44c9422d8d0608b256dc0fb155f3ec42ef48bfa34a22d48d3451588ee145245ac61b0c3a3bea0c0c18106cd08de11b8aae915338cc212432f865e1092451c8bf114622d415d88a8957b26a415049b994aa11a423b89b8956b39e473e86171d012ab677b86171de50f1e1e58f31078d1176543845c954700648b484ef22dd2a6e0a38d22938b27141e6422985ba08a254cc977086a25ea546c029138a2c4a074c3ff01d20fa2527c911149e2452543c14b029a32c2074c0e908112a0e00a8f9294fb3c044f54287850e01c253cca791d1235ec11d8e1e94f329e4123823f1bf529e66a4823d1ab129a6247887294c3005c0de4a4f88622432526c2db15be12347cf41a98352126c75945cb89de462c2e54a49949a293c15d89b2878f0f241e380c123c928fe25181628dab1b545b349eb830a05f40ad49cb956a09fa4e0c14122be0e3a157c43311b109ae135826d055e2b740c745cf8b9e27048b889ea93830b2c15f8a78932b26544e589c1054a0b0c4ca4a2f863a27e2516cad3059627a2030c2b103060182510c99f08f223823cfc79f04fd282e47f88f708d623e24e2c0bd1f510ae615c89c4940b3bec7578351192d056658682a082af05640ab818e9387270c53482c314c106468dd8191203e069478c818e89f3023c27c4a0181060f724f9c95d133e0b2447043e585ea0bec75242af831e0abc1f249ef828e34c24eec0bb0411272e5e98a94901f203c8e644598d0611624dac53b1e691efe32182b10b321efa22cc68b0d262c1a078c0f108b1203e40785a88d2f3f9c107422d8d161a4c34b8b0681df03bc11649a98536083a4a6c29511c117a62f485768677012428c833a8d5b15742ad8dcc8c3f1ab460e86ad0c3d236e46d9146846f08dc12282391a8908de6af82371c01236e01b8031187521de31c866c80c3457c158818500c120961108a8084cb099444147cf9cba398432c8e5a851324fc144892e8f3f062c0dc8aa28eab2c2458e865716351a9e5ec86a68e7b11d401046f98aba451a307c08b071d17a6391830a8b5f1adc2f4459b83162a8a2a2c441096e097a261c23d048e350a25cc68b0a5d117e4da8d70885f2c2c34590ba8833066444c4285834206744404087810e0a142d743ab929e25642178954863326344cc8431133d05fe4b89039121101761d5805d063207fc798820502fe0fd63018acc87570c640ff8f3100ba167c7e78a4900ba0c640ff8f311f9e047c0bf8987204e480c4b0438583fe3cc219dcf850a850cc62f385ed08dd0c6618c805d06ce08145668edd03fe081418c8821040e017419d83670d7a3f2c8138331159a2d2c93c8e6913460dde24b918086632b6c54d8821159a4814132925b012e236421988e086330cec81386bd1f9601741b3820503fe167c1988a7d040e0c644788a2d143a22ac50589a7012e1abc5f687730dfa2db2198cadb06320cc219dc05d03fe081419d817f06ee2b348f78edc86ef2b6c5a68820867701742cf817f14fa0c648f78331950e26a43aa8a29060e1df4390875b18ce36440ee8e5e86330c6471c835318bd0c661a6834f18c905fe02e8366823718e47cc4107940a23b2057cb2108de181425c405d815e3dc405782051696480c02e86bd0996125410280af1696046c90f8fcb020d046e58b8e4a820f08143a2859f13b902be02e86bd0996121424a857d02fa16c40ff80af1e620f345ef810707f20d7c27b8f3712c1041e02e86bd099612142be817b03fe02bc39d8675023e148c0ea801f07d212542d8817d1e620f345ef8fcb040e06fc90f8467032e081408d8509020e48140bf820503fe081c132841903a62eb439e852d10ee0dac4678f3b11b5041e0838e4a823727cc1af8ffa815f017435e857d02f602bc13b8253015e017435e857d02f609dc2658485040a49cc7b08aab07d209f424a921f02fa3f2c2d881ff040e046c902821d0a16095458a840506d2495c1e6831902ff05fc4414319919e074c3e78c6c84cb223414a889c83a72a644a9417f918e025c5d0411b9c9602bc02e86bd0afa05ec13b827d0a3e132c242820524e63d8455583e9092a487c0be81971f96081c28582550aa610141aa8f65020f0ddc4a8889112e202b44be897311aa09944ba40af8466))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6008835900f109261a782488ecb0c2c392c6890ef91bc6541902a80df01bc00583dc8ddf0d3c2ed469b8a82083a344c0831e521bc4390910101420b0c92645e189f6150c3fb875a8b97172c16582c91419172e4d082c713490b3e39a8765059d167690484a31ece058a261c4c314e2355228ec4d50f322d2a26ac4a3230110ee51f83fd2411108661e8c31192e2e0c64a44078a060112143c049050d10163348667096e2baa1c8c6af0c410d0e51f920904ba3e9a183c20705f701f402e42e1a20a1ffc926426b8b0a161c52340ef84d603ba134c4e909ca09a216ec011050700ec03c418785f60a0a04dc09b030d0ad646d886a84cf0da481742018b76036c563418786523aec37783cc81370ca434286931ead00e6685834f186d004600883590fc10046008874b00722bec90140398022080c1078e4b040e057c068850b1576417404d82030aaa01d492f8039030e1b0c8958c2f0d8a3cac325920b1515061e103850b02be034455d809b01a607f40c48203041e1554039807524be004401c853100c6401c80a84cd0d021a245ba897911e225441008029056a061a100c20312a2081c4bc8a8b030f079c7138b1b0e4a27d44d689b11e8e1d44133409b8406083c103855500ea004401c80d10a16026a0b9c683250d026e7f7820724be057c2a78abb0a3e392c895807f08560e2427c4011807200441019204802300e43a580d301a220ec79b809b02e606242838281040e15540af925f2266153c82e8abb13da0e341f6851f065e00440c78ad903262a0433490a682e7141c79b883b0502081c10090b914aa497c410905d1f4a0b84540409b83fa1d2c79b828101a60344103818902be026c0b98203104105ce92d8ba714ca135204dc1890502026c7ad900710422d2c341825304f1026e10380d1013647a41e6409b8136081c28f81238a16153a04dc74b1e6e081c92f8039071220ec1f78555067e30242988425239212341018c0924d2186c79b83691076026c14783ef1eb249a4604812302e63a941d28d1c82e716e42f088190f021ef421d8d0f105e3a5a091cee91a4a2c1c756409b9466172c1f78ee91d9216a4206880d154227a451d40398e960ed434d82dd030e026c039817300721d2c06980d1040e057c92f8a070722063c0118123202629bc2838fc11f4a26a48538a80830f081c1a1409b96461a6c16e818702e600e41c9874b01a60344103855524be281c1c8818f010210141f684211fd62ba410182070aaa0cfc92f874b018a083c361882101360c1c15284070a3a1672183c3071a9a388c6708dc3006626fa04dcd531c5e33b40a3809a860f140c18387790f06085437b86051b8233249288d3e8c0b15740f64405840e497c01c874b084a1814283840485bb122c0c3c74b077505ce01c80d305b6061c107817302b60b720b9c2db041e0b7c57e403982e600e416d820f114a0b7616e82df05b621bc41088cf173500e6101803886873b8460c83908073034c0fe8189041e0344071817300721a6c3a5850b04a60eec1da8b2515020d0c04689fd0c0a33ca022c035008a417a04dce3b013633b21a1cb8706852c961038c1906fe01cc01441738e96034c068817305b60b7c14e8afd9efa2e8a34dc0d1040e0f3459c87e10d3203441e6807501a601cc34d874b17312bee101820e95bb359c5ae4025a38600920d1c977034625421d0c3a11d61198e354866294a31a145dc43a187422dbc75a43a187460e8469744d1890a0f7c7b784d10d163e1a11fc23f17c90a1e01782868b97294451943998732367a000c405091a172c0004ac98ae6267a322c1470c8904262c38c16820706940b0810302121c8a55ec8d30592253a548ca91219e307a548cd5919ee052474248778d7221da539c67d1995294e284831a9493069480f815a9467081c4ad49f1828e342a3a1c743216127a63d38afc844f45f411347239d8a055a17fc2ff13e2091c519463f8c7e1ae433642b98d4e3e245248723058a0ae24e5ca531395279e6208b2a9357076c6c9445b811a116c56e49a79356269c4f4853b13cd189629c862494bb394452ccc9503be3be222dc45b071d295e8b68bd0937349944dc8ebf0a023af24dcc4fb09fa3b02391d14f139d190e0a786428da30e5c368457b8a0215ec39187128c8f191c5b889b88c8f29643238a5693cb29cc018913a86072a3c55f8a4113ca2b241818ad094b73bec6ef8ef91c2e1a5473e4a5588aa2f22500c503140127c65a98bf093bf37ac69a8d7f1e12388401991fa93af275c75e83a31e09275e1d383a51d7126fe0a38d32860702cc18149b9937e11dc52e46a393721a8c52a48db8a72485a321c64308dd21f65118a908907052424146a38d4611c452d47b395f61eca35fc1890d7d035e06b879e8003000419e479f840a0a8a2e4c5b30ac912e657d87b312b1117e4eb89de889f0a148de4409a44a0a144f842278cda12e443b40d7837621f42a4811b04b21014204824d0466167c19f879f14ca08140ff85b30b622af4150835f05be138c1c28b2507d2113c23780d7003e089c2ac8c150b92405422f88cf11b5117e934845f1572233c5da4ab99a4a35c40a38e7e8b933eec0a285c9225649a422fcf591572286c22f45c997fa30242e4479f840a1e7c55e838506bd21f61b389a910f91e7e102824d03761e7c1504b899bae) (q (ReplayFast.packedGroup 6 0x93468c43239da20fdc1f58efb07f23b9c6b78323192639f41abc0dd048e449438e432387260fe46b783eb1dce03747769253067e0fdc77d83571d8e103419188110e3a39f21f3c34f0ea50926018824887cb0d2421c42d58d720b52114c693045105ae02b816a84470a0428e41398272088a1eac4bb0f650f1e0ce841885bb0d6416e43c183422c7a1d4c393217d0e1e28185e8831b0634216437f829e270219ec50323c2279219cc49310e50b5631e918e81170e3c045838884ef1aac3528ad284e306640cd888c84d72c545878ce9028e354202fc05f1645095e06686ff1fc5094632a82e0808b00cc18587830e12011400780f880df0d4427f806e80373cb400d422d8b92497a08ec11d04ed089e32d8efc84271a2c3498569045907be2548475132507263fa87fd042a1e0430280030eb904f67d2925f150104967158df118ba362471484131c49048616d82df10422e8a077c7cf1c6238b432a8e2e81d718d4109909c81a700d41e040d18b7207ba040d0df15d1000657d800080e727c46b2404d87ee0c547958227094d003622080ee800300047288073166e013400080111be6339400680c51ee208cc7138dc5054e15744f180332216353c2dd8f671ca500361d38e4f1c9638fc72683f71ca600341f58e4880e700040398ce480eb15743c6875a80e70004008833f2406031403981211c6901ce0418dc4809b000406980d100e601d400880c5067e013459b8125010200a40758b2701062dca092d2031c6a3394090ca2921350136000804d24062b047b882531ca2480c672813b074e02761f58e4c809b000419f80c5002204847288d8d1c7e33947278dc509f606cc28c82f7009a020c2ae8125013a278c83587e30dda1bdc15285470fbe1e0c1df87ed07aa353c7088e490e320fac71a4125806a00cc71a8d4f04a63dc2090c1fd067201d403980d101a643c40fe90ef027a0484092902d0a563a8c8a58f31164608cc2898203000200447288ce51c9e37147138e4b1be613ec2ae81c9054e095c58e8e49074e0fac1f88b7e8393081c80a8fef07cd04f606981fd21de01d4816852b00e63a8c8a590f11e622c8c01184ef09da1394000859b162e20e41f483bf04aa04ee7288ce51c4e394c6a78b831c9104960fe8f3100220d72090c0eb04e2261401440ed9ca226bc67240e388be2762000c20301da081c60d80e312ba034400081bf1696208414081fd0442241481684e516b6074c5228bac81c703b403a807301a62d2c14a80e313a62382071c0ed052a01d403980d101a60a048998821040e306c5a5800101c604844c584af0d660b5480587730ed61da409280290cfe3a8c4b185f70d06182c4c8902d0c6e1f942c2898307960da42be87db166104961038c1b00ea01cc06880d30002038c805877110121dcc3b4876b057603b414a8281226620845a5812113161acc09289910276081c60d86b3052a1c3c04792050706215c0e98b310b0a16ac1288ac8824b1d7c25782d5104218dc66a820b024a166c1b487db20322cc490f899e824b20848998281031e09ec04685f7078e1f942c281d28243183438d81211d46082c0c78839024a04cc4c8813d11c103b603a807301a2034c0718b4b040e306c4109133050223b407688f50c1a1c6c0908ea30416063c41c8125026623dc463813d8c6e0aec8058761055503b60fe88fd0bf612bc1038c1b0d5623b403a807301a2034c00080e3037e2d2c41082810442239481684e50a562d6c75188f303922eb426a8f47118e1dac80540e381c623ac5a58821226604f40c7914b0cfd038e5a58821226609b410e826b0052038c07681390db509ae5a5914b104100065a58821050201cc03a8aab0052452c135800104db252c14a893e800309ac140882100023d841038c1b05aa09b414a926712aa18cc3ab82950b0a161c0e980c3120909b6000899f03fa2574319820718361a94135828110423d845ed82bd1316161c257826d105a20dc3af90eb0eea17dc78a827902ce4102136c28110423d84135898b095e081c60d8587057a1a94069826d03b60cf4598901516be2384902847b21d10cf615e8633200621ec3b5816f0ebe43ac15585f7206109b61038c1b0b0e0af431986a50002034c039833d08ce09b45d7865f144215cc598901d24090cf61038c1b057a43a490282071836369c74f802484db119c32a8baf1d3e4712135c8fd11da081c60d86ab00ea0a044108b4b155601cc01480011ec223d425785fb039323fc5a582071836208406981fd2296239408388eb0b0e43ac3b5882d2016400c4638b31175e126c23390e9240900065a588210502000427984e9104900065a58281216a081c068807510422aac03980291836034c00881bb0fee00042f8817280030da45a581bb050213540fc864d10423d84119833f04f20954129867108ce000443b86390cda11bc5988a890d421564402837f070e0cf4902918b1ed21dec3e987d70f362024136830507522cfc13585ad16b20f9477881c91b690f962ef881110261d1c5828d83030e36aa136d17524d23d641f28b590c32177c40888130fbe1d1c2dc8b051b5500061408821169621fc7b0913316b614bc59b80008443088457642298d0609b411448db91aa250c15d895088b3116421247f78b362bfc13e47e1829603ea3dec05d0aa9154629083550aa1) (ReplayFast.packedGroup 6 0x36c01780ff0e021d0411f82a71bd503c603a804d049a03c462c8c750d2a313a078c4e5005e14040038075049a08cc73e8e170cae0802039c24d09ca01cc00383930e261e0c38487c5046601d412d9265009a03c462d86ef1c3903c608b84e500e60e4c389877d0e421dfc400823301e1045e2728073000e0e4c38987830e121f14119807504b64994026824d18aa1bbc6fd407380ea096c93284e5060a001c026824d0466386c5028138800f045c039823304b60934272804d00ea0e4c0a58acf000e0d440b48df902023a020b4c77f10021e0c38487790e82051c693845119ad052e54d8e7c822f01d402684e504b609640a58c33022e0fac73e81471a5634d41ab8d36829709640a58ab900ea0134272825b046613ec1db83eb02b2051c6938c3106ae34720acce7719ea3a0455a80330845052e1d7845c8233036c893407384b6052c686824d1c06052c678825900e6052c6788393046604620a5c21b09c9045e08b814b029233ea08bc9ef1d1501de27c842b24521a2c59d407580ea142c290855304b601dc03a8521024502467788ddb1c263bbc34a8e7880ef0c4406b407580ee0c4403a824d030601dc158820f03fe08142d985b10b3e045c021850b09ca096c12c823305021b244529027132a3a040ac8e7b09160ebc1f5927b05f22d340b48091031620f44e7887914d6162454a418b95a22a3c53b8303157e2b1452086a914c618cc20b873e82d305a40d0830282b3409c23386e708060edc22b837b02b102464528995204e167c1c98233050239ec24583af07d639e417c8b4d0756062c048864f1cfd024635482e50eda205c8298d130d5a15dc3fe870701f629d4048418b907a2b42048ca3d0d52140435691570aee00cc04887f5038a37e203ac24d03060ac410781ff040a081c2cf81170a620e4c12d8281031622cc42388ab116e212445786c9114a409c4618995114e2304354863315ba0b9c20784790b160ba42dd876f0ed61404393875f03c641540e18074844f31c464f86571939060e0c1820f8aaa062e1888076830701dc18882050306142c126818a822f142c126833f022e060c2aa82050317283c1504117867e045c0add0270aa9045e0268b63022e229412d86c9009a09640ad862f08ba248c471415b82b6167c08b88a504b61b241c984e5049a08cc140820f1a4e062c692420f828e11143b3820f05a2089c77b42d18316196477a420f9406471c168418b8cae14042bc87fd0ff6111440085e30b7633620adc33f0aa9045e03b833f114a096c364848b092a0ebc1f5855524f6096c285824d15de0814103804d16c60cfc14085530a3e109408b868117aa166c4e38827086a323a08bc50b067e154c9138205040e07fc158871f0b36271c4138b0d096a1d54830811682331474666407784b2096c126804d0a1601dc08c853105020d7c91391490aa6147c0c587030536056c27b900f11a6056c10382db130e4304364820f0c950b6e5488467126625b42fe844f12d1062e1af914905420b7c5918a0f02f6062c54f420f8372457c31441f983f208220adc1a702b504662aa83b50776046416d820f0a16153c17884b508a6404c38f4409a4d6232208cc5550a163e948f4854f02be497c026824d05422cf40c5811923762d6c5f4801713b9083e1268077056102361af855480ef01dc04683b480ef0614285804d00ee13cc5c383cd06be48d203bc50b030a2aec5c384ed0aa6497c12d80d6809b00ec0dd804d041e0b6c102820305de015403b8f550a6a013c204874b02be497c55d8b8688130134107820300fa0c44107820300fa01541ae43c99a06086e0a38e64831b066c8a8412f8ffa2064078c6570a02434a026c20f04b201344f5818d00763f7c07883c9177e06ec0b183eb084e119c247831b202a1a6c000874b00c6093412d823303f6081452d8177163a262452783b3239202ac29d8325025d03c6026818d00763f7c12c868702b60bbc107404d837600ec0c6831b0002093412d8259009a0dfc10782db05de3d5453f8535028603c422a8402809b06340dd803b063600047ef874b1352018c272824d04b6083c16d81fb040a0bbc1788f5b00ee3d5453f8f950a6a2ca452b8a5b009a102410d8979093714ec478421b946a26ec24d8ae4809b296c930852b0c2e086c4dd8b7f009a0ecc5278989015615cc1928af484373b4c73f8e1904363782295ced51dfa0e7c69344df8a56137c2bd45c9828e00cc06d85bb054e3d8c07f45ad81b600cc0a39103214203fa228c50501b616ec8ad418d95f6083c0dd803b04b6096416d820505de0bc403e805500ee29fc29a835d00a2057c92f818d08a1015601d8055245e16ae00080768273036c50d4061827201822cdc9a300d6228a2bec6591af9139627282591ae114ae28085e31f6a20ba272c52b04b609646b984e50d2a3502295c259049a351a28ec6570a02157492687f50a2708543a085bb1509139612c8d568953000403d44a7866e1eb224dcae714862b5c5338f6901663ffc5b444939e8e1d44420445f9c7a076c6d041f58b0e07d221cc6ab10e10e6e691839b074e0fdc779439b9a460e9c77d839b1ade0fe4779439b873610b61d38ef307d63b9a1cdcb831cf90c8e191839b1da1106606d85bb23410e6e1cd839f1a610c8e768839f072e0c8c684421b848e036c2dd821a8827))) (q (q (ReplayFast.packedGroup 6 0xa7607f8564853303fc29a427181fe0e02134c0ff097d096e07f84b684b303fc25a424d81fe12ca11fc0ff088108b607f8336845303fc190419381fe064a0c7c0ff031d089e1a98ede843742cc1ef8460841f03fc3d78321066108067b8805c83db082c2ea80f702b1071654e8820838721f45118a1c832b1a2c0ca41b7a33e14e453941b3833625420c5c49902c505b60b6891e830f2a644b04183848e0e9432b84de8007000c0f64169800e09a40de4159800e097a0aac007200104e62c890b915e104be2848550824310e449540dd88e618c4094819b0ee61db43868769102e054c0aa9017088e198c74c80dd0de5046623882988203234c86888dc81ff446c09040f984e22822069c52314f5033e3598bc280e708e487a404d800e3dc2022c0070e7200648d640398072001c7b88eac807300e40038ff1192900e60038327053a3e4c00c8f7100721e7c8f480851e7a3f04836852105462b7c1b78b23053d00e600380451ee20c9c0808007008a03fc0398f930056142c02685050072091c28f91450bb5013670d8def1e060d3c07c4045825e001c14e8045009a3bf2022c0071f260064114803981fe141401c812f000e0c9c14e82f500e63e4c01580171ee201146dd8de71d0e06cc0248083048e034c5f78393074247dc06e822d168e3bfa022c5050baa0d3c37783e7008a091c741839305fe04647874039825e001c7f8829d01fe01cc7c9802b1ee234bc01c8cfd19a203e466d804d1a72141412386ee809b001c7c980190452142c02691ad019e2cb452892711d96118c0c281f881f3036c11d80f90e9e1c0426b84d9207504be0038f93002a142c34e4119845a2d1a07fc3271ae102162858007010903c64b0806b112102167e0869924be1012039c3271571013611485c7019e19a433381930b1a2cca003c23309ca01cc06d80f101fe04bc0428007058608fc3a48707107d001e02681391d5a05a407f812f010a196409c81190a1603c42728073000e08cc021831b06aa0564766416981fe04bc042865902721394078802f00e6036c0db8233063a0bdc025816902b22fbc69780831bcd05a6078804b05ee013409c84e5005e01cc06d81b704662e245f74085827204bc07f84e501e201cc119808482b300bc06d883f230e1c0415387a91bb237a420a83eb1bc902160178085028e47ec6684085810a0a9c6f0404d81fe04bc02681190a1604e4182823309ca01cc078802f02d20cfc0ac855282d314148ae41598a42321a09cc23309ca01cc09c812e82971574289814a80eb0e7c03a414b8fea15d208cc23309ca01cc097811902731404078802f01fe195c20c4119825e03fc27280f100e608cc09c81191a5e17246f3413981fe093412d825913bd04be09784e501fe01cc12d82331a4e16b46f1412f84b63bf207fc25b1d0208cc272807319ea03fc0978e6501b60e947f9412f81fe03c4126825b04b204067438e6b069e2d3a07fc4e501e201cc11980ff02023a4408c8e86820303fc27280f100e6036c12d82330a0220fc3838819156a43d207fc00709ca03c403982331cfe39e4280851100860c6c1aa802f01b620fc20c87010caa1ea47378e7b07d6105473b40f1809a001c07f925301e231a412d8c7909ca08cc03980db1fe60404078804d000e03fc9298c69074a30aa078c0f10201045e28186d08203013464a40ff809a3254039804d09ca096c12c823301e231e428080ff18e619546158c230066080207fc0f1009a03fc63883eb18de01cc12d8c790b7613941198c4b020231d4363918304c220443d48187082a1464635869118850406078804d01fe31c41f58c6f0a22096c63c833f00e608cc1aa8c6b21f6103462187b104c2168439d40ff84b601340788c7900e60cfc272810118d103c603984e5046603c407f8501022e01cc34a804d184d045e0198147040103fe12d804d09ca01cc1198c390b5a314a078c657009a096c64b407389ca01cc126825b046637e470d8cd7038e11140974073849a3862003c007062201ca042d0ab047d01d62ad80850f221ffc928407380ea01341b380078726013412d800700e603c461c825b009a32a463c84e5049a386c019913d18a503c6272824d04b601cc70d8007072600bc7408efd1a4e44f46f14073800e1394126825b046603c427e80ff022e00bc36480730cae0804709835312dd01ce12d8073022e03fc07884fd000e01d4272824d046604e432a8e7b07d6056209cc02f09fa08046fc407380e639942728117005e03fc07884fd00e6001c12682330cae0804701411781fe013408b81390caa195c639413981e213f4003804d09ca0934119813918aa08040198c2a827303fc026824d18ae013434a8c4c822f096c36480ff000e013425088e30cae31b207fc0f1009a1394126825b022e04e407f8c5b18ee196465183eb186e089c64c91171f621c1207fc0f101fe0d4c77740ff84b2419c272802f01e2001c1268233029637fc06d80ff0e0e206488b8e868297045c32680f1000e1394126802f0466386406d80ff0e021d0411f82a5132a08144d3413980e6001c02684e5049a08cc7358c811c1200bc06d80ff0e021d0411f82a71bad045e07884fd000e0134272824d0466045c01782011c31045e62d8c7718a216ec10085e30abe0baa078c00700ea0134272824d046603c47108e91194a) (ReplayFast.packedGroup 6 0x1ad44788207112225ec902926f0ede1dcc40f87d920c225842a4854b21aa20f4895846709561adc10744ab83de12ac85f420f8a9615242988ed90cd6083c2ea85f70c41049e4a8812712a248141038891033e25ec8a8876f0e4e23c429880f103cd12ce4b0820700fa03c44bd88f10a7e324a258c07d01e23192257ca87095d02860508f5b096a494a050c4b1160208140ff84b30b3e48147258e5118c238fc895912912a20d2408f8d8d0fda33947138dc50f1e1e24390802d01061bdc2bc82c9014112c64788b9f0966081c929804309620d9225bc36524a512d609389508967495c1038205070a38142cf92051c96393c7288d8d18c2477427d851906a6012451a8543117e1fc41fe86e90a4a353a258cf5500f618a40288053225609f40c88e4a895f058c46a44ad807a01ea08ac1151ee50a261448a10881b15245e343db8b7210341ed44ab8c822be2254c6a9247619820eac4ef09d2075459e44a79a0a15cc2d244839e62149c1e64455809a1152240c159054511fe80e807c88ab1d2c23f84551cf111fe3a58e7d1c4e111c4d588fc87c7413c76b83e3138911f657f8b0a849309245a84471945a24aa231c66f1ca111867b883f707fa22c422cc45d118d1156713861d1cf9114e1a9863a84931e0c375824888a31b54415444f8a1648b203dc5ab00f5111e01d8f9500a612a2222c243048235ca220c0350ec910e601a8724886f140c3b243839122247c4bc8951232a043c1c18970885f07fc215c50b1f4910961fb8180884725444be8ff712e910664a8897d103a25d220bc2a11c9505d6242817481e303c447844158e3e0962157c2af11c1103e91588e6880f1f8432c8aae880b00cc0178c2a8807010c1904127824e25ea1ebcd570cae15f21dbce7f06d7195473d434f8a12163a190c0071f250bee47f88fb0ae623c212bc1a104ad0a1e6588d63074a35c213fd20319ca37147288e350106101a136d24b0eb5082e0d390a883c73bd432b8ef68327064c10381e30e960c820f1c1e3050216cc4318821032649e47e58b311ec2088c02e820b07422c748e4829504da267c15e8ff884170a040c9820b0b66078c13f833f046605140868dad191e35ac0ec828684ff0a04431882124f2088c2a9825916da1c7a105c2070a96142417d41938b660a04431852303fe0e140c48193159a154c28484f6832716cc0f181ff0a460e1409c81890b62152c086828103fe218c4108b651f9606fc105825f04e6064c14e864104fe2164902427f96620a04410925b24c20e843db8a4f239214b414a836b1321082e1c2835f07ee058a0f1c2051695065689591f5030d049e0938cc711a9049e0ff89090806081c0ff89091122067c171920522a21dac7a387730ed21dbc40f87270d5e0edc0ca8943024e051417188db0a62081c448819f240a45443b5875f0ede1c9c47882d301560d3c08981e3038224d41eb85f70cf209fc10582aa87af14c41038891033e45443b5875f0ede207c35786212116119c5d5813f01262df45b0921f12f90ede48481bf1e6204e45d68970832b14c490288f1032a24d40e081e2832b1af42a4854b032a48fc5c885f70d26183457183d7076e15a490f848506d225f480c89748807081c448819f05c648148a8876b1e8e23c435e85b5173e3c2c2bf8971105248840df8935247e2e721ecc48521150f5e29892050c4d0ede845912a844b08940ac43af853628e21d5c97b086625ca1d1c5c30b82093211ac23503a90e8634f8958825704ac7b5438182561b3a1abc12b21d50d3e09586d6869b04ac388430982561fa210dc12b0fc90166517805882eb1344341821a82570d340958b4907f6301c1d0830517fe0d5c597882f0efe1f2c1c08bbc82570d340958bf507da05d46018b2f074200d418284ad09560d5c5ff814908fe1f2c3bf8309069e2fea0bac12b17ea0e841828b2f095a12ac27f817506ae2ffc0a487c916f105d61f6834c82572cbc1d0812b02ea1dfc4178c0687432f34597834d07ee0d341fe8b4917fe301c0a483a7095a12ac23f834d07421f1a10dc68104350e863d4812b07e22fd21c0c4ad0956053432d8480869b2cbc6058c0707462fd41a68bff0caa0e845e683810756091c5de43ab8caa0e9c25584830f961fec3e688191c8a1e121a6cc0b180e2fec28084af09560eac5e68035074a1d741a6877f18061eec1a78437177a186c0c18ba5064e2d221a7c34f06822c4416e8bdc87570e8c1f58bf4874712bc25583a3179a0eac5f583b717fe0ebc5fd83d70f561ee4929833f086e186c0268ba4876f0e9c23e43ab89620dc48428792874700d41d283d8869b12bc2558617069a10dc8cc8b7a874312b42559233074647c21c0c3f316910d5e5978bff07462f3219ac0350a06458a190ce0d00a201f428582810b6e16cc2d88549085e2084939828110423d8453f8e0d023a2b041df8bf283230cd44bd40ff84060c840c8800124a60c840c88001034a015407f8687240d0cde4c38eec8323080c0c88ba8864322945d4431f86463be2181c19f24190bfe37d8208831b1abc91c818c855f0abc46942ab824e0aaa17ccbb304110bae65e83a51b6503fe07f84a6810b03fc04242e981fe1012173c0ff08b1040e07f8102801b03fc00642e581fe1c8a16fc0ff063d055e07f815685b703fc59940af81fe02ba168c0ff0a89)) (q (ReplayFast.packedGroup 6 0x6160ed88fc82bb186c4ff4153800e05a400a8aa281ab035411b413f852a14ec43282ed0cfa48e209ac1350b3a23fc09f847511f104fe80a8135918e04d423d88fe826b04d490f88f8826f18f42ff413588ee231a096cb5d0f824062093c48b0aad042e1e68a5f06b904160dd8fa48207208420b40ff8ac6056207ecfc907463f0207dc8bf11f903c611e851c81bf1aac4da40d5888a130a065c29d08b5020624f808081930c1c2aa40c78a0e0ba205cc10317cd02de4418097118d02d663f9008812711d47ec407791f623f429c88ee80d3479c4e84059881e247200dc01b12ee04fc02c90bf012625444be846511a9016600d8977027e01640d2806908ce41dc0f74069818e016600d809312a225dc09f897d112201645b5883d058e247c0ca8b4080b3006c03b889100b2024c4a8897712f204fc4be86a500d2400c9098d110eda1dc433d88171012197c2d4861712f501a609f897d08ce024c4a882c71162247a02cc09312a20b4c00d81a312ee01dc4bc813f12fa1a9403489710b0a02d444880ad016e07bc32d8653200634443b9876b0ee21bf43d3821b1d5227e4208897301e227e418e8059062e0c5479540b78036024c0d1895112ee01dc4bc883d233a0c940ef88f0816b006c09f897d012625444bb80b9030a02d405b8f19123e0b1c8238467020a057205cc1a500ee006c0348971027e25e4049895112ee07f448488f119fe03fc49a8cdd107a1dcc23381ef0f4e04dc832818f06d22602034c13f003625dc03481a50172032423381ef026e057408580d5045a01ea064c069018f024c4a8801b12ee23c407f883c80d304fc4be809312a2006c4bb8069058e0af432d891f128620f409a82b1043a2d02034c01b00ee224409f897d12f215ac0a28093034625444bb86a510ce21a48018b6b0ede1dcc3b580cb08ce07bc32987270dfa1d7c48481410186250c0df88f11162247c1488069018e0334033806516260aa415680df025a1b32063c0c703c101a681b80c902de02a40538069055a43740f582112129024e101897b003625dc44881a100ee04fc4bc81fb11e224240ce853b0b0e49ac4b0919d024e44aa00dcf5b240a25ec80a88d501f6258409f897d00ee25e47ad895116ba1dcc3b4820f035625c404d809309961334342817902fa0cb436c83cd06d20cac80c897500360c5424d813f12fa25445ae87730ed20da480c897512f625cc2fd876f103e01dc0c68bd70baa0e0c532409381f6258480a88d51eb6083c0d58971013625cc448813f12fa25445ae87730ed21c3416481b308ce12144ba8419084613ac094901720a2054c1e985d901260dc43cb80fc841f405446a813f12fa3d6c4a882c916ba031480d80dd090a25d20d5c1b312a204fc4be807712f2219c4348891015a161435282d316ba21b48ca8fa310ca0c0c3b9876b0a6e14cc2b580930f4e0f1489f86e10dc61f7c18085f90435065609f897d057a0b244a188d5026a087415840fb835648140ca889100ee25e40d5895110d61dc440487730e1a1dbc40f813f12fa1a94433886912f614e415a91cf0b520eac33e85830b0215bc0ba862117ae25d42eb86570caa247c3ef87170e0203ec20c84eb02a6024c83c40fb91aa03ec24c810d07ad06ae36081ab1f9623520d5c195112248940cec07712f204fc4be86a503f623c48378908832b01dc4bc897b0a72080c4a88195202a23540d9802503fa24220cac13f12fa0b1c15e82c9123e250c46a810d191505fe80a88d4827f05fc4a8807712f223c44bd92050a7604fc2ea921f0b3a25dc0d188d50f4246ac0c689710bfa065449a413f82fe48144a8867108ce04fc41e8976827f0674338846702fe481403b897912a21acc24e82d50c7e23544ba894311b6033c09f876b01ee1d7c87e8158833b01dc4bc88f112f614ec0bf920512a2247c2ce88d503660b140ce8961243e25dc3d089710356083c4b9912b1909083e00084dd24360ca434989e10b2622a41f5835e8357487c4bb817f12a201dc4bc92050b3a235406787730fb2247c16286b31122471c5b587eb2256119c4ba8f9f00fd06760bf807712f24814151859d11aa06cc478897b0a760cfc0db855512ee3fbc258417f91e201dc4bc817f0a7625ea0bfc97b0356080c0ce89730bf605fa0cec07712f207ec4848587033a0a7c44884cf12ee464c2338187a4e228e20bfc07712f207ec48482030d5605fc4118809136905fe03b89790d5606741408b2b0c4217540bf8671092e061a0d5c20303560ddc4bb41ab9122067414d8935049625842f8817e833b01dc4bc819d12f614ec2ea86fb12ee06ac448921903f644ac484925b0d9624d20cec6fb00ee06ac44886bb0f3223544bb819d12f21ac441889750fd6415c0fd890882ff01dc4bc897b112214ec35d920911aa48943558281106219b433889750c56119c24b897723261e1c38a80a30b0e0da44b88973161224220b6c329159501de1029205041e25dc4a8807719ba1dcc3ec820721ae224203bc20f12ee254466e87730fb212cc35a82071122067c8958077098e049e23381ef213e0f7c19790e3095605b418a85f307fd01de093820f12ee12cc89586b712a233743b987a70d6a081c4488f0b12e221b403181ff121205fc832831d06d20d8c7e98317062a01da259c1270965083e09384b50965049e093895112ee) (ReplayFast.packedGroup 6 0x2b7c58e8759083d01b603080490a0e02547d2808505e6497c0bd85290be2021a024c0950aaa018480980850a0e02547d28143081602bc008813d18c201842f3833f018a03240b6801b1b1a01240cd802f00da1b842a387ed1c7e495c5138ce3091a0e2a0cdc5d51a9e21d41fd8a26828701841a18061015e3fbc042813d1c9602544c481fd149e161c1d0853115120f3a09ec0610be22d2a057c13d00c2032404a80850a0e41742a7925f011a08240638521068642e484680af07fa0e3400d841f08ba033a057c507012a153c290925f0aaa02141c983130d8a02bc58e8e4a827b018404a85070e9601e482e925f018e0eea092c57308ea3fa207ecb77028502be04a80850a0e497c7d281c480c302540428507015e01e409e819b24ae0fc42aa8f710086429c215854f00c207bc45880fd0249066e057809500f2023209ecf5b012a02bc03c80c9010a141c2aa854f24be3e940c083f707fa0fc418b8163065e2a7409e8e4b04d62dda09ec32f07fa0fdc7ad80d901a502be06480950a0e02bc2aa905d0a9e080c817852106222f8c0858181009e3832057d0a7015e03f604a80850a0e04f441040af8336021472580af0f4603f2057c19b012a141c008901d23761b0c0c080950a0e489c2a680af130d066e188814881fb025428383bb08ce066c07e842b0f7e08220cdc085033612544678e2c83630c44607419b810a025436188cf1c5a122c20a8f3c828709a446e40c9812a497c064819102920d7c18883fd0a0e0fc4173801b02860fdc06cc16301b205920a1c149019206441af83f71eb6050c00e80850a0e1a740588820829302542aa4143828602140c88c61019205241af83f1036105260a19015243e02140648e4b0322318412b8f5b012a141c2ea85310aa6147c469894f12da05240cd8229218217ec4b2414991a625ac4b3894f12de066c0a48277157a22ea0a4cb4312ce253c4b78147029212a20d8c4bb1c960ff46a78e3f07ca39220a1c0851c9603240a1839303622c741888507244e0fc417341b18322023606480950119064600e801700f5050e064809500f2023404283f70e5a006a064c0950a423cf2058c4cb099a1a0c8b540958b66081c2d8825b012a1034058808500ba032480683b506f629fc7aa82051582053c6d381b1028600ec14c40c98162032479b801a81a7064447840c9840e025404280b100ba07fc10286bf01922084560811d1c1903260588095010a07fc35f82050b66081c2d8825b081a0a742fb805d06b23d5403185d50a62392c90180c901f2034c269817d079a0f641c540d3a25625444788f6104522b9453381e51485032605880852406392c10385b30b62096c04a840d0ace01747aa8507198e0d0c89585f5021a2be40f5838a816316cc2d8825b012a1034042835506b6081406480b107ee132c06983f106220ff4050814f02c6071c092c8cf0249071e59883a9119e39ea069c5b307ee02542d8825b03a21032058c3f7012a02140ff811f040a16cc26580d3032602c45988b4b0742472458e85f1052a0ea44f9904681a7081c0428205097207fc06480d30bee047c09c81bf0baa14c472583a10766293c4bf8b1d045202ac33b852d132e3c7c1cf8e5081930fdc04a822b214d02562d980850a0e154c2c780c90a3e14841fb8205099602547b0827904aa071a04ac8211c1e025213fc8e524d6220a134c8810812237a12bc3491c7d092e2d8905c846f353c13f822d99ca051c713422b9db22f3a114c391139a4542107c23b0b590216107850706e63d9c003873904220a7c00a801905e2081434e82db20ba497c0428fc113b61a2c56f836e8423001c151420f800e1e7c2aa41ef8a0e01e421241eb86b227ac7b241e7815a16147a1902483c3368c03841d1a0da08a2082c50b0a463dc408d8104838f2d2c04a41b388ee21820d5c61708a505de22e82af02ed0696618814d192106562b982cf0c0905fe167910080af074402b848281b311745bb40cf91a22534463407980223d5401d832100221d3403c8f5b06b2082485c833f1602018c29881951e6e03640d281e70e561ca437e8771019e2a5c45c827f03663aa2067c0cf118a06ac56a40cf819e05fa0d5cfe1033e454457341a591f628c44568fe1143d06563a6835900f23d6c00882092172497c1c640d99eb6481203cc2dd00222c0403c850b1e6e3d54706804f01b1057e66b81c71c3103660af925f01b10036177800c80f300ec92f819500223d5403c912b0a161b120cac01100fa0cfc58081948347161c0558256833b02b42c28256832b3a9c73c8d1f1bb63bbc01a8436824f0c4409341399e6204e20c7c8dd12920b0c4cc418d80aa080c03e818d009a00ec190835c831b080c03e8447031a49a41ad8e531df63bc46da88b50309063610181fb05fe01f402a818d031e394c0ca83110321065618888f0831f2c8c58e8ef0831b00ec03d8051040629fc7aa8055088e07ec77e818f031a2c8c84b884b1db61a0c34586071e7e218c0bc8f7b056e09a40dd822b0fed063e7208e3d1c9633bc7188dcb172a140c21c418d840601f419f8f55088e3bf404381bb031a06440c789b9032a34dc6f68e9308823afa0cac1db08be2dec6628f831b321c946c2418f807601ec82e925f065a2fa20c6c0870376080c0fd82ff1eaa01f402a803b06ba497c36291c91de1)))) (q (q (ReplayFast.packedGroup 6 0x177440888150a261c84667879d07f23772057cdb31b6a360c6c38dad0aba195c28085130b76186c8a640759ee2094c119874b0092167c03a80af1ca237147138e53029637ca057c09d015e076464a8c4d192e052c62b40af9b6636d46c1814b1b0d027663681d91b2501d60ff8f7104a614240248041037e0e1439d813908fa0da403080751d0239e430d89150a5a074a03ac0491ee2094c1c2850900c2148c3218105015d01863a58e511b8a389c7298df31c96004c0784057992a2f14636402f8032015c7b885110086013400e802f01ea012412f80610ba203cc347402f809a00740178049013a01d452e409d987a35bc0ef8d4e80eb0074026802f009202847b88255046607c403a80d9013a051c058822c81b333940ef8c30814303646e2409d806615745ab8b130e6e057c38387f880eb385c6918ddf1cfa0e6c137402f83fe10ac03a804d003a00bc77c4075809a0074298802f1ca2077c64a406d88de08fc240405780a6006403a806d009203d479884b700da012407a80a100ae3dc412a809c81b3377c0ef8c4c816331b40ef8e7c813b08cc79881bf06ca0fc41fb88a5023e05dc22e8369013902867b882551e62010c024850d097a0d9418d83f70726229422e80c9163a4484469409d919214b446b406d9ee2097c0368e7f1ca232540ef81d91df236cc39d8105043a0362036c02f00da1cec03083eb02c6117446688c90ce2238c0e0873280db00bc7b8825f0a22010c05080ed16aa1fdc5df827523760184298918b07d6115c058845d049a03f2017c06d020213ec0ef8e271a9e3714729813b19ca08b4017865705c2118c04e41019ade39f46ef8efb1a4600bc0a38b830a02195c21682e080db324c61e8c6d189a325c0368c3109f600cc0a3865705c20e9c1f58c9081eb36c48ee8c4503b6324a076cf7104be087428880a104fa147c0b9854f040a01ec467819302c60fac09d40a19ee2097c10e8273020a047c03d80a10276036657080af840a064c46740a18a4614448c58641049a3e9203dce8118da373c7138d5719ea14042028e790c362e1473b83eb1cf611741d3825080eb013400c4053803a0062028c2c30bbd007e30886150c320e0200ccd031d5a39946e980531ac60f2403a8e0300323abc5c18657048e3a94753817f054a104c71a861b15b5006603a8e031ba63ab4681804904aa3aac8798c7d003e1ce40a98045003236741528f130a32077488082610e85007e03a8e0304aa43cc63e80491d56171c28780531ac60f2468180331ba6399475680511c6a007c0ef88fb00f60a9487b822e80f7020c0ca84e080eb014c6b18d031ba639941078eac80a73ab46e9855d1cca340c01f8f671d5e3d6432b805306423e4c71a823304a6380c88182a70b76144c39a87631022112c16685dd0516085a029cf671d5e00fc7568dd30aba39946818eab00a638d40038f5f09d21a547018169049e0efc6ce8261054a440439882151e661fd45b3879118fa20ec57d82de80a73aac7568e651ece3abc32b8f591ba6157400f861900a6380c2dd85132299014e7b38eaf1cca094c0ae8ea680a3167c0ff8d031d5a39946e9855d0106013c71a801f00a23abc2ba87f50ffa085428986f52202380c15283bf1ac62e0c03a92511d4a3a7441d91110ba21134079925b07d10146732804f1c6a007c6e98ead1a060814103859f015e3d9c7558d6309f60f24019826d10762d2c12a83ed1c0629b475285bf0fdd013e003879e803f090c1208eaf1ece358a00ec74b0a220554029801d088e03d4725401d821614440aa80431ee22cdc03d801d003e0004886847f114a261c6fb81010fe6208411683f31a9d007e021807b00a2013c00f801d088e115459b8f710142042c2888155041201f44ee81f12172165418886930d1a443c2cc85290ba6208407680d88143042c3a5845500a62ecc7cc8f71173e081c28881550086111c03e807b1eaa0c448418edb01422084076838b16da0504467410b840a3d6c3a5851102aa014c031804300aa3f9c000810b21720f8c52783b3131222fc7b8807b11fa11540278051065a2aec34986850d1a45f484b85d3044a218c79f89c3032e40fa085c74b0a2205540298f5b00aa3f9c085898900020ecc58e8311117e111c03181fb1ee23d5407d8455149e04f41c5910f16da050452689bb13f6063a09ec31f01da076c65e8db3073e3692085c311000214440218f2b1eaa18a41c5821281eb22fc77681851b5903667288ce51b8a353c019855d028e2c4a029d0f301ea0fc41fb83fd0a22055459b88b100a6080c3f3845d00fa0c4406c88d480a72cdc2f582550a221d2c021810b0d161a3409e814f08de14bc02986dc827b11542f888ce821711542f882550566233a07ac3f107ee0ff40218f5b2116132c266921f2036111c342817902f6429c07a89dc8027318471f8ce508c639341fc83eb1a9e004c72440c98996133434190c4818f23fc16388e6812b0e9484c408d831a325a043c1a518d901b62108c8c80c304ec03081d9192a31b464b8c3d18622e0c64640619b2632f46d98d3b1b562e0c6da4049812a021428380c900c201240a4806d0e962adc03c905d0a9e497c063851f07622b7c179817d021501b6042804900da392c0a480610d763d6c06480950a0e0bcc82e854f24be02340bd817d018e147c12c8b210b2e) (q (ReplayFast.packedGroup 6 0x341044033800a00c469184ff060a00cc693839d1ece01147d68cb119ae036c11d8f9c806734942ae81b5000e00140188d2309fe0bd434a8cd702a634641df8cbd1a3a32c428c85b91e821c72018c031010a349c1938cb10066091c67a4033800a00c4042850b02aa30c40008305000e103c48e80d7030100c601885230066018c81640339862012469380331a3a33940298cb1048a001428280310a46142c182816b00c61cec3788f310442343c2378abb068a15646928cf50bb6195c2bd845d07263cdc2268bde80c710bc018c0fd000a33940298cb1197a09140318c3105ba343c67a8d1f0c360d040188fb680c7001467282491a3d00ce67280531962091400285051f860cfc019405399ca347c0298f671a4d014e0298c31000a14145a8861b0efe20047d3807304a6335a029c0051ece3fc416e8d270466094c6878d1f19ae0d0430d80e522ee09847c68cbc8067113c94240318cae3492002cd251a0600cc6938d1f0062339430d80051962091400e8c310a022e1468e83eb1a42101c67a40339a0600bc23040059a060ff403a8d0300c200bc6928cf51a3e349c280803319ca186c121801d1862018c2ee881b102607a43a3829704c20014691836503561a4465e400599ea349c0198ce5005e090c68f861b1a060074618807500c2349428080630bba206437488110f523c9450c800507b6014a031c5b900a70fcc68e40338886340a018c04d1a05008e182802e802f089c6418347192500460118017017500262fe83088003081c00085550012018c0008011060a01840178a4908b20c14017804d07ee03ea008c009018a0064085801100622edc67a80e11b9d00c6062800900c600640088203203e0004018839322ea20ec79b813900a600cc1d2806f1ef62ae4469406f82be0ac4153894080a746ec80f80e7149100ce00480630406407c0008033142a3b2c509403380c6077406c82eb000e054c15c4031818a018c00c810b00220eb48dd901f06161e0c3be86f70e4204bc0188033199e157492687910c9a349c7b38a4914261a9c00380d88067018c06280e1013e01bc0508145028e05340038d411bba02fc15c40319a4603846ef40118032018c1a88fbf1f5a025477c4009806230c4000800900c230f40198203002200bc00c80c524a63dc46268c6d149221bc64a89e3054a268a018c00900a50046004800124fe0062004c00900620c14000801104061a5c02a83f5240500c600480010d2e080c0088305018a01540858603159a33940708dc48013002464b8505060a0314618803500ae313464a8f2320d500267b38c3d186231b4626864519290006004801900020c4400d400b845a353a000c0012376407c00480191ee202e40178207072604d4005845907ee0fac4638c1315720bec7f7817308524722005c3fd04a60fe45bf40098002080c8dd901f067e0c1404c800b072620ec79b8bb71e460a1c09c80311ece49a405f82b102be08f42dd82a701ce03b4003920300120a24064827b02e6268a076c0011f99039e01f81570172382c27381bc817f00fc7bd80e705c9002e000810b067e03140768f670016038467a8d25186213d4693400b8002042c19f80c51bc2333c62683dd001628aa04cc001021607f4101901f067e031407b80371492026470881010f061bdc09781051c221df439087830dee00dc06280bf225e157492687910c9a172c69389a304aa0ac204cc30500020cfc0628bb71e4604e404c8d25027a01246938247067904f600083051e4603141b08d231e620bac0ee9138813300dc085833f018a051c04180990dee2bca09ccde1074a333a080c10b067e03140808e11000e1e0c37b8105000200dc085833f1c221e0c37b812f0efa1c8407b8a490406031405f912f0aba49343c8864d1a4e1d14024904a825f0314692912f1bc1042e1828f590a0613fc0248ef8820300bc19f80c51c221e0c37b8101020b373c7e28cce820300bc19f8e110efa1c843c186f7006e000406280bf225e349406c855d1a461e4407ec0491a4d03b6000833f018a35c46588d41140230f2064c25d04a603247778ef11bb603c470940e1806a10fa064c02f060a302205fc0371c221e0c37b912f19e90256041809481630e241c584e714c102be0ee89ca813b14e429e88fc81230c8c74d408d837a268c36e8643056602fc17c407580ea006404883fd011a0dac74040919cfe0ff4046407587f20062030c019005e02741fc8091076e0fcc04e83f90122013403a86591b5e3bac7268ee500c23854129815c813b0fe404883fd011a3a02048c3f907fa19c447f408d9246078a043c15b14a501d602683fd11fa0d3c45f406184c6186c11c82190b9a0a5a017c02f0032012e026804a80b702c4713404b9ee2094c025801d01ea097445f83f907e6043452d80910ce22dfc02d8061055e021c1a9896c80c300741b283110d2203244dd404b8e9601247b8823304a6012c10292570856018404e80af03b2325462680e10119012e7b8825304661d2c0248075025e01840258c95189a31b464b80e198ae323c2ae861b01d9012e03a80491ee2094c097806101fa39fc6fc8e811cf239bc280861b05ee012c070881900e5038667a802d1b9e020c7b882531bf23d3c36980e107e639da07ec04900ea3dc41198253025e01840ec842b015d03b628086570b76) (ReplayFast.packedGroup 6 0xcc4138808a800b00140304105800a041207ec00501f9048e002812282fb00144b54079800a01e20bdc00511f501a6002806881e300140784179800a0bea0bbc0051e7905d600281c282e7001460d416d800a497a0b5c00523d105a60028ab082c700147d2415f800a153a0aec0050d8502c600280b082b700144de4157800a244a0aac0051335054e002892882a3001449c414f800a237a0a6c00512b5052e002899c829319c48c085608137001404d895e828b140c397830e828705148f78142828b01ac08f806d20c2014a0a1c8ed238e23e209ecd9b073236a209cc06b193504be65d8cc3072e32e2066c0a90199047e035805a81d700346304083874a000a030c55500c20c144c38eed1dde3d3449d4071a4da0a6c0fd811e805b1574041802d00e20bf437086e5042a1f7c34480eb0c0904ae1b483b8823b465c20d411b8a7604668c88d010cfa279a08bc5d5027d044e33e83ce820b01ac05840778782131a034c06900ed02e600280b881bb0b2406e410390b62a02080c4f303a902b6043806b11fd026e2b9895a8013002404d894f02023f2c07688d1201a006c056895f092e132c080c0090136253c0ba89570b3e1ae44af895d0a72405407688d108e602b400d84950aaa3bca056c0530ae6025c83a88ec801340540ba895702021ae44af863112ba1a0c35089530b0a014c05680ed11a204a400483d10dbe10a4498811305ae17f409541019f96234490f895f00a6254c0ba8957015a18c408c900d003500260ba89570d421ae44af895d0c623a842c280530f861da43d289f9063a2c8c49882d70011000600088f881ff1aac2d340fd839a02e207dc1d7243903e60a8816f10c1039e00280e681ef0b64055834c81eb2aa455389d5154a2c642624001800209fa05bc001016d0166000805881e3000417f40ed800203e2073c00103f1039600084b881c300041ea40db80020f1a06cc0010509035e00082648193000453f40c580020eca061c001230902fe00091188173000410440b18002226a050c0011089027e00088428133000444340958002222a046c0011125021e000889e80fb0004447407b8002220a039c001110901be00088a080db000444c40638002225202ec0011111016e000889c80af0004440405380022232028c0011179013e0008896809701341b34045918e06a40834037800a1552019c28f168900c6246813680570c445f440178f0e255a007cf3923390036000807c8017005c89040058b3e000c002804f001a002c00e8019006a042c1d2800f066a1df4390875b003a00641c384db088e377c6e28d8303b627da007c01d040e0cfc022400b809e0804001800d03fe0014027800f18c200b472784fb0b3e37140158f3100ba03d46c6830500620cfc92980610726002c1364031805a13ec2cf833a8057003c02780051b8a3184727800d0b3e000c1a58e3f0a36145c00c802f0bc2004c725400f809e00140078e7d00b623f430e8e78801f0814001800d009e00140ff859f001e00bc05080f5060a00d41d2855d1e62180c1c3400f800a013c47e8b3f037216bc0dd8b9f040e09547b3808d177e4632006c04f000a2e7c5d982071ca2081473f8de1001a296410081bb0b5e06e447e8b0304aa3d9c70c82b3011a2efc153827b05110036002804f1cfe394400690f31dfa2c0c4ff400d809e00147288ef9001a2c0c47e81db088e36ca006c00503fe013c5d98207173e394410285af001a42ec6f08e7f1df209547b38e19177e0a9c13d90ef1422076c6d9400d837600ec73f8ef9088e36cc0ed88fd011a2b045814005800a003400787bd0092142c021831b0d92001400782010b1e154c28f85b3005649e43fb8edb06fa1052015c043040a021c182802f23de040a007c0490b3e000c01c804d00320e94190802b064e1be46a08de30306373a006c50b0092167c001833f0a92003401c804d064e0c8400c802b074a0e1c2ac85b10b660814036400d800a08040ff800d000a152419f850b0092167c00182050236003c1829257005e23fc2d885b304be015c168802d081a156401981e10dca1c8401888211ca2394c2ba8e2680630c140179279006100ce182802f0e760874018c10700f639fa007c00500b9003600285490a16012408d805d060a012c03a88fe800b07fc28581551fe2081400e8049040e062400282531c1a04744108e511be63714729920101e2389a002c50b02aa3fc41028049031200ec00e820700fa0cfc11b882116aa1fdc53280fe800700346928ccf0aba33d40008ce500620014029800f19623d9c6938a170d2a195c12185df19ae204440c83bf042a1e0415280030785003e000805319ea333c6928ce5000a00c469184ff01ee00dc1208033061a3f0c7ce85db0ef21dfc68e800f042a20041f686051a4e285c028405380620014182833f1f5a01161418602806700141828d2110760eec257400d800e00c46918005199e33d401982a5008a3454029837f001a054c27384f30ace32f40aa8be118620984228405380660a94692855d000a00c469184ff0726014c69381c90f21014e002830507760e4c69280311a4613fc1ce8f6718623eb465884f107da34747e182cb0ea5011669280311a46001408b81cf0cae1cdc6938781073a20ac618400d82820004003837f02a602c41c7860f01863c348b08f0b0d1a))) (q (q (ReplayFast.packedGroup 6 0x1947b48fe920ae016c482406588ee11d4468859d12bd016e00f8051002e006c004895d02d20534476853b01ca026c02d91f5065230fc15086730b3a0da446884770216025c559816f19d219ec224913480b7026c0a6856d0ae2217c42e801f001225740b488ed0a7603941d08955243a475402d92190bf61f543eb85830446033c3da8f1d08ee042c28a809700ca05c40538067023a03e200bc00912ba05a40a688ed0a7603940288127202602e46d383cb2436038c1b483a112be3bbc07a85fb0146187c067864f002d018e0958ffc80a7020c0174051829a0024006837902ea00dc476805300a204e4549405380122564004816901ca00341bc8175006e13248ea87d50cfa207c5958acd00a6326a004c00900c6253c029c8ed00d6014a036c00d192500264ae8063001a018c0ba8037029a326c4a7843300122552031c0630362006a031d015003e000c04b88d080bb0ca485c80b880b70384476811b12b9015e25083b8804b0354012404f821a0162012c15900b100864cf921f132d007e00f80570042036c01280b100da3da43eb880900f6013c029805b01be0262027c02100da0b8c0274021a43e021c7ad8020809f014c01280d71079008602d8053003e0084027805701ba2d72012c021009e007c02b846d08e601b490f8086804302c403180870d4a00840398587087a007c02b809f014201740368f5b00a603b41648b5d170200943b9876b0ade15cc2b587a71e8e1d7c00d8ac3011a02cc0f99065011205043ca80950c5a0d5c2de82aa80bb018c04380b1003e015c06c805d00e341643e988171e8a1f443af84790c660b0c3858b6102223de40f6805880c7018c038801a80c7007c02b921f01b601b431e80b1004201cc2c384910bfe016c029919f00fa0c4443780c3238e031403f84891e42182419840218042018c00d40218042021c038d21f00da007c02b8031091a014c8c08059018617ba031c021010e18f424885ff00a602c490f805b00da404404687a100f501760a08094804300840368485016201742b9801f00ae11ec77a405d804201b400f80b10036121c561808d0b0a41c402d805301da219403d4021803e015c30081fb00a5007e01080b1202a01b4358801f00b2016c2ce80870bb2017400d857308ea018c0278631035a1cf432e808d02ce20d43ec876921ce13047ee8369018a0f441949089084e1a4c1064063a02a01b42ce808700ba006c23a80b10ae6007c02c805b0bb22bdc2478f171e0d01766d38021a02a01b4058807d00420174043822300b610d490485d50212026202ec05d202a01f4036801f00b202c4403881f00b6176421a8625052601ea02ec02100fa405403680b103f601ec59a80728043405402980e500ba0084043405d80fa405403680b1044606dc02d4021a02a01f4036801f00b20b1c3bb805a803f229400f84d5010d007e010805b0036024c0368475016215cc08680cd00ba07ec03d80730a760b642c3801f0f150176010810d019a016c00d809300da11d4058857300e2175432e80bf1066017440f829b0c4607ec92d8062819b18c4319804f012a123c10540bf8bfa0b5c23a80b10ae61ac432e882d0436161c04cc1fb00e501c6086802100b6069c00d80b10ae6024c03686b102b201ec29d84a7018a2efc03883e100ba026409882308133069c05881fb06da01cc05290728127006c058921f010e15cc01080b1247a07ec02d805d00f601cc29d85870926200c07f40218162006c2b986a5021a405404c8d29016215cc029806d01ca026423a80930fba008415e87750baa02540ac821d017e337204cc0b100da03947ea406f82f6006c1658f3b0ae620d4332405980b203bc48d405980de487c496815300de0164066809911962d74821801b092a0c4482283b112420da41ba812d124901664738bc105c60a8c02c80ea81ef119c83840ef9eb601ba066d01500df026406680b901de01bc49640ef81de033449381a102a61ac449588e720ae1b2c7b9921d1232119c0c385a281df0334480406f819a2404473806f124e06840a980cd0b0e3d2432686b120ae3dcc90e90d9125603dc48f85a30d960ce451c8a4a80df03bc0a98587124e068435889a120de01bc406812081df249c0d081530d62416482b88e680df054c49387d90f4e3dcc82c846701de01bc80240cd83f60332077c4670c8e04dc351406f80de0ee44d9406f86d20dd403740cd924e0684066891b125603bc0a9892708ce1ac433885d5027e239a077c0cd0546054c48d89271256119c0d086b11696239c496811701dd03360a989271ee61f743ba81fb12362d2c435406580ca0332085c097036501be037815b1ffa26da07bc9270b46192487c40cb803a3182064c267025902ae02c82cb11a5022e00e800c806b14fc01a40799eb602e2030c52302ed01560a8805d0346240a01dc28d02a2017482b89028057179447c401d803a01540c880c906ba00ec03c816b02da2a340154047a0da294435d81a701960582016c6b10fd61f5c4048f1d0fa21d7c7a387dd025211b40d085870c2602ac07b81f51eda49f44fd905721da464c023851909f600b201ac09d02f5006624f848d0be21934030855907f60fb41fb84a321e6000c00c810b006a022c46a81451571022e00c8003176e302414383a51e46051c1f38ee880c317b433386690bce) (ReplayFast.packedGroup 6 0x4005853b001e161c25d8021233a2194233800924e2418c0a0898e800300840078587001614ec25d80df23aa4674432880d100610c423380090dfa3d1c249801f105249f40d181d9004a004c51c8945004e00040084027947201642338e7d1ee20afc16089d716ee0c64252801a8027002c0ec801f001e004c14f8e4e804b003c00f8587105206fc010919d08ce12ec0058025125e004c45891811cfa2334161893c804b119c93688b12302236423c898c802f07ec007400b801600a40fd80248017009c47c801f02f6002400b88ef23b223f415a800b00c9005e00b8009004e23e4015801b026a20f4005882116960184463402b802e002401388f9005623fc0638601114a231a015c017001221bc02c82c50b3a231a00bc00902f6007c01388f91a22411c09a801b2392017400b88f2804f3d6c0bd921f11fe1a9400f80090052009c015920f2042231c01680c911ed00b60bd801f090e2b0c82288f2804f002490f88ff003e05ec00d80272086041c4638fd7217500ae004921f11fe0b240224029801a23ba013c01f033e23fc0bd8179003604d405a40259eb60cfc00788f9004a213c426817b003e00c447b802d118e129421d84a30036011c1ca402582f63d6c47c8021001e161c47f8f490036007c427884d004a009c463905900e20f04475402782f623e4010800f0b0e23fc7a488a50035009647f817b11f21ac401080250052069c19c805720c6058447b8a0b128e0da4013402991fe05ec00f88f90d620084427884d118e289423c8076804b05ec00f88f9109e2134233811509422892007c8e5122a003c48880b9035e00a45af801a801f00a400d80b9004a245c007847908d6232419c890e801f003c00f885110a6055c012891700b612ec01080290d5614ec8c98fe91ee619f42c085830ade1f5440f802f10161de43ef85d70c42187c140803b24b6293a012c01f017200a400d84a511921934015846708da0092015c00f02ae016c01080290a7646747f4858109e200ba014c1570a7602e400f80791222049448b802900a63fa2014c46708d200962ff863d121d003e007800d120d003e03c89110056009400081570a7601e4010801f0066293c19491f50052032c042829f007200d4349857f2182464c007890f021a11b44644039814a02f40608325021e3ce201ac329079900ce0ab801f10a2008419f802b077a14ec03c921d2432464407d81190faa1f5c33e85810b0605c405480290f6a20242d4850123ea243420e80d1083500ae0ab853b00f2244400f819d121500a6015828d00a900960ab853b004a0ca4649835d03220ca401e84ad0c521a4c196402582ae14ec03c8a4f1dd900860d0801e802f400c5b5877308ce1e9c03140138b0e000429889372326068c93e846703b2004600883bb003500462338001144e0e9c01c400386be000600080410a1205b41258163080600dc1aa874b0006004c7ad80b900220712009c001002600040248037060a0c441fc8671005e01d40b28a36802714240af8037060a0fcc197802f2391000e1888012800314240af816d0496058c0248403006e0d543a585311ee2010c1828311004203c400980031ec200bc0bd91c90001000e0698017000600bc0004003805e000c8e480b7177e3e5a009ce4b0026006a010c02503f602ec08180f3104204ea00bc17b02aa0a340a8400d802e0084006833f006e016c028809d11fa00a40198009243e02b4727800b019e0b2473e40338012016c47e8051013a487c19f80370502007c0cf82b5015a017c40785d502f2195424a8aac8053487c0fd86fb1cfa48f414080510d56016c05688e511d20b6490885870bfa201c1c0881f0ca1003619f800d006e01a4649402180660cfc006802918c20a8c636801700b212ec01a8021059621544704035867e00cc006802918c20a8c6368059002e487c01a814b059621540a74035867e00dc00b800d006600a463082a318da01a401a921f194a007c36086ab009e07ec48b906f03323f2c471404f8ae603dc00d8495194100d602c921f11fe0b2c42a88c6806700a402c8017243e014402d809d11fa00cc004801f015a067c2ec805e8067016400b86c100b623f490f801f015a41c47e58467092a01bc4634029802e0a0437d8b4a802f0cfc0068017006a00dc6498029002e00d419f805100b607ec0274029867e00a400b803500ca2cc40a1833f00650196004843520c234445a58821052a033c030c2c9057623fc61a88ea80bf044c11440298052005c01a833f03f600cc028804f00b701ac00f4051820a05ea027d1ef000100ce01b806c8053005c01a833f006e002c00681431925005e47e833f006e003408f8155013a324a005c04f005200dc140817310422b345df809d00163d8413e86831f960cda005c029006e0034566800b2046013c004803300b20a044108bbf09aa00a43068b2324b6017c80a83332482057400b404f801200cc0274029801200cc02c810d0502088c4108bbf0316057405c802904fa1a4c53e80e6805302e40868bbf03ee03f400b827302b2018404588b107ee0d9a00bc1cb0cea09ec10f81b9005204cc04781bb053a11ba003c00700b100260a68051001223b44ae853b02d2005c4ac801f12a61c540f3846700ca0da41dc801a802f00244ac8017003600244ae8169029a23b429d80e5003e)) (q (ReplayFast.packedGroup 3 0xa7c7e580050ac23d9c78b90a7002a2efc080400584660bbc14f804d14d200647af84e9003612841f786df0009006e83183af01d10066119854102620ebc8a0898714f1002610881fb000e08cc00f829f243e013400980091ef63d9c01f808109c60012004c21103f6002c003823305e2007c14f804d0026008401185610cce006400a82350012127c00d4023a43e08cc8b683af130e44dc53c4021a4e219c40a484010062179c1d785c4803f004c4b7817d000e002c00f89c91cf9007e005817d0466173c23880ab0bb214ec7ba8ca68027022c0254009812202bc004401180b6002a007c0230015002609e812e8003) (ReplayFast.packedGroup 2 0x50002000c0458c61002205f4005803712da14ec7274001801a001400180010df62b32000c00d00062b3400b896902fa00044b64005800600dc0024003803a001c0918521000500060f88000800f022c0078366800b004c34b800d0012167410881fb000e08cc009800905e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26391 : (runProg 6 (evenMask 217) (s26391,get4 s26391 0) p26391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h40 h76 h82 h84 h86 h88 h94 h104 h106 h108 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s26391 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1216 88),(R Z5188 u124 124),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z6640 u40 40) u104 104),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3036 63),(R Z7587 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z194,(R (R Z4733 u12 12) u76 76),Z194,Z194⟩,⟨Z1394,Z5686,Z1394,Z1394⟩,⟨Z2372,(R Z6846 u118 118),Z2372,Z2372⟩,⟨(R u127 Z3248 127),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R Z4952 u12 12) u76 76),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5968,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6993 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3412,(R (R Z7844 u108 108) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5032 u12 12) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,(R Z6336 u85 85),Z1911,Z1911⟩,⟨(R u63 Z2808 63),(R Z7295 u85 85),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1265,(R Z5264 u84 84),Z1265,Z1265⟩,⟨Z2231,(R Z6712 u118 118),Z2231,Z2231⟩,⟨Z3093,(R Z7630 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R Z272 u22 22),Z4754,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5726,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u106 Z2392 106),Z6878,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3264,(R Z7746 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4971 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1783,(R Z6032 u70 70),Z1783,Z1783⟩,⟨(R u113 Z2623 113),(R (R (R Z7018 u40 40) u70 70) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3505⟩,⟨⟨(R u15 Z767 15),(R Z5059 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1941,Z6460,Z1941,Z1941⟩,⟨Z2860,Z7361,Z2860,Z2860⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1300,Z5469,Z1300,Z1300⟩,⟨Z2303,Z6745,Z2303,Z2303⟩,⟨(R u127 Z3162 127),Z7659,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4864,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1507,(R Z5766 u124 124),Z1507,Z1507⟩,⟨(R Z2475 u40 40),(R Z6929 u70 70),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3300 127),(R Z7768 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4992 u12 12) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1820,(R Z6128 u94 94),Z1820,Z1820⟩,⟨Z2668,(R (R (R Z7075 u40 40) u85 85) u104 104),Z2668,Z2668⟩,Z3553⟩,⟨⟨Z922,Z5118,Z922,Z922⟩,⟨Z1990,(R (R Z6516 u94 94) u108 108),Z1990,Z1990⟩,⟨(R u113 Z2940 113),(R (R Z7423 u85 85) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3735⟩⟩,⟨⟨⟨Z139,(R (R Z4080 u12 12) u76 76),Z139,Z139⟩,⟨Z1341,(R Z5596 u124 124),Z1341,Z1341⟩,⟨Z2344,(R (R Z6822 u40 40) u104 104),Z2344,Z2344⟩,⟨Z3200,(R Z7687 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4919 u12 12) u76 76) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5809 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2522 49),(R Z6972 u70 70),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3351,(R Z7817 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5012 u12 12) u76 76),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1867 u104 104),Z6264,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2718 49),Z7129,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3591⟩,⟨⟨(R (R Z991 u18 18) u24 24),Z5151,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u106 Z2112 106),Z6580,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2989 u42 42),(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5192 u124 124),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R (R Z6648 u40 40) u104 104) u118 118),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3061 127),(R Z7595 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4738 u12 12) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1399,Z5704,Z1399,Z1399⟩,⟨Z2377,(R (R Z6856 u40 40) u104 104),Z2377,Z2377⟩,⟨(R u127 Z3252 127),(R (R Z7726 u94 94) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z502,(R (R Z4957 u12 12) u76 76),Z502,Z502⟩,⟨(R Z1734 u42 42),(R Z5986 u94 94),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2570 113),(R Z6998 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3420,(R Z7852 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5044 u12 12) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1918,(R Z6408 u94 94),Z1918,Z1918⟩,⟨(R u63 Z2824 63),(R Z7332 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3645⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3866,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1282 u81 81),(R Z5268 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2238 u108 108),(R Z6719 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3097,(R Z7637 u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z305 15),Z4767,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1469,Z5742,Z1469,Z1469⟩,⟨Z2401,(R Z6883 u118 118),Z2401,Z2401⟩,⟨(R u63 Z3268 63),(R (R Z7750 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4976 u12 12) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1796,(R (R Z6060 u70 70) u94 94),Z1796,Z1796⟩,⟨(R u113 Z2634 113),(R (R Z7022 u70 70) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3512⟩,⟨⟨(R u79 Z788 79),(R Z5064 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1945 u40 40),Z6472,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7375 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4011,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1310 u18 18),(R Z5504 u124 124),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2319,(R Z6781 u85 85),Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R Z7667 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4906 u12 12) u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1516,Z5779,Z1516,Z1516⟩,⟨(R Z2479 u40 40),(R (R Z6934 u70 70) u85 85),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3319,(R (R (R Z7780 u40 40) u104 104) u118 118),Z3319,Z3319⟩⟩,⟨⟨Z689,(R (R Z4998 u12 12) u76 76),Z689,Z689⟩,⟨Z1827,(R (R Z6143 u40 40) u104 104),Z1827,Z1827⟩,⟨Z2679,(R Z7102 u108 108),Z2679,Z2679⟩,Z3560⟩,⟨⟨Z941,Z5135,Z941,Z941⟩,⟨(R Z2025 u104 104),Z6540,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),(R Z7431 u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3745⟩⟩,⟨⟨⟨Z154,(R (R Z4087 u12 12) u76 76),Z154,Z154⟩,⟨Z1369,(R Z5652 u124 124),Z1369,Z1369⟩,⟨Z2350,(R Z6829 u94 94),Z2350,Z2350⟩,⟨Z3215,(R Z7694 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4924 u12 12) u76 76) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1629,(R Z5816 u124 124),Z1629,Z1629⟩,⟨(R u113 Z2527 113),(R Z6978 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R (R (R Z7821 u40 40) u104 104) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5017 u12 12) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,(R Z6276 u108 108),Z1871,Z1871⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7150 u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3613⟩,⟨⟨(R Z1044 u22 22),(R Z5155 u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2135,Z6600,Z2135,Z2135⟩,⟨Z2998,(R (R Z7484 u85 85) u118 118),Z2998,Z2998⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3842,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1241,(R Z5235 u84 84),Z1241,Z1241⟩,⟨Z2197,Z6660,Z2197,Z2197⟩,⟨Z3075,(R (R Z7612 u40 40) u104 104),Z3075,Z3075⟩⟩,⟨⟨Z249,(R (R Z4742 u12 12) u76 76),Z249,Z249⟩,⟨Z1407,Z5714,Z1407,Z1407⟩,⟨Z2382,(R (R Z6865 u40 40) u104 104),Z2382,Z2382⟩,⟨(R u127 Z3256 127),(R (R Z7730 u94 94) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4962 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u106 Z1749 106),(R (R Z6003 u40 40) u104 104),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7007 u70 70) u118 118),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3460⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5049 u12 12) u76 76) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,Z6428,Z1923,Z1923⟩,⟨(R u127 Z2840 127),(R Z7341 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1287 u81 81),(R Z5277 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2248,(R (R (R Z6724 u40 40) u70 70) u104 104),Z2248,Z2248⟩,⟨(R u63 Z3127 63),(R Z7642 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4838,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5747,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6894 u40 40) u70 70) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7759 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4980 u12 12) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1800,(R (R (R Z6076 u40 40) u70 70) u104 104),Z1800,Z1800⟩,⟨Z2647,(R Z7031 u70 70),Z2647,Z2647⟩,Z3519⟩,⟨⟨(R Z810 u76 76),Z5093,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6486 u118 118),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u88 Z2892 88),(R (R Z7380 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4061 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1318,Z5533,Z1318,Z1318⟩,⟨Z2328,(R (R Z6791 u85 85) u118 118),Z2328,Z2328⟩,⟨Z3184,(R (R (R Z7671 u40 40) u104 104) u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4910 u12 12) u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1526 u22 22),Z5785,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2504 u104 104),(R (R (R Z6944 u70 70) u85 85) u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3324,(R (R Z7800 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z693,(R (R Z5003 u12 12) u76 76),Z693,Z693⟩,⟨Z1834,Z6156,Z1834,Z1834⟩,⟨(R Z2696 u84 84),Z7114,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3572⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5139,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2083,Z6548,Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R (R Z7440 u85 85) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3758⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4104 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1381,Z5660,Z1381,Z1381⟩,⟨Z2357,(R (R Z6834 u94 94) u108 108),Z2357,Z2357⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7701 u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4928 u12 12) u76 76) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u88 Z1650 88),(R Z5855 u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2532 113),(R (R Z6982 u70 70) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,(R (R (R Z7826 u40 40) u104 104) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5021 u12 12) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1894,(R Z6300 u85 85),Z1894,Z1894⟩,⟨Z2765,(R (R (R Z7156 u40 40) u104 104) u118 118),Z2765,Z2765⟩,Z3617⟩,⟨⟨Z1129,Z5161,Z1129,Z1129⟩,⟨(R u106 Z2170 106),Z6616,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3010 106),(R Z7567 u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3848,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1259,(R (R Z5256 u84 84) u124 124),Z1259,Z1259⟩,⟨Z2211,(R (R Z6684 u108 108) u118 118),Z2211,Z2211⟩,⟨Z3086,(R (R (R Z7616 u40 40) u104 104) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4747 u12 12) u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1420 u12 12),Z5721,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u106 Z2387 106),(R Z6872 u118 118),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3260 127),(R Z7736 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4966 u12 12) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 Z1756 106),Z6016,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2598 49),(R (R Z7014 u70 70) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3467⟩,⟨⟨(R u15 Z760 15),(R (R Z5053 u12 12) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1931,Z6448,Z1931,Z1931⟩,⟨(R u127 Z2850 127),(R Z7352 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1292,Z5445,Z1292,Z1292⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6730 u70 70),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3151 127),Z7649,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4850,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1501,(R Z5752 u124 124),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6922 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),Z7763,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4988 u12 12) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1814,Z6108,Z1814,Z1814⟩,⟨Z2664,(R (R Z7036 u70 70) u118 118),Z2664,Z2664⟩,Z3525⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z5110,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z6500 u94 94),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u49 Z2920 49),(R Z7389 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4072 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1328 82),Z5558,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2339,Z6815,Z2339,Z2339⟩,⟨Z3196,(R Z7681 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4915 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5802,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),(R (R Z6966 u70 70) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3328,(R (R Z7810 u108 108) u118 118),Z3328,Z3328⟩⟩,⟨⟨Z710,(R (R Z5008 u12 12) u76 76),Z710,Z710⟩,⟨Z1854,Z6248,Z1854,Z1854⟩,⟨Z2700,(R (R Z7123 u94 94) u108 108),Z2700,Z2700⟩,Z3581⟩,⟨⟨Z978,Z5144,Z978,Z978⟩,⟨(R Z2105 u42 42),Z6568,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2978,(R (R Z7459 u85 85) u118 118),Z2978,Z2978⟩,Z3762⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4513,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1389,Z5671,Z1389,Z1389⟩,⟨Z2364,(R Z6838 u94 94),Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R (R Z4933 u12 12) u76 76) u84 84),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5930,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6988 u70 70) u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3392,(R (R (R Z7830 u40 40) u104 104) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5026 u12 12) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1901,(R Z6320 u85 85),Z1901,Z1901⟩,⟨(R Z2777 u22 22),(R (R Z7165 u108 108) u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3632⟩,⟨⟨(R Z1181 u85 85),Z5178,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u106 Z2180 106),(R (R (R Z6633 u40 40) u104 104) u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3019 63),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5189,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6643 u40 40) u104 104),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4734 u12 12) u76 76) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1395,(R Z5700 u124 124),Z1395,Z1395⟩,⟨(R Z2374 u42 42),(R (R Z6849 u40 40) u104 104),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3249 127),(R (R Z7721 u94 94) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z491,(R (R Z4953 u12 12) u76 76),Z491,Z491⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5980,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),(R (R (R Z6994 u40 40) u70 70) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3413,(R (R Z7848 u108 108) u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5034 u12 12) u76 76) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1912,(R (R Z6344 u85 85) u118 118),Z1912,Z1912⟩,⟨(R u63 Z2811 63),(R (R (R Z7300 u40 40) u85 85) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1267,(R Z5265 u84 84),Z1267,Z1267⟩,⟨Z2235,(R Z6713 u70 70),Z2235,Z2235⟩,⟨Z3094,(R Z7633 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R Z273 u22 22),Z4756,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5731,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u106 Z2393 106),(R Z6879 u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3265 63),Z7747,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4973 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1786,(R Z6040 u70 70),Z1786,Z1786⟩,⟨(R u113 Z2624 113),(R (R (R Z7019 u40 40) u70 70) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3506⟩,⟨⟨(R u15 Z768 15),(R Z5061 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1942,(R (R Z6466 u40 40) u104 104),Z1942,Z1942⟩,⟨Z2870,(R (R Z7363 u40 40) u104 104),Z2870,Z2870⟩,Z3683⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z3973 u12 12) u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1301,(R Z5479 u124 124),Z1301,Z1301⟩,⟨Z2304,(R Z6768 u94 94),Z2304,Z2304⟩,⟨(R u127 Z3163 127),(R (R Z7660 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4867,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1510,Z5774,Z1510,Z1510⟩,⟨(R Z2476 u40 40),(R (R Z6930 u70 70) u118 118),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3316 u124 124),(R (R (R Z7777 u40 40) u104 104) u108 108),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z669,(R (R Z4993 u12 12) u76 76),Z669,Z669⟩,⟨Z1821,Z6132,Z1821,Z1821⟩,⟨Z2670,Z7095,Z2670,Z2670⟩,Z3555⟩,⟨⟨Z924,(R Z5125 u124 124),Z924,Z924⟩,⟨(R Z2001 u40 40),(R (R Z6528 u94 94) u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2943 113),(R Z7424 u85 85),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3738⟩⟩,⟨⟨⟨Z141,(R (R Z4081 u12 12) u76 76),Z141,Z141⟩,⟨Z1343,Z5604,Z1343,Z1343⟩,⟨Z2345,(R Z6824 u108 108),Z2345,Z2345⟩,⟨Z3201,(R Z7689 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4920 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1606,Z5810,Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R Z6974 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,(R (R (R Z7818 u40 40) u104 104) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5013 u12 12) u76 76),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1868 u108 108),(R (R Z6266 u40 40) u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2719 49),(R (R Z7130 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3598⟩,⟨⟨(R (R Z992 u18 18) u24 24),Z5152,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u106 Z2113 106),(R Z6584 u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2990 u42 42),(R (R (R Z7473 u40 40) u85 85) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1235,(R Z5212 u84 84),Z1235,Z1235⟩,⟨Z2189,(R (R Z6651 u40 40) u104 104),Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R (R Z7598 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4739 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1401,Z5706,Z1401,Z1401⟩,⟨(R u106 Z2379 106),(R Z6861 u118 118),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3253 127),(R Z7727 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4958 u12 12) u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1735,(R Z5988 u94 94),Z1735,Z1735⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6999 u70 70) u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3452⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5045 u12 12) u76 76) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1919,Z6412,Z1919,Z1919⟩,⟨(R u63 Z2826 63),Z7333,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3647⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R Z1283 u81 81),(R Z5274 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2240 u108 108),(R (R Z6720 u70 70) u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,(R (R Z7638 u94 94) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z308 15),(R Z4774 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1470,Z5743,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6889 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z7751 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4977 u12 12) u76 76) u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1797,(R Z6064 u70 70),Z1797,Z1797⟩,⟨(R u113 Z2635 113),(R Z7024 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3514⟩,⟨⟨(R u79 Z792 79),(R Z5070 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1946 u40 40),(R Z6474 u108 108),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7377 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4052 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1311,Z5516,Z1311,Z1311⟩,⟨Z2321,(R (R Z6782 u85 85) u94 94),Z2321,Z2321⟩,⟨Z3175,(R (R (R Z7668 u40 40) u104 104) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4907 u12 12) u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1519,(R Z5781 u124 124),Z1519,Z1519⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z6935 u70 70) u85 85) u94 94),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3320,(R Z7788 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z690,(R (R (R Z5000 u12 12) u76 76) u124 124),Z690,Z690⟩,⟨Z1828,(R (R Z6144 u40 40) u104 104),Z1828,Z1828⟩,⟨Z2685,(R Z7107 u94 94),Z2685,Z2685⟩,Z3561⟩,⟨⟨Z960,(R Z5136 u124 124),Z960,Z960⟩,⟨(R Z2027 u104 104),(R (R Z6542 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),(R Z7433 u85 85),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3746⟩⟩,⟨⟨⟨Z160,(R (R Z4088 u12 12) u76 76),Z160,Z160⟩,⟨Z1370,Z5653,Z1370,Z1370⟩,⟨Z2351,(R Z6830 u94 94),Z2351,Z2351⟩,⟨(R Z3224 u118 118),(R (R Z7695 u94 94) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4925 u12 12) u76 76) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1630 u24 24),(R Z5826 u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2528 113),(R Z6979 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R (R (R Z7823 u40 40) u104 104) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5018 u12 12) u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1873,Z6280,Z1873,Z1873⟩,⟨Z2755,(R (R (R Z7153 u40 40) u104 104) u108 108),Z2755,Z2755⟩,Z3614⟩,⟨⟨(R Z1046 u22 22),Z5156,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2167 106),(R (R Z6603 u40 40) u104 104),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3001 106),(R (R Z7486 u85 85) u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3843,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1254,(R Z5247 u84 84),Z1254,Z1254⟩,⟨Z2198,(R Z6668 u118 118),Z2198,Z2198⟩,⟨Z3079,(R (R (R Z7613 u40 40) u104 104) u108 108),Z3079,Z3079⟩⟩,⟨⟨Z258,(R (R Z4743 u12 12) u76 76),Z258,Z258⟩,⟨Z1409,(R Z5715 u124 124),Z1409,Z1409⟩,⟨Z2383,(R (R Z6866 u40 40) u104 104),Z2383,Z2383⟩,⟨(R u127 Z3257 127),(R Z7731 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z512,(R (R Z4963 u12 12) u76 76),Z512,Z512⟩,⟨Z1751,(R (R Z6004 u40 40) u104 104),Z1751,Z1751⟩,⟨Z2594,(R Z7008 u70 70),Z2594,Z2594⟩,Z3462⟩,⟨⟨(R u79 Z755 79),(R (R Z5050 u12 12) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1924,(R Z6432 u108 108),Z1924,Z1924⟩,⟨(R u127 Z2846 127),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1288,(R Z5282 u84 84),Z1288,Z1288⟩,⟨Z2250,(R Z6727 u70 70),Z2250,Z2250⟩,⟨(R u63 Z3128 63),Z7644,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4839,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5749,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6896 u70 70) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),(R Z7760 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4981 u12 12) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1808,(R Z6080 u70 70),Z1808,Z1808⟩,⟨Z2652,(R (R Z7032 u70 70) u118 118),Z2652,Z2652⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5105,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6488 u118 118),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u88 Z2903 88),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4063 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1322 82),Z5550,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2329,(R Z6792 u85 85),Z2329,Z2329⟩,⟨Z3185,(R (R Z7672 u40 40) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4911 u12 12) u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5788 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6945 u70 70) u85 85),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3325,(R (R (R Z7801 u40 40) u104 104) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z694,(R (R Z5004 u12 12) u76 76),Z694,Z694⟩,⟨Z1838,(R Z6164 u118 118),Z1838,Z1838⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z7116 u118 118),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3574⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5140,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2096,(R Z6552 u108 108),Z2096,Z2096⟩,⟨Z2961,(R (R (R Z7446 u40 40) u85 85) u104 104),Z2961,Z2961⟩,Z3759⟩⟩,⟨⟨⟨Z174,(R (R Z4108 u12 12) u76 76),Z174,Z174⟩,⟨Z1382,(R Z5661 u124 124),Z1382,Z1382⟩,⟨Z2358,(R Z6835 u94 94),Z2358,Z2358⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7707 u94 94) u108 108),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4929 u12 12) u76 76) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1655 u94 94),(R Z5864 u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2534 113),(R (R Z6984 u70 70) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3376,(R (R Z7827 u40 40) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z5023 u12 12) u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1896,(R Z6302 u85 85),Z1896,Z1896⟩,⟨Z2767,(R (R Z7157 u40 40) u104 104),Z2767,Z2767⟩,Z3618⟩,⟨⟨(R Z1153 u24 24),Z5162,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2171 106),Z6628,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3011 106),(R (R Z7571 u40 40) u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3849,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1260,(R Z5257 u84 84),Z1260,Z1260⟩,⟨Z2212,(R Z6688 u108 108),Z2212,Z2212⟩,⟨Z3087,(R (R Z7617 u40 40) u104 104),Z3087,Z3087⟩⟩,⟨⟨Z269,(R (R Z4748 u12 12) u76 76),Z269,Z269⟩,⟨Z1421,Z5722,Z1421,Z1421⟩,⟨Z2389,(R Z6875 u108 108),Z2389,Z2389⟩,⟨(R u127 Z3261 127),(R Z7739 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4968 u12 12) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1761,(R Z6022 u118 118),Z1761,Z1761⟩,⟨(R u49 Z2610 49),(R Z7015 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3498⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5054 u12 12) u76 76) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1932,(R Z6450 u94 94),Z1932,Z1932⟩,⟨(R u127 Z2852 127),Z7354,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3672⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3881,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1294,Z5458,Z1294,Z1294⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6737 u94 94),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3152 127),(R Z7650 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4855,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1503,Z5758,Z1503,Z1503⟩,⟨Z2454,(R Z6924 u70 70),Z2454,Z2454⟩,⟨(R u127 Z3294 127),(R Z7764 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4989 u12 12) u76 76) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1815,(R Z6112 u85 85),Z1815,Z1815⟩,⟨Z2665,(R (R Z7061 u40 40) u104 104),Z2665,Z2665⟩,Z3536⟩,⟨⟨(R u86 (R u82 Z908 82) 86),Z5111,(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z6504 u94 94),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2921 49),(R (R Z7390 u108 108) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4076 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z1329 82),Z5577,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2341,(R Z6816 u118 118),Z2341,Z2341⟩,⟨Z3197,(R Z7683 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4916 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5803,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),(R (R Z6969 u70 70) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3331,(R Z7811 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5009 u12 12) u76 76),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1860,(R Z6252 u94 94),Z1860,Z1860⟩,⟨(R u49 Z2706 49),(R Z7124 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3582⟩,⟨⟨Z979,Z5145,Z979,Z979⟩,⟨(R Z2107 u42 42),Z6572,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2986 u42 42),(R (R (R (R Z7469 u40 40) u85 85) u104 104) u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4680,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1390,Z5676,Z1390,Z1390⟩,⟨Z2368,Z6840,Z2368,Z2368⟩,⟨(R u63 Z3238 63),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R (R Z4934 u12 12) u76 76) u84 84),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5934 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),(R (R Z6989 u70 70) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R (R Z7831 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5027 u12 12) u76 76) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1905,(R (R (R Z6324 u40 40) u85 85) u104 104),Z1905,Z1905⟩,⟨(R Z2778 u22 22),(R Z7166 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3633⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5179,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2181 106),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3024 63),(R (R Z7583 u94 94) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5190 u124 124),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z6644 u40 40) u104 104),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3056 127),Z7591,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4736 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1396,Z5701,Z1396,Z1396⟩,⟨(R u106 Z2375 106),(R Z6851 u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3250 127),(R (R Z7723 u94 94) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4955 u12 12) u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1712,Z5982,Z1712,Z1712⟩,⟨(R u49 Z2549 49),(R (R Z6996 u70 70) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,(R Z7849 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5042 u12 12) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1913,(R Z6348 u85 85),Z1913,Z1913⟩,⟨(R u63 Z2814 63),(R Z7306 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1268,(R (R Z5266 u84 84) u124 124),Z1268,Z1268⟩,⟨(R Z2236 u108 108),(R Z6715 u70 70),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3095,(R Z7634 u94 94),Z3095,Z3095⟩⟩,⟨⟨Z300,Z4757,Z300,Z300⟩,⟨Z1447,Z5738,Z1447,Z1447⟩,⟨Z2394,(R Z6881 u118 118),Z2394,Z2394⟩,⟨(R u63 Z3266 63),(R (R Z7748 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,(R (R Z4974 u12 12) u76 76),Z618,Z618⟩,⟨Z1788,(R Z6052 u70 70),Z1788,Z1788⟩,⟨(R u113 Z2632 113),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3508⟩,⟨⟨(R u79 Z786 79),(R Z5062 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1943,(R (R Z6467 u40 40) u104 104),Z1943,Z1943⟩,⟨(R Z2880 u40 40),(R (R Z7370 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3684⟩⟩,⟨⟨⟨Z88,(R (R Z3975 u12 12) u76 76),Z88,Z88⟩,⟨Z1304,Z5480,Z1304,Z1304⟩,⟨Z2317,(R (R Z6772 u40 40) u104 104),Z2317,Z2317⟩,⟨(R u127 Z3164 127),(R Z7662 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z353,Z4873,Z353,Z353⟩,⟨Z1512,Z5775,Z1512,Z1512⟩,⟨Z2477,(R Z6931 u70 70),Z2477,Z2477⟩,⟨Z3317,(R (R Z7778 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z671,(R (R Z4996 u12 12) u76 76),Z671,Z671⟩,⟨Z1822,Z6136,Z1822,Z1822⟩,⟨Z2671,(R Z7096 u94 94),Z2671,Z2671⟩,Z3557⟩,⟨⟨Z937,Z5128,Z937,Z937⟩,⟨(R Z2002 u40 40),(R Z6532 u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2946 113),(R (R (R Z7427 u40 40) u85 85) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3739⟩⟩,⟨⟨⟨Z147,(R (R Z4084 u12 12) u76 76),Z147,Z147⟩,⟨Z1364,Z5607,Z1364,Z1364⟩,⟨Z2347,Z6826,Z2347,Z2347⟩,⟨Z3203,(R (R (R Z7690 u40 40) u94 94) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4922 u12 12) u76 76) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1627 u24 24),(R Z5812 u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2525 113),(R (R (R Z6975 u40 40) u70 70) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3353,(R (R Z7819 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z5015 u12 12) u76 76),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6268 u40 40) u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2738 113),(R Z7135 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3602⟩,⟨⟨(R Z995 u24 24),Z5153,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2115 106),Z6588,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2991 u42 42),(R (R Z7477 u85 85) u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1236,(R Z5224 u84 84),Z1236,Z1236⟩,⟨Z2191,(R (R Z6652 u40 40) u104 104),Z2191,Z2191⟩,⟨(R u127 Z3063 127),(R (R Z7605 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4740 u12 12) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1403,(R Z5707 u124 124),Z1403,Z1403⟩,⟨(R u106 Z2380 106),(R (R Z6863 u40 40) u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3254 127),(R (R Z7728 u94 94) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4960 u12 12) u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1736 u42 42),Z5992,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2575 113),(R Z7000 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3456⟩,⟨⟨(R u79 Z752 79),(R (R Z5046 u12 12) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1920,Z6416,Z1920,Z1920⟩,⟨(R u127 Z2834 127),(R (R Z7336 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1285 u81 81),(R (R Z5275 u84 84) u124 124),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2241,(R Z6721 u70 70),Z2241,Z2241⟩,⟨(R u63 Z3125 63),(R Z7639 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4775 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1471,(R Z5745 u124 124),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6891 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R (R (R Z7752 u40 40) u104 104) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4978 u12 12) u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1798,(R Z6068 u70 70),Z1798,Z1798⟩,⟨(R u113 Z2636 113),(R (R Z7027 u70 70) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3515⟩,⟨⟨(R u79 Z793 79),(R (R Z5071 u84 84) u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1947 u40 40),(R Z6476 u108 108),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7378 u40 40) u104 104) u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4053 u12 12) u76 76) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z1316 82),Z5522,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2326,(R (R (R Z6786 u40 40) u85 85) u104 104),Z2326,Z2326⟩,⟨Z3177,(R (R Z7669 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4908 u12 12) u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1522 u22 22),Z5782,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6936 u70 70) u85 85),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3321,(R (R Z7789 u108 108) u118 118),Z3321,Z3321⟩⟩,⟨⟨Z691,(R (R Z5001 u12 12) u76 76),Z691,Z691⟩,⟨Z1832,Z6148,Z1832,Z1832⟩,⟨(R Z2694 u124 124),Z7108,(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3563⟩,⟨⟨Z961,Z5137,Z961,Z961⟩,⟨(R Z2028 u104 104),(R (R Z6543 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z7436 u85 85) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3747⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4092 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1371,Z5655,Z1371,Z1371⟩,⟨Z2352,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2352,Z2352⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7697 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4926 u12 12) u76 76) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1631 u24 24),(R Z5833 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2530 113),(R (R Z6980 u70 70) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,(R (R (R Z7824 u40 40) u104 104) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5019 u12 12) u76 76) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1885,(R Z6288 u118 118),Z1885,Z1885⟩,⟨Z2756,(R (R Z7154 u40 40) u104 104),Z2756,Z2756⟩,Z3615⟩,⟨⟨(R Z1048 u22 22),Z5159,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2168 106),(R (R Z6604 u40 40) u104 104),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3008 106),(R Z7487 u85 85),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3845,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1256,(R Z5248 u84 84),Z1256,Z1256⟩,⟨Z2204,Z6672,Z2204,Z2204⟩,⟨Z3084,(R (R Z7614 u40 40) u104 104),Z3084,Z3084⟩⟩,⟨⟨Z260,(R (R Z4745 u12 12) u76 76),Z260,Z260⟩,⟨Z1412,Z5716,Z1412,Z1412⟩,⟨(R u106 Z2385 106),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3258 127),(R (R Z7732 u94 94) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4964 u12 12) u76 76) u124 124),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u106 Z1752 106),Z6008,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2596 49),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3464⟩,⟨⟨(R u79 Z757 79),(R (R Z5051 u12 12) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1929,Z6436,Z1929,Z1929⟩,⟨(R u127 Z2847 127),(R (R Z7348 u94 94) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1289,(R (R Z5283 u84 84) u124 124),Z1289,Z1289⟩,⟨Z2259,(R Z6728 u70 70),Z2259,Z2259⟩,⟨(R u63 Z3137 63),(R (R Z7645 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4848,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1496 u94 94),(R Z5750 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6899 u70 70) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R (R Z7761 u108 108) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4982 u12 12) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1812,(R (R Z6084 u70 70) u108 108),Z1812,Z1812⟩,⟨Z2654,(R (R Z7034 u70 70) u118 118),Z2654,Z2654⟩,Z3522⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5106,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z6492,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7382 u40 40) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4064 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1323 82),Z5554,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2330,(R Z6807 u94 94),Z2330,Z2330⟩,⟨Z3194,(R Z7679 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4912 u12 12) u76 76),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5793,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6961 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,(R (R Z7802 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z695,(R (R Z5006 u12 12) u76 76),Z695,Z695⟩,⟨Z1847,Z6168,Z1847,Z1847⟩,⟨(R (R Z2698 u84 84) u124 124),Z7117,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3575⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5142,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2099,Z6556,Z2099,Z2099⟩,⟨Z2965,(R (R Z7448 u85 85) u108 108),Z2965,Z2965⟩,Z3760⟩⟩,⟨⟨⟨Z180,(R (R (R Z4116 u12 12) u76 76) u124 124),Z180,Z180⟩,⟨Z1383,Z5667,Z1383,Z1383⟩,⟨Z2362,(R Z6836 u94 94),Z2362,Z2362⟩,⟨(R u63 Z3233 63),(R (R Z7710 u94 94) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z455,(R (R (R Z4931 u12 12) u76 76) u84 84),Z455,Z455⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5871 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),(R (R (R (R Z6985 u40 40) u70 70) u94 94) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,(R (R (R Z7828 u40 40) u104 104) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5024 u12 12) u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1899,(R (R Z6308 u85 85) u94 94),Z1899,Z1899⟩,⟨(R Z2775 u22 22),(R Z7163 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3619⟩,⟨⟨(R Z1154 u24 24),(R Z5163 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2172 106),(R (R Z6631 u40 40) u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3013 u124 124),(R Z7573 u108 108),(R Z3013 u124 124),(R Z3013 u124 124)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1262,(R Z5258 u84 84),Z1262,Z1262⟩,⟨Z2214,(R Z6696 u118 118),Z2214,Z2214⟩,⟨Z3091,(R (R Z7625 u108 108) u118 118),Z3091,Z3091⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4749 u12 12) u76 76) u124 124),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5723 u124 124),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2390,(R (R Z6876 u108 108) u118 118),Z2390,Z2390⟩,⟨(R u127 Z3262 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4969 u12 12) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,Z6026,Z1765,Z1765⟩,⟨(R u113 Z2621 113),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3500⟩,⟨⟨(R u15 Z762 15),(R (R Z5055 u12 12) u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1933,(R Z6452 u94 94),Z1933,Z1933⟩,⟨Z2855,(R (R Z7355 u40 40) u104 104),Z2855,Z2855⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1295,Z5460,Z1295,Z1295⟩,⟨Z2295,(R (R Z6741 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z7651,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4857 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1504,(R Z5759 u124 124),Z1504,Z1504⟩,⟨Z2466,(R (R (R Z6925 u40 40) u70 70) u104 104),Z2466,Z2466⟩,⟨(R u127 Z3298 127),(R Z7766 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4990 u12 12) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,Z6120,Z1817,Z1817⟩,⟨Z2666,(R Z7063 u108 108),Z2666,Z2666⟩,Z3542⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5112,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1977,(R (R (R Z6507 u40 40) u94 94) u104 104),Z1977,Z1977⟩,⟨(R u49 Z2927 49),(R Z7391 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4077 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1334 82),Z5583,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2342,(R Z6818 u94 94),Z2342,Z2342⟩,⟨Z3198,Z7684,Z3198,Z3198⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4917 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5805 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),(R Z6970 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3335,(R Z7813 u118 118),Z3335,Z3335⟩⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5010 u12 12) u76 76) u124 124),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6256,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u49 Z2707 49),(R (R Z7126 u94 94) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3587⟩,⟨⟨Z980,(R Z5146 u124 124),Z980,Z980⟩,⟨(R Z2108 u42 42),(R (R Z6575 u40 40) u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2987,(R (R (R Z7470 u40 40) u85 85) u104 104),Z2987,Z2987⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4716 u124 124),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1392,Z5677,Z1392,Z1392⟩,⟨(R Z2369 u42 42),(R (R Z6841 u40 40) u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3241 63),(R (R (R Z7715 u40 40) u94 94) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R (R (R Z4935 u12 12) u76 76) u84 84) u124 124),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5956 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R (R (R Z7832 u40 40) u104 104) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5028 u12 12) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1906,(R Z6328 u85 85),Z1906,Z1906⟩,⟨(R Z2779 u22 22),(R Z7168 u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3635⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z5185 u124 124),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2182 106),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3025 63),(R Z7584 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5191,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2187 106),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3057 127),(R Z7592 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4737 u12 12) u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1398,(R Z5703 u124 124),Z1398,Z1398⟩,⟨Z2376,(R Z6854 u118 118),Z2376,Z2376⟩,⟨(R u127 Z3251 127),(R (R (R Z7725 u94 94) u108 108) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4956 u12 12) u76 76),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1733 u42 42),Z5984,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2569 113),(R Z6997 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3418,(R Z7851 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5043 u12 12) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1917,Z6404,Z1917,Z1917⟩,⟨(R u63 Z2815 63),(R (R Z7325 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1280,(R Z5267 u84 84),Z1280,Z1280⟩,⟨(R Z2237 u108 108),(R (R Z6716 u70 70) u85 85),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3096,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z302 15),Z4758,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1452,Z5739,Z1452,Z1452⟩,⟨Z2398,Z6882,Z2398,Z2398⟩,⟨(R u63 Z3267 63),(R (R (R Z7749 u40 40) u104 104) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4975 u12 12) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1789,(R Z6054 u70 70),Z1789,Z1789⟩,⟨(R u113 Z2633 113),(R (R (R Z7021 u40 40) u70 70) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3510⟩,⟨⟨(R u79 Z787 79),(R Z5063 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1944,(R (R Z6468 u40 40) u104 104),Z1944,Z1944⟩,⟨(R Z2881 u24 24),(R Z7372 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4009,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1307,(R Z5486 u124 124),Z1307,Z1307⟩,⟨Z2318,(R Z6774 u108 108),Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R Z7665 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z354,(R (R (R Z4904 u12 12) u76 76) u84 84),Z354,Z354⟩,⟨Z1513,(R Z5777 u124 124),Z1513,Z1513⟩,⟨(R Z2478 u40 40),(R (R Z6933 u70 70) u85 85),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3318,(R (R Z7779 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z688,(R (R Z4997 u12 12) u76 76),Z688,Z688⟩,⟨Z1826,Z6140,Z1826,Z1826⟩,⟨Z2673,(R (R Z7100 u40 40) u104 104),Z2673,Z2673⟩,Z3559⟩,⟨⟨Z940,Z5134,Z940,Z940⟩,⟨(R Z2024 u104 104),Z6536,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z7429 u85 85) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3742⟩⟩,⟨⟨⟨Z153,(R (R Z4085 u12 12) u76 76),Z153,Z153⟩,⟨Z1366,(R Z5623 u124 124),Z1366,Z1366⟩,⟨Z2348,(R Z6827 u118 118),Z2348,Z2348⟩,⟨Z3209,(R (R Z7692 u94 94) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4923 u12 12) u76 76) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1628 u24 24),(R Z5814 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2526 113),(R (R Z6977 u70 70) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3355,(R (R Z7820 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5016 u12 12) u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6272,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2743 113),(R Z7147 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3603⟩,⟨⟨(R (R Z996 u18 18) u24 24),Z5154,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u106 Z2119 106),(R Z6596 u118 118),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 Z2997 106),(R (R (R Z7481 u85 85) u108 108) u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1238,(R Z5226 u84 84),Z1238,Z1238⟩,⟨Z2193,(R Z6656 u108 108),Z2193,Z2193⟩,⟨(R Z3068 u124 124),(R Z7607 u108 108),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4741 u12 12) u76 76),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1405,Z5713,Z1405,Z1405⟩,⟨(R u106 Z2381 106),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3255 127),(R Z7729 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4961 u12 12) u76 76),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1737 u42 42),Z5996,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3458⟩,⟨⟨(R u79 Z753 79),(R (R Z5047 u12 12) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1922,(R (R Z6424 u40 40) u104 104),Z1922,Z1922⟩,⟨(R u127 Z2837 127),(R Z7338 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1286 u81 81),(R Z5276 u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2247,(R Z6723 u70 70),Z2247,Z2247⟩,⟨(R u63 Z3126 63),(R (R Z7641 u94 94) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4803,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1492,Z5746,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6893 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z7753 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4979 u12 12) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1799,(R (R (R Z6075 u40 40) u70 70) u104 104),Z1799,Z1799⟩,⟨Z2645,(R (R (R Z7029 u70 70) u108 108) u118 118),Z2645,Z2645⟩,Z3517⟩,⟨⟨(R u79 Z794 79),(R Z5072 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1955,Z6480,Z1955,Z1955⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7379 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4055 u12 12) u76 76) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1317,Z5532,Z1317,Z1317⟩,⟨Z2327,(R Z6790 u85 85),Z2327,Z2327⟩,⟨Z3182,(R (R Z7670 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4909 u12 12) u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1525 u22 22),(R Z5784 u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2503 u108 108),(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3322,(R (R (R Z7798 u40 40) u104 104) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z692,(R (R Z5002 u12 12) u76 76),Z692,Z692⟩,⟨Z1833,(R Z6152 u108 108),Z1833,Z1833⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z7111 u40 40) u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3564⟩,⟨⟨Z962,Z5138,Z962,Z962⟩,⟨Z2029,(R (R Z6544 u40 40) u104 104),Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R (R (R (R Z7437 u40 40) u85 85) u94 94) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3756⟩⟩,⟨⟨⟨Z164,(R (R Z4100 u12 12) u76 76),Z164,Z164⟩,⟨Z1377,Z5659,Z1377,Z1377⟩,⟨Z2356,(R Z6833 u94 94),Z2356,Z2356⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R (R Z7698 u40 40) u94 94) u104 104),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4927 u12 12) u76 76) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u88 Z1649 88),Z5853,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2531 113),(R Z6981 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3373,(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5020 u12 12) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1886,Z6292,Z1886,Z1886⟩,⟨Z2764,(R (R Z7155 u40 40) u104 104),Z2764,Z2764⟩,Z3616⟩,⟨⟨Z1049,Z5160,Z1049,Z1049⟩,⟨(R u106 Z2169 106),Z6608,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3009,(R (R Z7488 u85 85) u118 118),Z3009,Z3009⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1257,(R Z5249 u84 84),Z1257,Z1257⟩,⟨Z2205,(R Z6676 u108 108),Z2205,Z2205⟩,⟨Z3085,(R (R Z7615 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨Z262,(R (R Z4746 u12 12) u76 76),Z262,Z262⟩,⟨(R Z1418 u12 12),Z5717,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u106 Z2386 106),(R (R Z6868 u40 40) u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3259 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4965 u12 12) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u106 Z1753 106),(R Z6012 u108 108),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2597 49),(R Z7012 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3465⟩,⟨⟨Z758,(R (R (R Z5052 u12 12) u76 76) u124 124),Z758,Z758⟩,⟨Z1930,(R Z6444 u118 118),Z1930,Z1930⟩,⟨(R u127 Z2849 127),(R Z7349 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1291,(R Z5284 u84 84),Z1291,Z1291⟩,⟨(R Z2263 u42 42),(R (R Z6729 u70 70) u118 118),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3140 63),(R Z7647 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4849,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5751,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6920 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7762 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4987 u12 12) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1813,(R Z6100 u70 70),Z1813,Z1813⟩,⟨Z2658,(R Z7035 u70 70),Z2658,Z2658⟩,Z3524⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5107,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6496 u94 94),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2912,(R Z7383 u108 108),Z2912,Z2912⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4068 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1324,Z5555,Z1324,Z1324⟩,⟨Z2338,(R (R Z6811 u40 40) u104 104),Z2338,Z2338⟩,⟨Z3195,(R (R Z7680 u108 108) u118 118),Z3195,Z3195⟩⟩,⟨⟨Z406,(R (R Z4913 u12 12) u76 76),Z406,Z406⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5794 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),(R (R (R Z6964 u40 40) u70 70) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3327,(R Z7803 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z704,(R (R Z5007 u12 12) u76 76),Z704,Z704⟩,⟨Z1848,Z6244,Z1848,Z1848⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R (R Z7121 u40 40) u94 94) u104 104),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3578⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5143,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2104 u42 42),(R Z6564 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2966,(R (R Z7451 u85 85) u118 118),Z2966,Z2966⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4120 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1388,Z5668,Z1388,Z1388⟩,⟨Z2363,(R (R Z6837 u94 94) u118 118),Z2363,Z2363⟩,⟨(R u63 Z3234 63),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z459,(R (R (R Z4932 u12 12) u76 76) u84 84),Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5914,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R (R (R Z6987 u70 70) u94 94) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,(R (R Z7829 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5025 u12 12) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1900,(R Z6312 u85 85),Z1900,Z1900⟩,⟨(R Z2776 u22 22),(R Z7164 u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3620⟩,⟨⟨(R u88 Z1161 88),Z5164,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2179 106),(R (R Z6632 u40 40) u104 104),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3018,Z7577,Z3018,Z3018⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1264,(R Z5259 u84 84),Z1264,Z1264⟩,⟨Z2229,Z6700,Z2229,Z2229⟩,⟨Z3092,(R Z7626 u108 108),Z3092,Z3092⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4750 u12 12) u76 76),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5724,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u106 Z2391 106),(R Z6877 u108 108),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3263 127),Z7744,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4970 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1770,Z6028,Z1770,Z1770⟩,⟨(R u113 Z2622 113),(R (R (R (R Z7017 u40 40) u70 70) u104 104) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3501⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5056 u12 12) u76 76) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1934,Z6456,Z1934,Z1934⟩,⟨Z2859,(R Z7360 u118 118),Z2859,Z2859⟩,Z3680⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3885,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1298,Z5463,Z1298,Z1298⟩,⟨Z2300,Z6744,Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R (R Z7653 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4858,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1506,Z5764,Z1506,Z1506⟩,⟨Z2467,(R (R Z6927 u70 70) u108 108),Z2467,Z2467⟩,⟨(R u127 Z3299 127),Z7767,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4991 u12 12) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1818,Z6124,Z1818,Z1818⟩,⟨Z2667,(R Z7070 u85 85),Z2667,Z2667⟩,Z3543⟩,⟨⟨Z917,Z5114,Z917,Z917⟩,⟨Z1989,(R Z6512 u94 94),Z1989,Z1989⟩,⟨(R u49 Z2932 49),(R (R (R Z7416 u40 40) u85 85) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4079 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1337 u94 94),Z5589,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2343,Z6819,Z2343,Z2343⟩,⟨Z3199,(R Z7685 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4918 u12 12) u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5807,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2518 49),(R (R Z6971 u70 70) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3341,(R Z7815 u118 118),Z3341,Z3341⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5011 u12 12) u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6260,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u49 Z2713 49),(R Z7127 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3589⟩,⟨⟨Z990,Z5147,Z990,Z990⟩,⟨(R u106 Z2110 106),(R (R Z6576 u40 40) u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2988 u42 42),(R (R (R Z7471 u40 40) u85 85) u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4731 u124 124),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1393,(R Z5678 u124 124),Z1393,Z1393⟩,⟨(R Z2370 u42 42),(R Z6843 u108 108),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3247 63),(R (R (R (R Z7716 u40 40) u94 94) u104 104) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z484 u42 42),(R (R (R Z4936 u12 12) u76 76) u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5960,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),(R (R Z6991 u70 70) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,(R (R Z7835 u108 108) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5030 u12 12) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1907,(R (R Z6332 u85 85) u108 108),Z1907,Z1907⟩,⟨Z2806,(R Z7170 u118 118),Z2806,Z2806⟩,Z3637⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z5186,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6639 u40 40) u104 104),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3031 63),(R (R Z7586 u94 94) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26391 ok26391)
